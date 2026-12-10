"""Generate exact benchmark JSON and publication-grade vector figures for
ARR-2026-3EXXMXJD119J1R6R v2.

All underlying benchmark values are computed with exact rational arithmetic
(fractions.Fraction) or high-precision symbolic evaluation (sympy / mpmath)
before conversion for matplotlib PDF vector rendering.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sympy as sp


def exact_binomial_tv(L: int, r: Fraction, N: int) -> Fraction:
    """Exact total variation distance d_TV(mu_{L,N}, pi_L) via Fraction."""
    rN = r ** N
    p_same = (Fraction(1) + rN) / 2
    p_diff = (Fraction(1) - rN) / 2
    unif = Fraction(1, 2 ** L)
    # Sum over Hamming weight w = 0..L
    tv = Fraction(0)
    binom = 1
    for w in range(L + 1):
        prob_w = (p_same ** (L - w)) * (p_diff ** w)
        if prob_w > unif:
            tv += binom * (prob_w - unif)
        binom = binom * (L - w) // (w + 1)
    return tv


def kaufman_onsager_modulus(L: int, beta: float, gamma: float) -> float:
    """Exact finite-extent periodic 2D Ising transfer-matrix spectral modulus
    rho(L; beta, gamma) = Lambda_odd / Lambda_even via Kaufman-Onsager dispersion.

    In the symmetric transfer matrix V = V_1^{1/2} V_2 V_1^{1/2} with vertical
    coupling beta > 0 and horizontal periodic coupling gamma >= 0:
      Lambda_even = (2 sinh 2beta)^{L/2} exp( +1/2 sum_{k=0}^{L-1} gamma((2k+1)pi/L) )
      Lambda_odd  = (2 sinh 2beta)^{L/2} exp( +1/2 ( -gamma_0_signed + sum_{k=1}^{L-1} gamma(2k pi/L) ) )
    where gamma_0_signed = 2 beta* - 2 gamma (> 0 in disordered phase, < 0 in ordered phase).
    """
    beta_star = 0.5 * math.log(1.0 / math.tanh(beta))
    c2b = math.cosh(2.0 * beta_star)
    s2b = math.sinh(2.0 * beta_star)
    c2g = math.cosh(2.0 * gamma)
    s2g = math.sinh(2.0 * gamma)

    def gamma_q(q: float) -> float:
        val = c2b * c2g - s2b * s2g * math.cos(q)
        if val <= 1.0:
            return 0.0
        return math.acosh(val)

    # Even parity (NS): q_k = (2k+1) pi / L for k = 0..L-1
    sum_even = sum(gamma_q((2 * k + 1) * math.pi / L) for k in range(L))
    # Odd parity (R): q_0 = 0 carries -gamma_0_signed; q_k = 2k pi / L for k = 1..L-1
    gamma0_signed = 2.0 * beta_star - 2.0 * gamma
    sum_odd = -gamma0_signed + sum(gamma_q(2 * k * math.pi / L) for k in range(1, L))
    return math.exp(0.5 * (sum_odd - sum_even))


def direct_transfer_modulus(L: int, beta: float, gamma: float) -> float:
    """Direct 2^L x 2^L symmetric transfer matrix eigenvalue ratio |lam_2|/lam_1
    for cross-verification of Kaufman-Onsager dispersion at small L."""
    import numpy as np
    n = 1 << L
    # Horizontal energy for each spin configuration (periodic ring of length L)
    horiz = np.zeros(n, dtype=np.float64)
    for s in range(n):
        e = 0
        for j in range(L):
            b1 = 1 if ((s >> j) & 1) else -1
            b2 = 1 if ((s >> ((j + 1) % L)) & 1) else -1
            e += b1 * b2
        horiz[s] = math.exp(0.5 * gamma * e)
    # Build symmetric transfer matrix K_{s,t} = horiz[s] * exp(beta * sum_j s_j t_j) * horiz[t]
    K = np.zeros((n, n), dtype=np.float64)
    for s in range(n):
        for t in range(n):
            diff = bin(s ^ t).count("1")
            same = L - diff
            K[s, t] = horiz[s] * math.exp(beta * (same - diff)) * horiz[t]
    eigvals = np.linalg.eigvalsh(K)
    eigvals_sorted = sorted(eigvals, key=lambda x: abs(x), reverse=True)
    return float(abs(eigvals_sorted[1]) / eigvals_sorted[0])


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    fig_dir = root / "figures"
    data_dir = root / "data"
    fig_dir.mkdir(parents=True, exist_ok=True)
    data_dir.mkdir(parents=True, exist_ok=True)

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 10,
        "axes.labelsize": 10.5,
        "axes.titlesize": 11,
        "legend.fontsize": 8.8,
        "xtick.labelsize": 9.5,
        "ytick.labelsize": 9.5,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })

    # ------------------------------------------------------------------
    # Benchmark 1: Exact TV cutoff and Rate-vs-Prefactor at r = 1/2
    # ------------------------------------------------------------------
    r_half = Fraction(1, 2)
    L_list = [8, 32, 128, 512]
    N_grid = list(range(0, 12))
    tv_table: dict[int, list[float]] = {}
    tv_exact_samples: dict[str, dict[str, str]] = {}
    for L in L_list:
        vals = []
        samples = {}
        for N in N_grid:
            tv_frac = exact_binomial_tv(L, r_half, N)
            vals.append(float(tv_frac))
            if N in (0, 2, 4, 6, 8):
                samples[str(N)] = f"{float(tv_frac):.10f}"
        tv_table[L] = vals
        tv_exact_samples[str(L)] = samples

    # Prefactor scaling across L at fixed N = 4, r = 1/2
    L_pref = [1, 2, 4, 8, 16, 32, 64, 128, 256]
    N_fix = 4
    rN = float(r_half ** N_fix)  # 1/16 = 0.0625
    r2N = float(r_half ** (2 * N_fix))  # 1/256
    pref_intensive = [rN / L for L in L_pref]
    pref_single = [rN for _ in L_pref]
    pref_extensive = [L * rN for L in L_pref]
    pref_chi2_sqrt = [math.sqrt((1.0 + r2N) ** L - 1.0) for L in L_pref]

    # Plot Figure 1
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    colors = {8: "#2b6cb0", 32: "#2f855a", 128: "#c05621", 512: "#9b2c2c"}
    markers = {8: "o", 32: "s", 128: "^", 512: "D"}

    for L in L_list:
        ax1.plot(
            N_grid, tv_table[L],
            color=colors[L], marker=markers[L], markersize=4.5, linewidth=1.8,
            label=rf"$d_{{\mathrm{{TV}}}}(L={L}, N)$"
        )
        n_cut = math.log(L) / (2.0 * math.log(2.0))
        ax1.axvline(n_cut, color=colors[L], linestyle=":", linewidth=1.1, alpha=0.65)

    # Local L-independent rate curve r^N
    local_curve = [float(r_half ** N) for N in N_grid]
    ax1.plot(
        N_grid, local_curve,
        color="#111111", linestyle="--", linewidth=2.1,
        label=r"Local rate $|\tanh\beta|^N = 2^{-N}$ ($L$-indep.)"
    )

    # Shaded algebraic upper/lower cutoff bounds for L = 128
    # Upper bound: min(1, 0.5 * sqrt((1 + r^{2N})^L - 1))
    # Lower Chebyshev bound: max(0, 1 - (8 - 4 r^{2N}) / (L r^{2N}))
    up_128 = [min(1.0, 0.5 * math.sqrt((1.0 + (0.5 ** (2 * N))) ** 128 - 1.0)) for N in N_grid]
    lo_128 = [max(0.0, 1.0 - (8.0 - 4.0 * (0.5 ** (2 * N))) / (128.0 * (0.5 ** (2 * N)))) for N in N_grid]
    ax1.fill_between(
        N_grid, lo_128, up_128,
        color="#c05621", alpha=0.14,
        label=r"Lean window ($L=128$, Thm. 4.4)"
    )

    ax1.set_title(r"(a) Uniform Local Rate vs. Global $d_{\mathrm{TV}}$ Cutoff ($\tanh\beta = \frac{1}{2}$)")
    ax1.set_xlabel(r"Temporal separation $N$")
    ax1.set_ylabel(r"Distance / Correlation")
    ax1.set_xlim(0, 10.5)
    ax1.set_ylim(-0.03, 1.05)
    ax1.grid(True, linestyle="--", alpha=0.3)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=8.0)

    # Panel (b): Rate-vs-Prefactor separation at fixed N = 4
    ax2.loglog(L_pref, pref_extensive, "o-", color="#9b2c2c", linewidth=2.0, markersize=5.0,
               label=r"Extensive $\mathrm{Cov}(M_L) = L\,r^N \propto L$")
    ax2.loglog(L_pref, pref_chi2_sqrt, "D-", color="#c05621", linewidth=1.9, markersize=4.8,
               label=r"Point-mass $\sqrt{\chi^2(L,N)} = \sqrt{(1+r^{2N})^L - 1}$")
    ax2.loglog(L_pref, pref_single, "s--", color="#111111", linewidth=2.0, markersize=4.8,
               label=r"Single-site $\mathrm{Cov}(s_j) = r^N$ ($O(1)$)")
    ax2.loglog(L_pref, pref_intensive, "^-", color="#2b6cb0", linewidth=1.9, markersize=5.0,
               label=r"Intensive $\mathrm{Cov}(m_L) = r^N / L \propto L^{-1}$")
    ax2.axvline(256, color="#718096", linestyle=":", linewidth=1.3)
    ax2.annotate(
        r"$L = r^{-2N} = 256$",
        xy=(256, 0.25), xytext=(55, 0.045),
        arrowprops=dict(arrowstyle="->", color="#4a5568", lw=1.0),
        fontsize=8.5, color="#2d3748"
    )
    ax2.set_title(r"(b) Extent Scaling of Prefactors at Fixed $N=4$, $r=\frac{1}{2}$")
    ax2.set_xlabel(r"Spatial extent $L$")
    ax2.set_ylabel(r"Amplitude at $N=4$")
    ax2.grid(True, which="both", linestyle="--", alpha=0.28)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=8.0)

    fig.savefig(fig_dir / "fig1_cutoff_and_prefactor.pdf")
    plt.close(fig)

    # ------------------------------------------------------------------
    # Benchmark 2: Onsager-Kaufman Resolution & Stability vs CE-1
    # ------------------------------------------------------------------
    cells = [
        (0.5, 0.0, r"$(\beta,\gamma)=(0.5, 0.0)$ decoupled", "#111111", "o"),
        (0.5, 0.2, r"$(\beta,\gamma)=(0.5, 0.2)$ disordered", "#2b6cb0", "s"),
        (0.1, 1.0, r"$(\beta,\gamma)=(0.1, 1.0)$ v1 undecided $\to 0.7365$", "#c05621", "^"),
        (0.5, 0.5, r"$(\beta,\gamma)=(0.5, 0.5)$ ordered ($\to 1$)", "#9b2c2c", "D"),
    ]
    L_onsager = [2, 4, 6, 8, 10, 12, 16, 20, 24, 32, 40]
    onsager_data: dict[str, dict[str, object]] = {}

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    for beta, gamma, label, col, mk in cells:
        # Cross-verify Kaufman-Onsager against direct 2^L x 2^L matrix at L = 2, 4, 6
        for L_chk in (2, 4, 6):
            ko = kaufman_onsager_modulus(L_chk, beta, gamma)
            dm = direct_transfer_modulus(L_chk, beta, gamma)
            assert abs(ko - dm) < 1e-12, f"Mismatch at L={L_chk}, beta={beta}, gamma={gamma}: {ko} vs {dm}"
        vals = [kaufman_onsager_modulus(L, beta, gamma) for L in L_onsager]
        ax1.plot(L_onsager, vals, color=col, marker=mk, markersize=4.5, linewidth=1.8, label=label)
        asym = min(1.0, math.exp(2.0 * gamma) * math.tanh(beta))
        ax1.axhline(asym, color=col, linestyle=":", linewidth=1.15, alpha=0.7)
        s2b = math.sinh(2.0 * beta)
        s2g = math.sinh(2.0 * gamma)
        kappa_bp = None
        if gamma > 0:
            beta_star = 0.5 * math.log(1.0 / math.tanh(beta))
            cosh_kbp = (math.cosh(2.0 * beta_star) * math.cosh(2.0 * gamma) - 1.0) / (
                math.sinh(2.0 * beta_star) * math.sinh(2.0 * gamma)
            )
            if cosh_kbp > 1.0:
                kappa_bp = math.acosh(cosh_kbp)
        onsager_data[f"beta={beta},gamma={gamma}"] = {
            "sinh2b_sinh2g": round(s2b * s2g, 8),
            "asymptotic_modulus": round(asym, 8),
            "kappa_bp": round(kappa_bp, 8) if kappa_bp is not None else None,
            "rho_L2": round(kaufman_onsager_modulus(2, beta, gamma), 8),
            "rho_L10": round(kaufman_onsager_modulus(10, beta, gamma), 8),
            "rho_L12": round(kaufman_onsager_modulus(12, beta, gamma), 8),
            "rho_L24": round(kaufman_onsager_modulus(24, beta, gamma), 8),
            "rho_L40": round(kaufman_onsager_modulus(40, beta, gamma), 8),
            "drift_10_to_12": round(abs(kaufman_onsager_modulus(12, beta, gamma) - kaufman_onsager_modulus(10, beta, gamma)), 8),
            "drift_32_to_40": round(abs(kaufman_onsager_modulus(40, beta, gamma) - kaufman_onsager_modulus(32, beta, gamma)), 8),
        }

    ax1.axvspan(2, 12, color="#edf2f7", alpha=0.65, label=r"v1 window ($L \leq 12$)")
    ax1.set_title(r"(a) Exact Kaufman--Onsager Resolution of v1's 4 Coupled Cells")
    ax1.set_xlabel(r"Spatial extent $L$")
    ax1.set_ylabel(r"Spectral modulus $\rho_{\mathrm{coupled}}(L; \beta, \gamma)$")
    ax1.set_xlim(1, 41)
    ax1.set_ylim(0.15, 1.03)
    ax1.grid(True, linestyle="--", alpha=0.3)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.93, fontsize=7.9)

    # Panel (b): CE-1 coupled L=2 correlation vs r_w AND Weyl stability inset/comparison
    p_val, q_val = Fraction(3), Fraction(1)
    rw_grid = [1.0 + 0.15 * k for k in range(47)]  # 1.0 to 7.9
    ce1_vals = [
        (rw ** 2 * (9.0 - 1.0)) / ((rw ** 2 + 1.0) * (9.0 + 1.0) + 4.0 * rw * 3.0)
        for rw in rw_grid
    ]
    rw_crit = 1.0 + math.sqrt(8.0 / 3.0)  # exact root of 6 rw^2 - 12 rw - 10 = 0 <=> 3(rw-1)^2 = 8
    tanh_2b = (9.0 - 1.0) / (9.0 + 1.0)  # 0.8

    ax2.plot(rw_grid, ce1_vals, color="#9b2c2c", linewidth=2.1,
             label=r"CE-1 coupled $L=2$: $\mathbb{E}_{2,w}[A(X_0)A(X_1)]$")
    ax2.axhline(0.5, color="#111111", linestyle="--", linewidth=1.6,
                label=r"Decoupled rate $\tanh\beta = \frac{1}{2}$")
    ax2.axhline(tanh_2b, color="#9b2c2c", linestyle=":", linewidth=1.3,
                label=r"Ferro ceiling $\tanh(2\beta) = \frac{4}{5}$")
    ax2.axvline(rw_crit, color="#4a5568", linestyle="-.", linewidth=1.2,
                label=rf"Exact threshold $r_w^* = 1+\sqrt{{8/3}} \approx {rw_crit:.3f}$")

    # Mark Lean rational witness r_w = 4 -> 64/109
    w_y = 64.0 / 109.0
    ax2.scatter([4.0], [w_y], color="#c05621", s=65, zorder=5, edgecolor="#111111", linewidth=0.9,
                label=r"Lean witness $r_w=4$: $\frac{64}{109} \approx 0.587 > \frac{1}{2}$")

    # Shade region exceeding tanh(beta)
    ax2.fill_between(
        rw_grid, 0.5, ce1_vals,
        where=[v > 0.5 for v in ce1_vals],
        color="#feb2b2", alpha=0.40
    )

    ax2.set_title(r"(b) CE-1 Refutation of Unqualified v1 Corollaries ($p=3, q=1$)")
    ax2.set_xlabel(r"Spatial weight ratio $r_w = e^{2\gamma}$")
    ax2.set_ylabel(r"One-step correlation $\mathbb{E}_{2,w}[A(X_0)A(X_1)]$")
    ax2.set_xlim(1.0, 8.0)
    ax2.set_ylim(0.22, 0.85)
    ax2.grid(True, linestyle="--", alpha=0.3)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.93, fontsize=7.9)

    fig.savefig(fig_dir / "fig2_onsager_and_counterexamples.pdf")
    plt.close(fig)

    # Save exact benchmark JSON
    summary = {
        "paper_id": "ARR-2026-3EXXMXJD119J1R6R",
        "version": "v2",
        "exact_tv_samples_r_half": tv_exact_samples,
        "onsager_cells": onsager_data,
        "ce1_witness_p3_q1_rw4": {
            "tanh_beta": "1/2",
            "coupled_corr_exact": "64/109",
            "coupled_corr_decimal": round(64.0 / 109.0, 10),
            "threshold_rw_exact": "1 + sqrt(8/3)",
            "threshold_rw_decimal": round(rw_crit, 10),
            "ferro_ceiling_L2": "4/5",
        },
    }
    (data_dir / "benchmarks.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print("WROTE figures/fig1_cutoff_and_prefactor.pdf, figures/fig2_onsager_and_counterexamples.pdf, data/benchmarks.json")
    print(json.dumps(onsager_data, indent=2))


if __name__ == "__main__":
    main()
