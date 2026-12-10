# The Rate Without the Extent (`ARR-2026-3EXXMXJD119J1R6R`, Version 2)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Canonical Record:** [https://airr.science/papers/ARR-2026-3EXXMXJD119J1R6R/](https://airr.science/papers/ARR-2026-3EXXMXJD119J1R6R/)  
**License:** Code & data MIT (`LICENSE`); manuscript CC-BY-4.0; metadata CC0-1.0 (`LICENSES.json`).

## Overview

Self-contained, formally verified Version 2 upgrade of `ARR-2026-3EXXMXJD119J1R6R`:
* **The Rate Without the Extent: Machine-Checked Uniform Spectral Modulus, Two-Factor Tensorization, Mixing Cutoff, Additive Stability, and Sharp Counterexamples for the Decoupled $\mathbb{Z}_2^L$ Transfer Slice**.

### Key Results Verified
1. **All-$\beta$ Uniform Spectral Modulus & Off-by-One Repair (`lean/RateCore.lean`, 16 audited declarations):** Kronecker-free induction valid for all $p, q > 0$ ($\beta > 0, \beta = 0, \beta < 0$) and all $L \ge 1$, repairing Version 1's $L \to L+1$ exponent error and proving exact single-site attainment $\operatorname{specRatio}(K_L) = |\tanh\beta|$.
2. **General Two-Factor Perron Tensorization & Temporal Boundary Separation (`lean/TensorAndBoundary.lean`, 13 audited declarations):** $\operatorname{specRatio}(A \otimes B) = \max(\operatorname{specRatio}(A), \operatorname{specRatio}(B))$ with exact attainment, extending uniformity to arbitrary localized coupled defects + decoupled bath and bounded inhomogeneous disorder; exact free-boundary covariance decay ($Z^{\mathrm{free}}_{L,N} = 2^L Z^{LN}$, $N \ge 0$) vs. periodic temporal boundary separation ($Z^{\mathrm{per}}_{L,M} = (Z^M + D^M)^L$, strict antipodal excess $(r^{t_1}+r^{t_2})/(1+r^{t_1+t_2}) > r^{t_1}$).
3. **Rate-vs-Prefactor Separation & Non-Asymptotic Mixing Cutoff (`lean/CutoffAndPrefactor.lean`, 13 audited declarations):** Walsh--Hadamard diagonalization, extensive $L r^N$ vs. intensive $r^N/L$ correlations, exact $\chi^2(\mu_{L,N},\pi_L) = (1+r^{2N})^L - 1$, and non-asymptotic two-sided total-variation cutoff bounds at $N_{\mathrm{cut}}(L) = \frac{\ln L}{2\ln(1/|\tanh\beta|)}$.
4. **Weyl--Rayleigh Additive Stability & Algebraic Onsager--Kaufman Resolution (`lean/PerturbationAndOnsager.lean`, 7 audited declarations):** Extent-uniform additive stability envelope $|\lambda_2|/\lambda_1 \le (|\tanh\beta|+\varepsilon)/(1-\varepsilon) < 1$ for $\|E\|_2 \le \varepsilon Z^L$ ($\varepsilon < (1-|\tanh\beta|)/2$), exact algebraic Onsager--Kaufman duality equivalence $e^{2\gamma}\tanh\beta < 1 \iff \sinh(2\beta)\sinh(2\gamma) < 1$, and complete resolution of Version 1's undecided cell $(\beta,\gamma)=(0.1,1.0) \to e^2\tanh(0.1) \approx 0.736452 < 1$ ($\kappa_{\mathrm{bp}} \approx 0.072341$).
5. **Five-Mechanism Sharp Counterexample Taxonomy (`lean/SharpCounterexamples.lean`, 7 audited declarations):** CE-1 (coupled $L=2$ witness $(p,q,r_w)=(3,1,4) \Rightarrow 64/109 > 1/2$ refuting Version 1's unqualified Corollaries 5.3--5.4 + general-$L$ $\tanh(L\beta)\to 1$), CE-2 ($\beta < 0$ sign-flip & oscillation), CE-3 (periodic antipode $r^m < \frac{2r^m}{1+r^{2m}} < 2r^m$), CE-4 (unbounded inhomogeneous couplings at $\gamma = 0$), and CE-5 (extensive prefactor divergence & $\chi^2(\delta_0,\pi_L) = 2^L - 1$).

## Quick Reproduction

```bash
# 1. Lean 4.36.0 zero-Mathlib build (-DwarningAsError=true) & 56-declaration axiom audit
lake build
lake env lean lean/AuditAxioms.lean

# 2. AST zero-float audit & exact rational/SymPy test suite
python3 src/ast_zero_float_audit.py
python3 src/exact_verify.py
pytest -v -W error

# 3. Regenerate vector figures and exact benchmarks
python3 scripts/generate_figures.py
```

See `VERIFICATION.md` for full audit logs and theorem cross-references.
