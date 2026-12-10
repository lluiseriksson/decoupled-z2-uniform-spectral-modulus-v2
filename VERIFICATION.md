# Verification Ledger (`ARR-2026-3EXXMXJD119J1R6R`, Version 2)

## 1. Standalone Zero-Mathlib Lean 4.36.0 Audit

- **Toolchain:** `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Compiler flags:** `-DwarningAsError=true` (strict zero-warning enforcement in `lakefile.toml`)
- **Audited headline declarations (`lean/AuditAxioms.lean`):** **56** across 5 modules:
  - `lean/RateCore.lean`: 16 declarations
  - `lean/TensorAndBoundary.lean`: 13 declarations
  - `lean/CutoffAndPrefactor.lean`: 13 declarations
  - `lean/PerturbationAndOnsager.lean`: 7 declarations
  - `lean/SharpCounterexamples.lean`: 7 declarations
- **Forbidden construct check:** `0 sorry`, `0 native_decide`, `0` custom `axiom` declarations across `lean/`.
- **Axiom envelope:** Every audited declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (with `bernoulli_one_add_ge` and `one_add_pow_mul_one_sub_le` completely axiom-free).

## 2. AST-Audited Zero-Float Exact Python Verification

- **Zero-float AST gate:** `python3 src/ast_zero_float_audit.py` enforces zero float literals, zero `float()`/`complex()` casts, and zero floating-point library imports (`math`, `numpy`, `scipy`, `cmath`, `mpmath`) across all files in `src/` and `tests/`.
- **Exact rational/SymPy suite:** `python3 src/exact_verify.py` and `pytest -v -W error` pass **9/9 tests** across 8 exact suites covering:
  1. All-$\beta$ decoupled transfer kernels ($L = 1..5$) and corrected $L \to L+1$ site-splitting identities;
  2. Two-factor Perron tensorization, localized coupled defects, and bounded inhomogeneous disorder;
  3. Exact free vs. periodic temporal boundary partitions and single-site correlations;
  4. Walsh diagonalization, rate-vs-prefactor scaling, and exact binomial $\chi^2$/TV cutoff up to $L=128$;
  5. Uniform Weyl--Rayleigh additive perturbation envelope;
  6. Exact symbolic Onsager--Kaufman duality & $L=2$ transfer-matrix eigenvalue match;
  7. All five sharp counterexample witnesses (CE-1..CE-5);
  8. Decoupled Gate A (formal/exact) + Gate B (coupled Kaufman--Onsager) governance check.

## 3. Coupled Finite-Extent Cross-Verification (`scripts/generate_figures.py`)

The Kaufman--Onsager spinor dispersion formula used for Table 2 and Figure 2(a) is asserted to agree to `< 1e-12` against direct $2^L \times 2^L$ symmetric transfer-matrix eigenvalues at $L \in \{2, 4, 6\}$ for all four $(\beta, \gamma)$ cells before exporting `figures/fig1_cutoff_and_prefactor.pdf`, `figures/fig2_onsager_and_counterexamples.pdf`, and `data/benchmarks.json`.
