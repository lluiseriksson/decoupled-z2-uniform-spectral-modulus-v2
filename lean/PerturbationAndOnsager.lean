/-
  PerturbationAndOnsager.lean
  Uniform-in-extent Weyl-Rayleigh additive stability envelope for K_L + E,
  exact algebraic Onsager-Kaufman duality equivalence (e^{2γ} tanh β < 1 <-> sinh 2β sinh 2γ < 1),
  exact zero-mode dispersion identity, monotonicity, and branch-point convergence gap
  resolving v1's undecided Onsager cell for ARR-2026-3EXXMXJD119J1R6R v2.
-/

import CutoffAndPrefactor

namespace RateWithoutExtent

section PerturbationAndOnsager

variable {F : Type} [OrderedField F]

/-! ## 1. All-Beta Lower Quadratic Form Bound & Weyl-Rayleigh Stability Envelope -/

/-- Helper: If |x|^2 ≤ M^2 y^2 (i.e. x^2 ≤ M^2 y^2) with M ≥ 0, y ≥ 0, then
    -M y ≤ x and x ≤ M y. -/
theorem abs_le_of_sq_le_sq {x B : F} (hB : f0 ≤ᶠ B) (hsq : fSq x ≤ᶠ fSq B) :
    fNeg B ≤ᶠ x ∧ x ≤ᶠ B := by
  have h1 : x ≤ᶠ B := by
    rcases le_total x B with hle | hgt
    · exact hle
    · -- B ≤ x => 0 ≤ B ≤ x => B^2 ≤ x^2, so x^2 = B^2 => (x-B)(x+B)=0
      have hge := fSq_le_fSq hB hgt
      have heq : fSq x = fSq B := le_antisymm hsq hge
      have hdiff : (x ⊟ B) ⊠ (x ⊞ B) = f0 := by
        have hid : (x ⊟ B) ⊠ (x ⊞ B) = fSq x ⊟ fSq B := by
          unfold fSq
          rw [left_distrib, right_distrib_sub, right_distrib_sub, mul_comm B x]
          show (x ⊠ x ⊞ fNeg (x ⊠ B)) ⊞ (x ⊠ B ⊞ fNeg (B ⊠ B)) = x ⊠ x ⊞ fNeg (B ⊠ B)
          rw [add_assoc (x ⊠ x), ← add_assoc (fNeg (x ⊠ B)) (x ⊠ B), add_left_neg, zero_add]
        rw [hid, heq, sub_self]
      rcases mul_eq_zero hdiff with hsub | hadd
      · rw [eq_of_sub_eq_zero hsub]; exact le_refl B
      · -- x + B = 0 and 0 ≤ B ≤ x => B = 0 and x = 0
        have hxnn : f0 ≤ᶠ x := le_trans hB hgt
        have hB0 : B = f0 := by
          have hle0 : B ≤ᶠ f0 := by
            have h := add_le_add_left hxnn B
            rw [add_zero, add_comm, hadd] at h; exact h
          exact le_antisymm hle0 hB
        have hx0 : x = f0 := by rw [hB0, add_zero] at hadd; exact hadd
        rw [hx0, hB0]; exact le_refl f0
  have h2 : fNeg B ≤ᶠ x := by
    have hsq_neg : fSq (fNeg x) ≤ᶠ fSq B := by rw [fSq_neg]; exact hsq
    rcases le_total (fNeg x) B with hle | hgt
    · have h := neg_le_neg hle; rw [neg_neg] at h; exact h
    · have hge := fSq_le_fSq hB hgt
      have heq : fSq (fNeg x) = fSq B := le_antisymm hsq_neg hge
      have hdiff : (fNeg x ⊟ B) ⊠ (fNeg x ⊞ B) = f0 := by
        have hid : (fNeg x ⊟ B) ⊠ (fNeg x ⊞ B) = fSq (fNeg x) ⊟ fSq B := by
          unfold fSq
          rw [left_distrib, right_distrib_sub, right_distrib_sub, mul_comm B (fNeg x)]
          show (fNeg x ⊠ fNeg x ⊞ fNeg (fNeg x ⊠ B)) ⊞ (fNeg x ⊠ B ⊞ fNeg (B ⊠ B)) =
               fNeg x ⊠ fNeg x ⊞ fNeg (B ⊠ B)
          rw [add_assoc (fNeg x ⊠ fNeg x), ← add_assoc (fNeg (fNeg x ⊠ B)) (fNeg x ⊠ B),
              add_left_neg, zero_add]
        rw [hid, heq, sub_self]
      rcases mul_eq_zero hdiff with hsub | hadd
      · have he : fNeg x = B := eq_of_sub_eq_zero hsub
        have h := congrArg fNeg he; rw [neg_neg] at h; rw [h]; exact le_refl (fNeg B)
      · have hxnn : f0 ≤ᶠ fNeg x := le_trans hB hgt
        have hB0 : B = f0 := by
          have hle0 : B ≤ᶠ f0 := by
            have h := add_le_add_left hxnn B
            rw [add_zero, add_comm, hadd] at h; exact h
          exact le_antisymm hle0 hB
        have hx0 : fNeg x = f0 := by rw [hB0, add_zero] at hadd; exact hadd
        have hx0' : x = f0 := by
          have h := congrArg fNeg hx0; rw [neg_neg, neg_zero] at h; exact h
        rw [hx0', hB0, neg_zero]; exact le_refl f0
  exact ⟨h2, h1⟩

/-- Helper: From ‖A u‖² ≤ C² ‖u‖² with C ≥ 0, we get -C ‖u‖² ≤ ⟨u, A u⟩ ≤ C ‖u‖². -/
theorem quadForm_bounds_of_op_bound {n : Nat} {A : Nat → Nat → F} {C : F}
    (hC : f0 ≤ᶠ C) (hA : ∀ u, normSq n (matVec n A u) ≤ᶠ fSq C ⊠ normSq n u) (u : Nat → F) :
    fNeg (C ⊠ normSq n u) ≤ᶠ quadForm n A u ∧ quadForm n A u ≤ᶠ C ⊠ normSq n u := by
  have hcs := cauchy_schwarz_sq n u (matVec n A u)
  have h1 := le_trans hcs (mul_le_mul_of_nonneg_left (hA u) (normSq_nonneg n u))
  have hrhs : normSq n u ⊠ (fSq C ⊠ normSq n u) = fSq (C ⊠ normSq n u) := by
    rw [fSq_mul, mul_comm (normSq n u), mul_assoc]
    rfl
  rw [hrhs] at h1
  exact abs_le_of_sq_le_sq (mul_nonneg hC (normSq_nonneg n u)) h1

/-- Theorem (All-Beta Lower Quadratic Form Bound on All of ℝ^{2^L}, No Orthogonality Required):
    For every L ≥ 1, every p, q > 0, and every u ∈ ℝ^{2^L}, with rho ≥ 0 satisfying
    rho² = (D/Z)², we have ⟨u, K_L u⟩ ≥ -rho · Z^L · ‖u‖². -/
theorem decKer_quadForm_lower_all_beta {p q rho : F} (hp : f0 <ᶠ p) (hq : f0 <ᶠ q)
    (hrho_nn : f0 ≤ᶠ rho) (hrho_sq : fSq rho = fSq ((p ⊟ q) ⊘ (p ⊞ q)))
    (L : Nat) (hL : 1 ≤ L) (u : Nat → F) :
    fNeg (rho ⊠ fPow (p ⊞ q) L ⊠ normSq (2 ^ L) u) ≤ᶠ quadForm (2 ^ L) (decKer L p q) u := by
  let c : F := meanUnif L u
  let u0 (σ : Nat) : F := c
  let up (σ : Nat) : F := centerUnif L u σ
  have hZpos : f0 <ᶠ p ⊞ q := add_pos hp hq
  have hZL_nn : f0 ≤ᶠ fPow (p ⊞ q) L := (fPow_pos hZpos L).1
  have hup_mean : vecSum (2 ^ L) up = f0 := centerUnif_mean_zero L u
  have horth_u0_up : dot (2 ^ L) u0 up = f0 := by
    unfold dot u0
    rw [fSum_mul_left]
    unfold vecSum at hup_mean
    rw [hup_mean, mul_zero]
  have hu_split : ∀ σ, u σ = u0 σ ⊞ up σ := fun σ => by
    unfold u0 up centerUnif; rw [add_comm, sub_add_cancel]
  have hnorm_split : normSq (2 ^ L) u = normSq (2 ^ L) u0 ⊞ normSq (2 ^ L) up := by
    have heq : normSq (2 ^ L) u = normSq (2 ^ L) (fun σ => u0 σ ⊞ up σ) := by
      unfold normSq dot; exact fSum_congr (fun σ _ => by rw [hu_split σ])
    rw [heq]
    exact normSq_add_orth (2 ^ L) u0 up horth_u0_up
  have hKu0 : ∀ σ, σ < 2 ^ L → matVec (2 ^ L) (decKer L p q) u0 σ = fPow (p ⊞ q) L ⊠ c := fun σ hσ => by
    unfold matVec u0
    rw [fSum_mul_right, decKer_rowSum L p q σ hσ]
  have hcross1 : dot (2 ^ L) up (matVec (2 ^ L) (decKer L p q) u0) = f0 := by
    unfold dot
    rw [fSum_congr (fun σ hσ => by rw [hKu0 σ hσ]), fSum_mul_right]
    unfold vecSum at hup_mean
    rw [hup_mean, zero_mul]
  have hcross2 : dot (2 ^ L) u0 (matVec (2 ^ L) (decKer L p q) up) = f0 := by
    rw [matVec_symm (fun i j _ _ => decKer_symm L p q i j), dot_comm, hcross1]
  have hquad_split : quadForm (2 ^ L) (decKer L p q) u =
      fPow (p ⊞ q) L ⊠ normSq (2 ^ L) u0 ⊞ quadForm (2 ^ L) (decKer L p q) up := by
    unfold quadForm
    have hKsplit : ∀ σ, matVec (2 ^ L) (decKer L p q) u σ =
        matVec (2 ^ L) (decKer L p q) u0 σ ⊞ matVec (2 ^ L) (decKer L p q) up σ := fun σ => by
      have h1 : matVec (2 ^ L) (decKer L p q) u σ =
          matVec (2 ^ L) (decKer L p q) (fun τ => u0 τ ⊞ up τ) σ := by
        unfold matVec; exact fSum_congr (fun τ _ => by rw [hu_split τ])
      rw [h1, matVec_add]
    have hdot_eq : dot (2 ^ L) u (matVec (2 ^ L) (decKer L p q) u) =
        dot (2 ^ L) (fun σ => u0 σ ⊞ up σ)
          (fun σ => matVec (2 ^ L) (decKer L p q) u0 σ ⊞ matVec (2 ^ L) (decKer L p q) up σ) := by
      unfold dot; exact fSum_congr (fun σ _ => by rw [hu_split σ, hKsplit σ])
    rw [hdot_eq, dot_add_left, dot_add_right, dot_add_right, hcross1, hcross2, add_zero, zero_add]
    congr 1
    unfold normSq dot u0
    rw [← fSum_mul_left]
    exact fSum_congr (fun σ hσ => by rw [hKu0 σ hσ, ← mul_assoc, mul_comm c (fPow (p ⊞ q) L), mul_assoc])
  -- Bound the fluctuation part from below: ⟨up, K_L up⟩ ≥ -rho Z^L ‖up‖²
  have hup_fluct : normSq (2 ^ L) (matVec (2 ^ L) (decKer L p q) up) ≤ᶠ
      fSq (rho ⊠ fPow (p ⊞ q) L) ⊠ normSq (2 ^ L) up := by
    rw [fSq_mul, hrho_sq]
    exact decKer_fluct_ratio_form hp hq L hL up hup_mean
  have hup_cs := cauchy_schwarz_sq (2 ^ L) up (matVec (2 ^ L) (decKer L p q) up)
  have hup_sq : fSq (quadForm (2 ^ L) (decKer L p q) up) ≤ᶠ
      fSq (rho ⊠ fPow (p ⊞ q) L ⊠ normSq (2 ^ L) up) := by
    have h1 := le_trans hup_cs (mul_le_mul_of_nonneg_left hup_fluct (normSq_nonneg (2 ^ L) up))
    have hrew : normSq (2 ^ L) up ⊠ (fSq (rho ⊠ fPow (p ⊞ q) L) ⊠ normSq (2 ^ L) up) =
        fSq (rho ⊠ fPow (p ⊞ q) L ⊠ normSq (2 ^ L) up) := by
      rw [mul_comm (normSq (2 ^ L) up), mul_assoc]
      exact (fSq_mul (rho ⊠ fPow (p ⊞ q) L) (normSq (2 ^ L) up)).symm
    rw [hrew] at h1
    exact h1
  have hup_low : fNeg (rho ⊠ fPow (p ⊞ q) L ⊠ normSq (2 ^ L) up) ≤ᶠ
      quadForm (2 ^ L) (decKer L p q) up :=
    (abs_le_of_sq_le_sq (mul_nonneg (mul_nonneg hrho_nn hZL_nn) (normSq_nonneg _ _)) hup_sq).1
  -- Since Z^L ‖u0‖² ≥ 0 ≥ -rho Z^L ‖u0‖², add the two parts!
  have hu0_low : fNeg (rho ⊠ fPow (p ⊞ q) L ⊠ normSq (2 ^ L) u0) ≤ᶠ
      fPow (p ⊞ q) L ⊠ normSq (2 ^ L) u0 := by
    have h1 : fNeg (rho ⊠ fPow (p ⊞ q) L ⊠ normSq (2 ^ L) u0) ≤ᶠ f0 := by
      have h := neg_le_neg (mul_nonneg (mul_nonneg hrho_nn hZL_nn) (normSq_nonneg (2 ^ L) u0))
      rw [neg_zero] at h; exact h
    exact le_trans h1 (mul_nonneg hZL_nn (normSq_nonneg (2 ^ L) u0))
  rw [hquad_split, hnorm_split, left_distrib, neg_add]
  exact add_le_add hu0_low hup_low

/-- Theorem (Weyl-Rayleigh Top Eigenvalue Lower Bound for Additive Perturbations K = K_L + E):
    If ‖E u‖² ≤ (ε Z^L)² ‖u‖² (ε ≥ 0), then the constant Rayleigh quotient satisfies
    ⟨1, (K_L + E) 1⟩ ≥ (1 - ε) Z^L ‖1‖². -/
theorem weyl_top_rayleigh_lower {p q eps : F} (hp : f0 <ᶠ p) (hq : f0 <ᶠ q)
    (heps : f0 ≤ᶠ eps) (L : Nat) (E : Nat → Nat → F)
    (hE : ∀ u, normSq (2 ^ L) (matVec (2 ^ L) E u) ≤ᶠ fSq (eps ⊠ fPow (p ⊞ q) L) ⊠ normSq (2 ^ L) u) :
    ((f1 ⊟ eps) ⊠ fPow (p ⊞ q) L) ⊠ normSq (2 ^ L) (fun _ => f1) ≤ᶠ
      quadForm (2 ^ L) (fun i j => decKer L p q i j ⊞ E i j) (fun _ => f1) := by
  have hZpos : f0 <ᶠ p ⊞ q := add_pos hp hq
  have hsplit : quadForm (2 ^ L) (fun i j => decKer L p q i j ⊞ E i j) (fun _ => f1) =
      quadForm (2 ^ L) (decKer L p q) (fun _ => f1) ⊞ quadForm (2 ^ L) E (fun _ => f1) := by
    unfold quadForm dot matVec
    rw [← fSum_add]
    apply fSum_congr; intro i _
    rw [← left_distrib, ← fSum_add]
    congr 1; apply fSum_congr; intro j _; exact right_distrib _ _ _
  have hK1 : quadForm (2 ^ L) (decKer L p q) (fun _ => f1) =
      fPow (p ⊞ q) L ⊠ normSq (2 ^ L) (fun _ => f1) := by
    unfold quadForm normSq dot
    rw [← fSum_mul_left]
    exact fSum_congr (fun i hi => by rw [decKer_const_eigen L p q i hi, one_mul, one_mul, mul_one])
  have hElow := (quadForm_bounds_of_op_bound (mul_nonneg heps (fPow_pos hZpos L).1) hE (fun _ => f1)).1
  rw [hsplit, hK1]
  have hlhs : ((f1 ⊟ eps) ⊠ fPow (p ⊞ q) L) ⊠ normSq (2 ^ L) (fun _ => f1) =
      fPow (p ⊞ q) L ⊠ normSq (2 ^ L) (fun _ => f1) ⊞
      fNeg ((eps ⊠ fPow (p ⊞ q) L) ⊠ normSq (2 ^ L) (fun _ => f1)) := by
    rw [right_distrib_sub, one_mul, right_distrib_sub]
  rw [hlhs]
  exact add_le_add_left hElow _

/-- Theorem (Weyl-Rayleigh Subleading Eigenvalue Upper Bound via 2D Span Intersection):
    Let K = K_L + E with ‖E u‖² ≤ (ε Z^L)² ‖u‖², and let v1, v2 be any two orthogonal
    nonzero eigenvectors of K with eigenvalues λ1 ≥ λ2. Then
      λ2 ≤ (rho + ε) Z^L   (where rho = |D|/Z),
    uniformly in L ≥ 1 with ZERO spectral decomposition required! -/
theorem weyl_subleading_upper {p q rho eps lam1 lam2 : F}
    (hp : f0 <ᶠ p) (hq : f0 <ᶠ q) (hrho_nn : f0 ≤ᶠ rho)
    (hrho_sq : fSq rho = fSq ((p ⊟ q) ⊘ (p ⊞ q))) (heps : f0 ≤ᶠ eps)
    (L : Nat) (hL : 1 ≤ L) (E : Nat → Nat → F)
    (hE : ∀ u, normSq (2 ^ L) (matVec (2 ^ L) E u) ≤ᶠ fSq (eps ⊠ fPow (p ⊞ q) L) ⊠ normSq (2 ^ L) u)
    (v1 v2 : Nat → F)
    (hv1_pos : f0 <ᶠ normSq (2 ^ L) v1) (hv2_pos : f0 <ᶠ normSq (2 ^ L) v2)
    (horth : dot (2 ^ L) v1 v2 = f0)
    (hlam_ord : lam2 ≤ᶠ lam1)
    (heig1 : ∀ i, i < 2 ^ L → matVec (2 ^ L) (fun r s => decKer L p q r s ⊞ E r s) v1 i = lam1 ⊠ v1 i)
    (heig2 : ∀ i, i < 2 ^ L → matVec (2 ^ L) (fun r s => decKer L p q r s ⊞ E r s) v2 i = lam2 ⊠ v2 i) :
    lam2 ≤ᶠ (rho ⊞ eps) ⊠ fPow (p ⊞ q) L := by
  have hZpos : f0 <ᶠ p ⊞ q := add_pos hp hq
  have hZL_nn : f0 ≤ᶠ fPow (p ⊞ q) L := (fPow_pos hZpos L).1
  let K (r s : Nat) : F := decKer L p q r s ⊞ E r s
  -- Construct nonzero u ∈ span(v1, v2) ∩ 1^⊥
  let s1 : F := vecSum (2 ^ L) v1
  let s2 : F := vecSum (2 ^ L) v2
  -- Helper: any u = a v1 + b v2 with a^2 + b^2 > 0 and vecSum u = 0 gives the bound
  have hfrom_u : ∀ a b : F, (a ≠ f0 ∨ b ≠ f0) →
      vecSum (2 ^ L) (fun i => a ⊠ v1 i ⊞ b ⊠ v2 i) = f0 →
      lam2 ≤ᶠ (rho ⊞ eps) ⊠ fPow (p ⊞ q) L := by
    intro a b hnz hmean
    let u (i : Nat) : F := a ⊠ v1 i ⊞ b ⊠ v2 i
    have hunorm : normSq (2 ^ L) u = fSq a ⊠ normSq (2 ^ L) v1 ⊞ fSq b ⊠ normSq (2 ^ L) v2 := by
      have ho : dot (2 ^ L) (fun i => a ⊠ v1 i) (fun i => b ⊠ v2 i) = f0 := by
        rw [dot_smul_left, dot_smul_right, horth, mul_zero, mul_zero]
      rw [normSq_add_orth (2 ^ L) _ _ ho, normSq_smul, normSq_smul]
    have hunorm_pos : f0 <ᶠ normSq (2 ^ L) u := by
      rw [hunorm]
      rcases hnz with ha | hb
      · have ha2 : f0 <ᶠ fSq a := ⟨sq_nonneg a, fun h => mul_ne_zero ha ha h.symm⟩
        exact add_pos_of_pos_of_nonneg (mul_pos ha2 hv1_pos) (mul_nonneg (sq_nonneg b) hv2_pos.1)
      · have hb2 : f0 <ᶠ fSq b := ⟨sq_nonneg b, fun h => mul_ne_zero hb hb h.symm⟩
        rw [add_comm]
        exact add_pos_of_pos_of_nonneg (mul_pos hb2 hv2_pos) (mul_nonneg (sq_nonneg a) hv1_pos.1)
    -- Lower bound: ⟨u, K u⟩ = lam1 a^2 ‖v1‖² + lam2 b^2 ‖v2‖² ≥ lam2 ‖u‖²
    have hKu : ∀ i, i < 2 ^ L → matVec (2 ^ L) K u i = (lam1 ⊠ a) ⊠ v1 i ⊞ (lam2 ⊠ b) ⊠ v2 i := by
      intro i hi
      unfold u
      rw [matVec_add, matVec_smul, matVec_smul, heig1 i hi, heig2 i hi,
          ← mul_assoc, ← mul_assoc, mul_comm a lam1, mul_comm b lam2]
    have hquad_u : quadForm (2 ^ L) K u =
        lam1 ⊠ (fSq a ⊠ normSq (2 ^ L) v1) ⊞ lam2 ⊠ (fSq b ⊠ normSq (2 ^ L) v2) := by
      unfold quadForm
      have hcongr : dot (2 ^ L) u (matVec (2 ^ L) K u) =
          dot (2 ^ L) (fun i => a ⊠ v1 i ⊞ b ⊠ v2 i)
            (fun i => (lam1 ⊠ a) ⊠ v1 i ⊞ (lam2 ⊠ b) ⊠ v2 i) := by
        unfold dot; exact fSum_congr (fun i hi => by rw [hKu i hi])
      rw [hcongr, dot_add_left, dot_add_right, dot_add_right,
          dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right,
          dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right,
          horth, dot_comm (2 ^ L) v2 v1, horth, mul_zero, mul_zero, mul_zero, mul_zero,
          add_zero, zero_add]
      congr 1
      · unfold normSq fSq
        rw [← mul_assoc, ← mul_assoc, mul_comm a lam1, mul_assoc, mul_assoc lam1 a, ← mul_assoc a a]
      · unfold normSq fSq
        rw [← mul_assoc, ← mul_assoc, mul_comm b lam2, mul_assoc, mul_assoc lam2 b, ← mul_assoc b b]
    have hlow : lam2 ⊠ normSq (2 ^ L) u ≤ᶠ quadForm (2 ^ L) K u := by
      rw [hquad_u, hunorm, left_distrib]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hlam_ord (mul_nonneg (sq_nonneg a) hv1_pos.1)) _
    -- Upper bound: ⟨u, K u⟩ = ⟨u, K_L u⟩ + ⟨u, E u⟩ ≤ (rho + eps) Z^L ‖u‖²
    have hsplit : quadForm (2 ^ L) K u = quadForm (2 ^ L) (decKer L p q) u ⊞ quadForm (2 ^ L) E u := by
      unfold quadForm dot matVec K
      rw [← fSum_add]
      apply fSum_congr; intro i _
      rw [← left_distrib, ← fSum_add]
      congr 1; apply fSum_congr; intro j _; exact right_distrib _ _ _
    have hK_up : quadForm (2 ^ L) (decKer L p q) u ≤ᶠ (rho ⊠ fPow (p ⊞ q) L) ⊠ normSq (2 ^ L) u := by
      have hfl := decKer_fluct_ratio_form hp hq L hL u hmean
      rw [← hrho_sq, ← fSq_mul] at hfl
      have hcs := cauchy_schwarz_sq (2 ^ L) u (matVec (2 ^ L) (decKer L p q) u)
      have h1 := le_trans hcs (mul_le_mul_of_nonneg_left hfl (normSq_nonneg (2 ^ L) u))
      have hrew : normSq (2 ^ L) u ⊠ (fSq (rho ⊠ fPow (p ⊞ q) L) ⊠ normSq (2 ^ L) u) =
          fSq ((rho ⊠ fPow (p ⊞ q) L) ⊠ normSq (2 ^ L) u) := by
        rw [mul_comm (normSq (2 ^ L) u), mul_assoc]
        exact (fSq_mul (rho ⊠ fPow (p ⊞ q) L) (normSq (2 ^ L) u)).symm
      rw [hrew] at h1
      exact (abs_le_of_sq_le_sq (mul_nonneg (mul_nonneg hrho_nn hZL_nn) (normSq_nonneg _ _)) h1).2
    have hE_up : quadForm (2 ^ L) E u ≤ᶠ (eps ⊠ fPow (p ⊞ q) L) ⊠ normSq (2 ^ L) u :=
      (quadForm_bounds_of_op_bound (mul_nonneg heps hZL_nn) hE u).2
    have hup : quadForm (2 ^ L) K u ≤ᶠ ((rho ⊞ eps) ⊠ fPow (p ⊞ q) L) ⊠ normSq (2 ^ L) u := by
      rw [hsplit, right_distrib, right_distrib]
      exact add_le_add hK_up hE_up
    exact le_of_mul_le_mul_right hunorm_pos (le_trans hlow hup)
  -- Now choose (a, b) explicitly
  by_cases hs1 : s1 = f0
  · apply hfrom_u f1 f0 (Or.inl (Ne.symm (zero_ne_one (F := F))))
    unfold vecSum
    rw [fSum_congr (fun i _ => by rw [one_mul, zero_mul, add_zero])]
    exact hs1
  · apply hfrom_u s2 (fNeg s1) (Or.inr (fun h => hs1 (by
      have h2 := congrArg fNeg h; rw [neg_neg, neg_zero] at h2; exact h2)))
    show fSum (2 ^ L) (fun i => s2 ⊠ v1 i ⊞ fNeg s1 ⊠ v2 i) = f0
    rw [fSum_add, fSum_mul_left, fSum_mul_left, neg_mul]
    show s2 ⊠ s1 ⊞ fNeg (s1 ⊠ s2) = f0
    rw [mul_comm s2 s1]
    exact add_right_neg (s1 ⊠ s2)

/-- Theorem (Weyl-Rayleigh Uniform Additive Stability Envelope, ALL L ≥ 1):
    For K = K_L + E with symmetric E satisfying ‖E u‖² ≤ (ε Z^L)² ‖u‖² and
    0 ≤ ε < (1 - rho) / 2, any eigenvalue λ2 orthogonal to an eigenvector with
    λ1 ≥ (1 - ε) Z^L (and λ2 ≤ λ1) satisfies
      -(rho + ε) Z^L ≤ λ2 ≤ (rho + ε) Z^L  and  |λ2| / λ1 ≤ (rho + ε) / (1 - ε) < 1
    uniformly in ALL extents L ≥ 1. -/
theorem weyl_additive_stability_envelope {p q rho eps lam1 lam2 : F}
    (hp : f0 <ᶠ p) (hq : f0 <ᶠ q) (hrho_nn : f0 ≤ᶠ rho)
    (hrho_sq : fSq rho = fSq ((p ⊟ q) ⊘ (p ⊞ q))) (heps : f0 ≤ᶠ eps)
    (hmargin : rho ⊞ f2 ⊠ eps <ᶠ f1)
    (L : Nat) (hL : 1 ≤ L) (E : Nat → Nat → F)
    (hE : ∀ u, normSq (2 ^ L) (matVec (2 ^ L) E u) ≤ᶠ fSq (eps ⊠ fPow (p ⊞ q) L) ⊠ normSq (2 ^ L) u)
    (v1 v2 : Nat → F)
    (hv1_pos : f0 <ᶠ normSq (2 ^ L) v1) (hv2_pos : f0 <ᶠ normSq (2 ^ L) v2)
    (horth : dot (2 ^ L) v1 v2 = f0)
    (hlam1_lo : (f1 ⊟ eps) ⊠ fPow (p ⊞ q) L ≤ᶠ lam1)
    (hlam_ord : lam2 ≤ᶠ lam1)
    (heig1 : ∀ i, i < 2 ^ L → matVec (2 ^ L) (fun r s => decKer L p q r s ⊞ E r s) v1 i = lam1 ⊠ v1 i)
    (heig2 : ∀ i, i < 2 ^ L → matVec (2 ^ L) (fun r s => decKer L p q r s ⊞ E r s) v2 i = lam2 ⊠ v2 i) :
    fSq (lam2 ⊘ lam1) ≤ᶠ fSq ((rho ⊞ eps) ⊘ (f1 ⊟ eps)) ∧
    (rho ⊞ eps) ⊘ (f1 ⊟ eps) <ᶠ f1 := by
  have hZpos : f0 <ᶠ p ⊞ q := add_pos hp hq
  have hZLpos : f0 <ᶠ fPow (p ⊞ q) L := fPow_pos hZpos L
  have h1meps_pos : f0 <ᶠ f1 ⊟ eps := by
    have heps_lt1 : eps <ᶠ f1 := by
      have h1 : eps ≤ᶠ rho ⊞ f2 ⊠ eps := by
        have h2e : eps ≤ᶠ f2 ⊠ eps := by
          unfold f2; rw [right_distrib, one_mul]
          have h := add_le_add_left heps eps; rw [add_zero] at h; exact h
        have h := add_le_add hrho_nn h2e; rw [zero_add] at h; exact h
      exact lt_of_le_of_lt h1 hmargin
    exact ⟨sub_nonneg_of_le heps_lt1.1, fun h => heps_lt1.2 (eq_of_sub_eq_zero h.symm).symm⟩
  have hlam1_pos : f0 <ᶠ lam1 := lt_of_lt_of_le (mul_pos h1meps_pos hZLpos) hlam1_lo
  -- Upper bound: lam2 ≤ (rho + eps) Z^L
  have hup := weyl_subleading_upper hp hq hrho_nn hrho_sq heps L hL E hE v1 v2 hv1_pos hv2_pos horth hlam_ord heig1 heig2
  -- Lower bound: lam2 ≥ -(rho + eps) Z^L from decKer_quadForm_lower_all_beta + E lower bound
  have hlow : fNeg ((rho ⊞ eps) ⊠ fPow (p ⊞ q) L) ≤ᶠ lam2 := by
    have hq_eig : quadForm (2 ^ L) (fun r s => decKer L p q r s ⊞ E r s) v2 =
        lam2 ⊠ normSq (2 ^ L) v2 := by
      unfold quadForm normSq dot
      rw [← fSum_mul_left]
      exact fSum_congr (fun i hi => by rw [heig2 i hi, ← mul_assoc, mul_comm (v2 i) lam2, mul_assoc])
    have hsplit : quadForm (2 ^ L) (fun r s => decKer L p q r s ⊞ E r s) v2 =
        quadForm (2 ^ L) (decKer L p q) v2 ⊞ quadForm (2 ^ L) E v2 := by
      unfold quadForm dot matVec
      rw [← fSum_add]
      apply fSum_congr; intro i _
      rw [← left_distrib, ← fSum_add]
      congr 1; apply fSum_congr; intro j _; exact right_distrib _ _ _
    have hKl := decKer_quadForm_lower_all_beta hp hq hrho_nn hrho_sq L hL v2
    have hEl := (quadForm_bounds_of_op_bound (mul_nonneg heps hZLpos.1) hE v2).1
    have hcomb := add_le_add hKl hEl
    rw [← hsplit, hq_eig] at hcomb
    have hlhs : fNeg (rho ⊠ fPow (p ⊞ q) L ⊠ normSq (2 ^ L) v2) ⊞
        fNeg (eps ⊠ fPow (p ⊞ q) L ⊠ normSq (2 ^ L) v2) =
        fNeg ((rho ⊞ eps) ⊠ fPow (p ⊞ q) L) ⊠ normSq (2 ^ L) v2 := by
      rw [← neg_add, ← right_distrib, ← right_distrib, neg_mul]
    rw [hlhs] at hcomb
    exact le_of_mul_le_mul_right hv2_pos hcomb
  -- Therefore lam2^2 ≤ ((rho + eps) Z^L)^2
  have hlam2_sq : fSq lam2 ≤ᶠ fSq ((rho ⊞ eps) ⊠ fPow (p ⊞ q) L) := by
    have hBnn : f0 ≤ᶠ (rho ⊞ eps) ⊠ fPow (p ⊞ q) L :=
      mul_nonneg (by have h := add_le_add hrho_nn heps; rw [zero_add] at h; exact h) hZLpos.1
    rcases le_total f0 lam2 with hpos | hneg
    · exact fSq_le_fSq hpos hup
    · rw [← fSq_neg lam2]
      have hn : fNeg lam2 ≤ᶠ (rho ⊞ eps) ⊠ fPow (p ⊞ q) L := by
        have h := neg_le_neg hlow; rw [neg_neg] at h; exact h
      exact fSq_le_fSq (neg_nonneg_of_nonpos hneg) hn
  -- Part 1: (lam2/lam1)^2 ≤ ((rho+eps)/(1-eps))^2
  refine And.intro ?_ ?_
  · rw [fSq_div _ _ (Ne.symm hlam1_pos.2), fSq_div _ _ (Ne.symm h1meps_pos.2)]
    have hlam1_sq_lo : fSq ((f1 ⊟ eps) ⊠ fPow (p ⊞ q) L) ≤ᶠ fSq lam1 :=
      fSq_le_fSq (mul_pos h1meps_pos hZLpos).1 hlam1_lo
    have hlam1_sq_pos : f0 <ᶠ fSq lam1 := mul_pos hlam1_pos hlam1_pos
    have hden_pos : f0 <ᶠ fSq (f1 ⊟ eps) := mul_pos h1meps_pos h1meps_pos
    rw [div_le_iff hlam1_sq_pos]
    have h1 := mul_le_mul_of_nonneg_left hlam1_sq_lo (div_nonneg (sq_nonneg (rho ⊞ eps)) hden_pos)
    have hsimp : (fSq (rho ⊞ eps) ⊘ fSq (f1 ⊟ eps)) ⊠ fSq ((f1 ⊟ eps) ⊠ fPow (p ⊞ q) L) =
        fSq ((rho ⊞ eps) ⊠ fPow (p ⊞ q) L) := by
      rw [fSq_mul (f1 ⊟ eps), fSq_mul (rho ⊞ eps), ← mul_assoc, div_mul_cancel (Ne.symm hden_pos.2)]
    rw [hsimp] at h1
    exact le_trans hlam2_sq h1
  · -- Part 2: (rho + eps) / (1 - eps) < 1 <=> rho + 2 eps < 1
    have hlt_mul : rho ⊞ eps <ᶠ f1 ⊟ eps := by
      have h1 : (rho ⊞ eps) ⊞ eps <ᶠ f1 := by
        have heq : (rho ⊞ eps) ⊞ eps = rho ⊞ f2 ⊠ eps := by
          rw [add_assoc]; congr 1; unfold f2; rw [right_distrib, one_mul]
        rw [heq]; exact hmargin
      refine ⟨?_, ?_⟩
      · have h := add_le_add_right h1.1 (fNeg eps)
        rw [add_assoc (rho ⊞ eps) eps (fNeg eps), add_right_neg, add_zero] at h; exact h
      · intro heq
        have h := congrArg (fun x => x ⊞ eps) heq
        rw [sub_add_cancel] at h
        exact h1.2 h
    have hle : (rho ⊞ eps) ⊘ (f1 ⊟ eps) ≤ᶠ f1 :=
      (div_le_iff h1meps_pos).mpr (by rw [one_mul]; exact hlt_mul.1)
    refine ⟨hle, ?_⟩
    intro heq
    have h := congrArg (fun x => x ⊠ (f1 ⊟ eps)) heq
    rw [div_mul_cancel (Ne.symm h1meps_pos.2), one_mul] at h
    exact hlt_mul.2 h

/-! ## 2. Exact Onsager-Kaufman Algebraic Duality & Dispersion Theorems -/

/-- Algebraic hyperbolic functions in exponential coordinates p = e^β > 1, u = e^γ ≥ 1. -/
def algTanh (p : F) : F := (fSq p ⊟ f1) ⊘ (fSq p ⊞ f1)
def algSinh2 (p : F) : F := (fPow p 4 ⊟ f1) ⊘ (f2 ⊠ fSq p)
def algCosh2 (p : F) : F := (fPow p 4 ⊞ f1) ⊘ (f2 ⊠ fSq p)
/-- Dual hyperbolic functions cosh(2β*) and sinh(2β*) from tanh(β*) = e^{-2β} = 1/p². -/
def dualCosh2 (p : F) : F := (fPow p 4 ⊞ f1) ⊘ (fPow p 4 ⊟ f1)
def dualSinh2 (p : F) : F := (f2 ⊠ fSq p) ⊘ (fPow p 4 ⊟ f1)

theorem diff_sq_one (x : F) : (x ⊟ f1) ⊠ (x ⊞ f1) = fSq x ⊟ f1 := by
  unfold fSq
  rw [left_distrib, right_distrib_sub, right_distrib_sub, one_mul, mul_one, one_mul]
  show (x ⊠ x ⊞ fNeg x) ⊞ (x ⊞ fNeg f1) = x ⊠ x ⊞ fNeg f1
  rw [add_assoc (x ⊠ x), ← add_assoc (fNeg x) x, add_left_neg, zero_add]

theorem fSq_add_one (x : F) : fSq (x ⊞ f1) = fSq x ⊞ f1 ⊞ f2 ⊠ x := by
  unfold fSq
  rw [left_distrib, right_distrib, right_distrib, one_mul, mul_one, one_mul]
  rw [add_assoc (x ⊠ x), ← add_assoc x x, add_comm (x ⊞ x) f1, ← add_assoc (x ⊠ x)]
  congr 1; unfold f2; rw [right_distrib, one_mul]

theorem fSq_sub_one_sq (x : F) : fSq (x ⊟ f1) = fSq x ⊞ f1 ⊟ f2 ⊠ x := by
  unfold fSq
  rw [left_distrib_sub, right_distrib_sub, right_distrib_sub, one_mul, mul_one, one_mul]
  show (x ⊠ x ⊞ fNeg x) ⊞ fNeg (x ⊞ fNeg f1) = (x ⊠ x ⊞ f1) ⊞ fNeg (f2 ⊠ x)
  rw [neg_add, neg_neg, add_assoc (x ⊠ x), ← add_assoc (fNeg x) (fNeg x),
      add_comm (fNeg x ⊞ fNeg x) f1, ← add_assoc (x ⊠ x)]
  congr 1; unfold f2; rw [right_distrib, one_mul, neg_add]

theorem gt_one_sq {x : F} (hx : f1 <ᶠ x) : f1 <ᶠ fSq x := by
  have hx_pos : f0 <ᶠ x := lt_trans zero_lt_one hx
  have h1 := mul_le_mul hx.1 hx.1 zero_le_one hx_pos.1
  rw [one_mul] at h1
  refine ⟨h1, fun heq => ?_⟩
  have hdiff : (x ⊟ f1) ⊠ (x ⊞ f1) = f0 := by rw [diff_sq_one, ← heq, sub_self]
  rcases mul_eq_zero hdiff with hsub | hadd
  · exact hx.2 (eq_of_sub_eq_zero hsub).symm
  · exact (add_pos hx_pos zero_lt_one).2 hadd.symm

theorem alg_p4_eq_sq_sq (p : F) : fPow p 4 = fSq (fSq p) := by
  simp only [fPow, fSq, one_mul, mul_assoc]

theorem alg_p4_sub_one (p : F) : fPow p 4 ⊟ f1 = (fSq p ⊟ f1) ⊠ (fSq p ⊞ f1) := by
  rw [alg_p4_eq_sq_sq, diff_sq_one]

/-- Theorem (Exact Algebraic Onsager Duality Equivalence):
    For all p > 1 (β > 0) and u ≥ 1 (γ ≥ 0),
      e^{2γ} tanh β < 1   ↔   sinh(2β) · sinh(2γ) < 1. -/
theorem onsager_duality_exact_equiv {p u : F} (hp : f1 <ᶠ p) (hu : f1 ≤ᶠ u) :
    fSq u ⊠ algTanh p <ᶠ f1 ↔ algSinh2 p ⊠ algSinh2 u <ᶠ f1 := by
  have hp_pos : f0 <ᶠ p := lt_trans zero_lt_one hp
  have hu_pos : f0 <ᶠ u := lt_of_lt_of_le zero_lt_one hu
  have hp2_gt1 : f1 <ᶠ fSq p := gt_one_sq hp
  have hp2_sub_pos : f0 <ᶠ fSq p ⊟ f1 :=
    ⟨sub_nonneg_of_le hp2_gt1.1, fun h => hp2_gt1.2 (eq_of_sub_eq_zero h.symm).symm⟩
  have hp2_add_pos : f0 <ᶠ fSq p ⊞ f1 := add_pos (mul_pos hp_pos hp_pos) zero_lt_one
  have hu2_pos : f0 <ᶠ fSq u := mul_pos hu_pos hu_pos
  have hp2_pos : f0 <ᶠ fSq p := mul_pos hp_pos hp_pos
  have h4p2u2_pos : f0 <ᶠ (f2 ⊠ fSq p) ⊠ (f2 ⊠ fSq u) :=
    mul_pos (mul_pos zero_lt_two hp2_pos) (mul_pos zero_lt_two hu2_pos)
  -- Key polynomial factorization:
  -- 4 p² u² (1 - sinh(2β) sinh(2γ)) = ((p²+1) - u²(p²-1)) · (u²(p²+1) + (p²-1))!
  have hkey : ((f2 ⊠ fSq p) ⊠ (f2 ⊠ fSq u)) ⊠ (f1 ⊟ algSinh2 p ⊠ algSinh2 u) =
      ((fSq p ⊞ f1) ⊟ fSq u ⊠ (fSq p ⊟ f1)) ⊠ (fSq u ⊠ (fSq p ⊞ f1) ⊞ (fSq p ⊟ f1)) := by
    let P := fSq p
    let U := fSq u
    have hden_ne : (f2 ⊠ P) ⊠ (f2 ⊠ U) ≠ f0 := Ne.symm h4p2u2_pos.2
    have hsinh_prod : ((f2 ⊠ P) ⊠ (f2 ⊠ U)) ⊠ (algSinh2 p ⊠ algSinh2 u) =
        (fPow p 4 ⊟ f1) ⊠ (fPow u 4 ⊟ f1) := by
      unfold algSinh2
      have hre : ((f2 ⊠ P) ⊠ (f2 ⊠ U)) ⊠ (((fPow p 4 ⊟ f1) ⊘ (f2 ⊠ P)) ⊠ ((fPow u 4 ⊟ f1) ⊘ (f2 ⊠ U))) =
          (((fPow p 4 ⊟ f1) ⊘ (f2 ⊠ P)) ⊠ (f2 ⊠ P)) ⊠ (((fPow u 4 ⊟ f1) ⊘ (f2 ⊠ U)) ⊠ (f2 ⊠ U)) := by
        let a := f2 ⊠ P
        let b := f2 ⊠ U
        let x := (fPow p 4 ⊟ f1) ⊘ a
        let y := (fPow u 4 ⊟ f1) ⊘ b
        show (a ⊠ b) ⊠ (x ⊠ y) = (x ⊠ a) ⊠ (y ⊠ b)
        calc (a ⊠ b) ⊠ (x ⊠ y)
            = a ⊠ (b ⊠ (x ⊠ y)) := mul_assoc _ _ _
          _ = a ⊠ (x ⊠ (b ⊠ y)) := by rw [← mul_assoc b x y, mul_comm b x, mul_assoc x b y]
          _ = (a ⊠ x) ⊠ (b ⊠ y) := (mul_assoc _ _ _).symm
          _ = (x ⊠ a) ⊠ (y ⊠ b) := by rw [mul_comm a x, mul_comm b y]
      rw [hre, div_mul_cancel (Ne.symm (mul_pos zero_lt_two hp2_pos).2),
          div_mul_cancel (Ne.symm (mul_pos zero_lt_two hu2_pos).2)]
    rw [left_distrib_sub, mul_one, hsinh_prod, alg_p4_sub_one p, alg_p4_sub_one u]
    -- Show 4 P U - (P-1)(P+1)(U-1)(U+1) = ((P+1) - U(P-1))(U(P+1) + (P-1))
    -- Let A = P + 1, B = P - 1. Note A^2 - B^2 = 4 P!
    let A := P ⊞ f1
    let B := P ⊟ f1
    have h4P : f4 ⊠ P = fSq A ⊟ fSq B := by
      unfold A B
      rw [fSq_add_one P, fSq_sub_one_sq P]
      let S := fSq P ⊞ f1
      let T := f2 ⊠ P
      show f4 ⊠ P = (S ⊞ T) ⊞ fNeg (S ⊞ fNeg T)
      rw [neg_add, neg_neg, add_assoc S T, ← add_assoc T (fNeg S) T, add_comm T (fNeg S),
          add_assoc (fNeg S) T T, ← add_assoc S (fNeg S), add_right_neg, zero_add]
      unfold f4 T f2
      rw [right_distrib, right_distrib, one_mul, right_distrib, one_mul]
    have hlhs_4PU : (f2 ⊠ P) ⊠ (f2 ⊠ U) = (fSq A ⊟ fSq B) ⊠ U := by
      rw [← h4P]; unfold f4
      calc (f2 ⊠ P) ⊠ (f2 ⊠ U)
          = f2 ⊠ (P ⊠ (f2 ⊠ U)) := mul_assoc _ _ _
        _ = f2 ⊠ ((f2 ⊠ P) ⊠ U) := by rw [← mul_assoc P f2 U, mul_comm P f2]
        _ = ((f2 ⊠ f2) ⊠ P) ⊠ U := by rw [← mul_assoc f2 (f2 ⊠ P) U, ← mul_assoc f2 f2 P]
    have hU2_m1 : (U ⊟ f1) ⊠ (U ⊞ f1) = fSq U ⊟ f1 := diff_sq_one U
    rw [hlhs_4PU, hU2_m1]
    -- Both sides expand to A^2 U - B^2 U - A B U^2 + A B = (A - U B)(U A + B)
    show (fSq A ⊟ fSq B) ⊠ U ⊟ (B ⊠ A) ⊠ (fSq U ⊟ f1) = (A ⊟ U ⊠ B) ⊠ (U ⊠ A ⊞ B)
    have hrhs_exp : (A ⊟ U ⊠ B) ⊠ (U ⊠ A ⊞ B) =
        (fSq A ⊠ U ⊞ A ⊠ B) ⊟ (fSq U ⊠ (A ⊠ B) ⊞ fSq B ⊠ U) := by
      rw [left_distrib, right_distrib_sub, right_distrib_sub]
      have t1 : A ⊠ (U ⊠ A) = fSq A ⊠ U := by
        unfold fSq; rw [← mul_assoc, mul_comm A U, mul_assoc, mul_comm U (A ⊠ A)]
      have t2 : (U ⊠ B) ⊠ (U ⊠ A) = fSq U ⊠ (A ⊠ B) := by
        unfold fSq
        calc (U ⊠ B) ⊠ (U ⊠ A)
            = U ⊠ (B ⊠ (U ⊠ A)) := mul_assoc _ _ _
          _ = U ⊠ (U ⊠ (A ⊠ B)) := by rw [← mul_assoc B U A, mul_comm B U, mul_assoc U B A, mul_comm B A]
          _ = (U ⊠ U) ⊠ (A ⊠ B) := (mul_assoc _ _ _).symm
      have t3 : (U ⊠ B) ⊠ B = fSq B ⊠ U := by unfold fSq; rw [mul_assoc, mul_comm U]
      rw [t1, t2, t3]
      show (fSq A ⊠ U ⊞ fNeg (fSq U ⊠ (A ⊠ B))) ⊞ (A ⊠ B ⊞ fNeg (fSq B ⊠ U)) =
        (fSq A ⊠ U ⊞ A ⊠ B) ⊞ fNeg (fSq U ⊠ (A ⊠ B) ⊞ fSq B ⊠ U)
      rw [neg_add, add_assoc (fSq A ⊠ U), ← add_assoc (fNeg (fSq U ⊠ (A ⊠ B))) (A ⊠ B),
          add_comm (fNeg (fSq U ⊠ (A ⊠ B))) (A ⊠ B), add_assoc (A ⊠ B), ← add_assoc]
    rw [hrhs_exp, right_distrib_sub, left_distrib_sub, mul_one, mul_comm B A, mul_comm (A ⊠ B) (fSq U)]
    show (fSq A ⊠ U ⊞ fNeg (fSq B ⊠ U)) ⊞ fNeg (fSq U ⊠ (A ⊠ B) ⊞ fNeg (A ⊠ B)) =
      (fSq A ⊠ U ⊞ A ⊠ B) ⊞ fNeg (fSq U ⊠ (A ⊠ B) ⊞ fSq B ⊠ U)
    rw [neg_add, neg_neg, neg_add]
    let x1 := fSq A ⊠ U; let x2 := fNeg (fSq B ⊠ U); let x3 := fNeg (fSq U ⊠ (A ⊠ B)); let x4 := A ⊠ B
    show (x1 ⊞ x2) ⊞ (x3 ⊞ x4) = (x1 ⊞ x4) ⊞ (x3 ⊞ x2)
    rw [add_assoc x1 x2, ← add_assoc x2 x3 x4, add_comm x2 x3, add_assoc x3 x2 x4,
        add_comm x2 x4, ← add_assoc x3 x4 x2, add_comm x3 x4, add_assoc x4 x3 x2, ← add_assoc x1 x4]
  -- Now note second factor fSq u * (p^2+1) + (p^2-1) > 0 strictly!
  have hfac2_pos : f0 <ᶠ fSq u ⊠ (fSq p ⊞ f1) ⊞ (fSq p ⊟ f1) :=
    add_pos (mul_pos hu2_pos hp2_add_pos) hp2_sub_pos
  -- Equivalence: u^2 tanh < 1 <=> (p^2+1) - u^2(p^2-1) > 0 <=> 1 - sinh(2β) sinh(2γ) > 0
  have h1 : fSq u ⊠ algTanh p <ᶠ f1 ↔ f0 <ᶠ (fSq p ⊞ f1) ⊟ fSq u ⊠ (fSq p ⊟ f1) := by
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    · have hm : fSq u ⊠ (fSq p ⊟ f1) <ᶠ fSq p ⊞ f1 := by
        have hdiv : (fSq u ⊠ (fSq p ⊟ f1)) ⊘ (fSq p ⊞ f1) ≤ᶠ f1 := by
          show (fSq u ⊠ (fSq p ⊟ f1)) ⊠ fInv (fSq p ⊞ f1) ≤ᶠ f1
          rw [mul_assoc]; exact h.1
        have hle := (div_le_iff hp2_add_pos).mp hdiv
        rw [one_mul] at hle
        refine ⟨hle, fun heq => h.2 ?_⟩
        unfold algTanh fDiv
        rw [← mul_assoc, heq, mul_inv_cancel (Ne.symm hp2_add_pos.2)]
      exact ⟨sub_nonneg_of_le hm.1, fun hz => hm.2 (eq_of_sub_eq_zero hz.symm).symm⟩
    · have hm : fSq u ⊠ (fSq p ⊟ f1) <ᶠ fSq p ⊞ f1 := by
        refine ⟨le_of_sub_nonneg h.1, fun heq => ?_⟩
        rw [heq, sub_self] at h; exact h.2 rfl
      have hle : fSq u ⊠ algTanh p ≤ᶠ f1 := by
        unfold algTanh fDiv
        rw [← mul_assoc]
        exact (div_le_iff hp2_add_pos).mpr (by rw [one_mul]; exact hm.1)
      refine ⟨hle, fun heq => hm.2 ?_⟩
      have h2 := congrArg (fun x => x ⊠ (fSq p ⊞ f1)) heq
      unfold algTanh at h2
      rw [mul_assoc, div_mul_cancel (Ne.symm hp2_add_pos.2), one_mul] at h2
      exact h2
  have h2 : f0 <ᶠ (fSq p ⊞ f1) ⊟ fSq u ⊠ (fSq p ⊟ f1) ↔ algSinh2 p ⊠ algSinh2 u <ᶠ f1 := by
    refine Iff.intro (fun hpos => ?_) (fun hlt => ?_)
    · have hprod : f0 <ᶠ ((f2 ⊠ fSq p) ⊠ (f2 ⊠ fSq u)) ⊠ (f1 ⊟ algSinh2 p ⊠ algSinh2 u) := by
        rw [hkey]; exact mul_pos hpos hfac2_pos
      have hsub : f0 <ᶠ f1 ⊟ algSinh2 p ⊠ algSinh2 u := by
        have hmul : ((f2 ⊠ fSq p) ⊠ (f2 ⊠ fSq u)) ⊠ f0 ≤ᶠ
            ((f2 ⊠ fSq p) ⊠ (f2 ⊠ fSq u)) ⊠ (f1 ⊟ algSinh2 p ⊠ algSinh2 u) := by
          rw [mul_zero]; exact hprod.1
        have hle := le_of_mul_le_mul_left h4p2u2_pos hmul
        refine ⟨hle, fun hz => ?_⟩
        rw [← hz, mul_zero] at hprod; exact hprod.2 rfl
      refine ⟨le_of_sub_nonneg hsub.1, fun heq => ?_⟩
      rw [heq, sub_self] at hsub; exact hsub.2 rfl
    · have hsub : f0 <ᶠ f1 ⊟ algSinh2 p ⊠ algSinh2 u :=
        ⟨sub_nonneg_of_le hlt.1, fun hz => hlt.2 (eq_of_sub_eq_zero hz.symm).symm⟩
      have hprod : f0 <ᶠ ((fSq p ⊞ f1) ⊟ fSq u ⊠ (fSq p ⊟ f1)) ⊠ (fSq u ⊠ (fSq p ⊞ f1) ⊞ (fSq p ⊟ f1)) := by
        rw [← hkey]; exact mul_pos h4p2u2_pos hsub
      have hmul : f0 ⊠ (fSq u ⊠ (fSq p ⊞ f1) ⊞ (fSq p ⊟ f1)) ≤ᶠ
          ((fSq p ⊞ f1) ⊟ fSq u ⊠ (fSq p ⊟ f1)) ⊠ (fSq u ⊠ (fSq p ⊞ f1) ⊞ (fSq p ⊟ f1)) := by
        rw [zero_mul]; exact hprod.1
      have hle := le_of_mul_le_mul_right hfac2_pos hmul
      refine ⟨hle, fun hz => ?_⟩
      rw [← hz, zero_mul] at hprod; exact hprod.2 rfl
  exact Iff.trans h1 h2

/-- Theorem (Exact Zero-Mode Onsager Dispersion Identity):
    For all p > 1 and u > 0, with r = tanh(β) = (p²-1)/(p²+1),
      cosh(2β*) cosh(2γ) - sinh(2β*) sinh(2γ) = (u² r + (u² r)⁻¹) / 2 ≥ 1,
    with equality if and only if u² r = 1 (the Onsager critical curve). -/
theorem onsager_zero_mode_cosh {p u : F} (hp : f1 <ᶠ p) (hu : f0 <ᶠ u) :
    dualCosh2 p ⊠ algCosh2 u ⊟ dualSinh2 p ⊠ algSinh2 u =
      (fSq u ⊠ algTanh p ⊞ fInv (fSq u ⊠ algTanh p)) ⊘ f2 ∧
    f1 ≤ᶠ dualCosh2 p ⊠ algCosh2 u ⊟ dualSinh2 p ⊠ algSinh2 u := by
  have hp_pos : f0 <ᶠ p := lt_trans zero_lt_one hp
  have hp2_pos : f0 <ᶠ fSq p := mul_pos hp_pos hp_pos
  have hu2_pos : f0 <ᶠ fSq u := mul_pos hu hu
  have hp2_gt1 : f1 <ᶠ fSq p := gt_one_sq hp
  have hp2_sub_pos : f0 <ᶠ fSq p ⊟ f1 :=
    ⟨sub_nonneg_of_le hp2_gt1.1, fun h => hp2_gt1.2 (eq_of_sub_eq_zero h.symm).symm⟩
  have hp2_add_pos : f0 <ᶠ fSq p ⊞ f1 := add_pos hp2_pos zero_lt_one
  have hp4_sub_pos : f0 <ᶠ fPow p 4 ⊟ f1 := by
    rw [alg_p4_sub_one]; exact mul_pos hp2_sub_pos hp2_add_pos
  have hr_pos : f0 <ᶠ algTanh p := div_pos hp2_sub_pos hp2_add_pos
  have hur_pos : f0 <ᶠ fSq u ⊠ algTanh p := mul_pos hu2_pos hr_pos
  have hden_pos : f0 <ᶠ (fPow p 4 ⊟ f1) ⊠ (f2 ⊠ fSq u) :=
    mul_pos hp4_sub_pos (mul_pos zero_lt_two hu2_pos)
  have hden_ne : (fPow p 4 ⊟ f1) ⊠ (f2 ⊠ fSq u) ≠ f0 := Ne.symm hden_pos.2
  have heq : dualCosh2 p ⊠ algCosh2 u ⊟ dualSinh2 p ⊠ algSinh2 u =
      (fSq u ⊠ algTanh p ⊞ fInv (fSq u ⊠ algTanh p)) ⊘ f2 := by
    -- Multiply both sides by the positive common denominator D = (p^4 - 1) * (2 u^2)
    let D := (fPow p 4 ⊟ f1) ⊠ (f2 ⊠ fSq u)
    have hmul_eq : (dualCosh2 p ⊠ algCosh2 u ⊟ dualSinh2 p ⊠ algSinh2 u) ⊠ D =
        ((fSq u ⊠ algTanh p ⊞ fInv (fSq u ⊠ algTanh p)) ⊘ f2) ⊠ D := by
      have hinv_ur : fInv (fSq u ⊠ algTanh p) = (fSq p ⊞ f1) ⊘ (fSq u ⊠ (fSq p ⊟ f1)) := by
        have hmul1 : (fSq u ⊠ algTanh p) ⊠ ((fSq p ⊞ f1) ⊘ (fSq u ⊠ (fSq p ⊟ f1))) = f1 := by
          unfold algTanh fDiv
          let x := fSq u ⊠ (fSq p ⊟ f1)
          let y := fSq p ⊞ f1
          have hxne : x ≠ f0 := Ne.symm (mul_pos hu2_pos hp2_sub_pos).2
          have hyne : y ≠ f0 := Ne.symm hp2_add_pos.2
          show (fSq u ⊠ ((fSq p ⊟ f1) ⊠ fInv y)) ⊠ (y ⊠ fInv x) = f1
          rw [← mul_assoc (fSq u), mul_assoc x (fInv y), ← mul_assoc (fInv y) y,
              inv_mul_cancel hyne, one_mul, mul_inv_cancel hxne]
        have h2 := congrArg (fMul (fInv (fSq u ⊠ algTanh p))) hmul1
        rw [← mul_assoc, inv_mul_cancel (Ne.symm hur_pos.2), one_mul, mul_one] at h2
        exact h2.symm
      -- Left side * D = (p^4+1)(u^4+1) - 2 p^2 (u^4-1)
      have hlhs : (dualCosh2 p ⊠ algCosh2 u ⊟ dualSinh2 p ⊠ algSinh2 u) ⊠ D =
          (fPow p 4 ⊞ f1) ⊠ (fPow u 4 ⊞ f1) ⊟ (f2 ⊠ fSq p) ⊠ (fPow u 4 ⊟ f1) := by
        rw [right_distrib_sub]
        have hclear : ∀ a b : F, ((a ⊘ (fPow p 4 ⊟ f1)) ⊠ (b ⊘ (f2 ⊠ fSq u))) ⊠ D = a ⊠ b := fun a b => by
          let d1 := fPow p 4 ⊟ f1
          let d2 := f2 ⊠ fSq u
          have hd1 : d1 ≠ f0 := Ne.symm hp4_sub_pos.2
          have hd2 : d2 ≠ f0 := Ne.symm (mul_pos zero_lt_two hu2_pos).2
          show ((a ⊘ d1) ⊠ (b ⊘ d2)) ⊠ (d1 ⊠ d2) = a ⊠ b
          calc ((a ⊘ d1) ⊠ (b ⊘ d2)) ⊠ (d1 ⊠ d2)
              = (a ⊘ d1) ⊠ ((b ⊘ d2) ⊠ (d1 ⊠ d2)) := mul_assoc _ _ _
            _ = (a ⊘ d1) ⊠ (d1 ⊠ ((b ⊘ d2) ⊠ d2)) := by
                rw [← mul_assoc (b ⊘ d2) d1 d2, mul_comm (b ⊘ d2) d1, mul_assoc d1 (b ⊘ d2) d2]
            _ = ((a ⊘ d1) ⊠ d1) ⊠ ((b ⊘ d2) ⊠ d2) := (mul_assoc _ _ _).symm
            _ = a ⊠ b := by rw [div_mul_cancel hd1, div_mul_cancel hd2]
        unfold dualCosh2 algCosh2 dualSinh2 algSinh2
        rw [hclear, hclear]
      -- Right side * D = u^4 (p^2-1)^2 + (p^2+1)^2
      have hrhs : ((fSq u ⊠ algTanh p ⊞ fInv (fSq u ⊠ algTanh p)) ⊘ f2) ⊠ D =
          fPow u 4 ⊠ fSq (fSq p ⊟ f1) ⊞ fSq (fSq p ⊞ f1) := by
        have hD2 : ((fSq u ⊠ algTanh p ⊞ fInv (fSq u ⊠ algTanh p)) ⊘ f2) ⊠ D =
            (fSq u ⊠ algTanh p ⊞ fInv (fSq u ⊠ algTanh p)) ⊠ ((fPow p 4 ⊟ f1) ⊠ fSq u) := by
          unfold D
          rw [mul_comm f2 (fSq u), ← mul_assoc (fPow p 4 ⊟ f1), mul_comm ((fPow p 4 ⊟ f1) ⊠ fSq u) f2,
              ← mul_assoc, div_mul_cancel two_ne_zero]
        rw [hD2, hinv_ur, right_distrib, alg_p4_sub_one p]
        congr 1
        · unfold algTanh
          have hne : fSq p ⊞ f1 ≠ f0 := Ne.symm hp2_add_pos.2
          let U := fSq u; let B := fSq p ⊟ f1; let A := fSq p ⊞ f1
          show (U ⊠ (B ⊘ A)) ⊠ ((B ⊠ A) ⊠ U) = fPow u 4 ⊠ fSq B
          rw [alg_p4_eq_sq_sq u]
          calc (U ⊠ (B ⊘ A)) ⊠ ((B ⊠ A) ⊠ U)
              = (U ⊠ (B ⊘ A)) ⊠ (U ⊠ (A ⊠ B)) := by rw [mul_comm (B ⊠ A) U, mul_comm B A]
            _ = U ⊠ ((B ⊘ A) ⊠ (U ⊠ (A ⊠ B))) := mul_assoc _ _ _
            _ = U ⊠ (U ⊠ ((B ⊘ A) ⊠ (A ⊠ B))) := by
                  rw [← mul_assoc (B ⊘ A) U (A ⊠ B), mul_comm (B ⊘ A) U, mul_assoc U (B ⊘ A) (A ⊠ B)]
            _ = (U ⊠ U) ⊠ (((B ⊘ A) ⊠ A) ⊠ B) := by rw [← mul_assoc U U, ← mul_assoc (B ⊘ A) A B]
            _ = fSq U ⊠ fSq B := by rw [div_mul_cancel hne]; rfl
        · have hne : fSq u ⊠ (fSq p ⊟ f1) ≠ f0 := Ne.symm (mul_pos hu2_pos hp2_sub_pos).2
          let U := fSq u; let B := fSq p ⊟ f1; let A := fSq p ⊞ f1
          show (A ⊘ (U ⊠ B)) ⊠ ((B ⊠ A) ⊠ U) = fSq A
          calc (A ⊘ (U ⊠ B)) ⊠ ((B ⊠ A) ⊠ U)
              = ((A ⊘ (U ⊠ B)) ⊠ (U ⊠ B)) ⊠ A := by
                rw [mul_comm B A, mul_assoc A B U, mul_comm B U, mul_comm A (U ⊠ B),
                    ← mul_assoc (A ⊘ (U ⊠ B))]
            _ = fSq A := by rw [div_mul_cancel hne]; rfl
      rw [hlhs, hrhs]
      -- Verify polynomial identity: (p^4+1)(u^4+1) - 2 p^2 (u^4-1) = u^4(p^2-1)^2 + (p^2+1)^2
      rw [alg_p4_eq_sq_sq p]
      let P := fSq p
      let U4 := fPow u 4
      rw [fSq_sub_one_sq P, fSq_add_one P]
      let S := fSq P ⊞ f1
      let T := f2 ⊠ P
      show S ⊠ (U4 ⊞ f1) ⊟ T ⊠ (U4 ⊟ f1) = U4 ⊠ (S ⊟ T) ⊞ (S ⊞ T)
      rw [left_distrib, mul_one, left_distrib_sub, mul_one, left_distrib_sub,
          mul_comm U4 S, mul_comm U4 T]
      show (S ⊠ U4 ⊞ S) ⊞ fNeg (T ⊠ U4 ⊞ fNeg T) = (S ⊠ U4 ⊞ fNeg (T ⊠ U4)) ⊞ (S ⊞ T)
      rw [neg_add, neg_neg, add_assoc (S ⊠ U4), ← add_assoc S (fNeg (T ⊠ U4)),
          add_comm S (fNeg (T ⊠ U4)), add_assoc (fNeg (T ⊠ U4)) S T,
          ← add_assoc (S ⊠ U4) (fNeg (T ⊠ U4)) (S ⊞ T)]
    have hfin := congrArg (fun x => x ⊘ D) hmul_eq
    rw [mul_div_cancel hden_ne, mul_div_cancel hden_ne] at hfin
    exact hfin
  refine ⟨heq, ?_⟩
  rw [heq]
  -- AM-GM: (x + 1/x) / 2 ≥ 1 since (x - 1)^2 ≥ 0
  let x := fSq u ⊠ algTanh p
  have hxpos : f0 <ᶠ x := hur_pos
  have hdiff : (x ⊞ fInv x) ⊘ f2 ⊟ f1 = fSq (x ⊟ f1) ⊘ (f2 ⊠ x) := by
    have h2x_ne : f2 ⊠ x ≠ f0 := Ne.symm (mul_pos zero_lt_two hxpos).2
    have hmul : ((x ⊞ fInv x) ⊘ f2 ⊟ f1) ⊠ (f2 ⊠ x) = fSq (x ⊟ f1) := by
      rw [right_distrib_sub, one_mul, ← mul_assoc, div_mul_cancel two_ne_zero,
          right_distrib, inv_mul_cancel (Ne.symm hxpos.2), fSq_sub_one_sq x]
      rfl
    rw [← hmul, mul_div_cancel h2x_ne]
  apply le_of_sub_nonneg
  rw [hdiff]
  exact div_nonneg (sq_nonneg _) (mul_pos zero_lt_two hxpos)

/-- Theorem (Strict Monotonicity of Onsager Dispersion in Momentum & Branch-Point Positivity):
    For all p > 1 (β > 0) and u > 1 (γ > 0):
    (1) sinh(2β*) sinh(2γ) > 0, so c(q) = cosh(2β*) cosh(2γ) - sinh(2β*) sinh(2γ) cos(q)
        is strictly decreasing in cos(q) (hence strictly increasing in q ∈ [0, π]).
    (2) The horizontal branch-point ratio cosh(κ_x) = coth(2β*) coth(2γ) > 1 strictly,
        explaining the exact exponential finite-extent convergence O(e^{-κ_x L}). -/
theorem onsager_dispersion_monotone_and_branch {p u c1 c2 : F}
    (hp : f1 <ᶠ p) (hu : f1 <ᶠ u) (hcos : c2 <ᶠ c1) :
    (dualCosh2 p ⊠ algCosh2 u ⊟ dualSinh2 p ⊠ algSinh2 u ⊠ c1 <ᶠ
     dualCosh2 p ⊠ algCosh2 u ⊟ dualSinh2 p ⊠ algSinh2 u ⊠ c2) ∧
    (f1 <ᶠ (dualCosh2 p ⊠ algCosh2 u) ⊘ (dualSinh2 p ⊠ algSinh2 u)) := by
  have hp_pos : f0 <ᶠ p := lt_trans zero_lt_one hp
  have hu_pos : f0 <ᶠ u := lt_trans zero_lt_one hu
  have hp2_gt1 : f1 <ᶠ fSq p := gt_one_sq hp
  have hu2_gt1 : f1 <ᶠ fSq u := gt_one_sq hu
  have hp4_sub_pos : f0 <ᶠ fPow p 4 ⊟ f1 := by
    rw [alg_p4_sub_one]
    exact mul_pos ⟨sub_nonneg_of_le hp2_gt1.1, fun h => hp2_gt1.2 (eq_of_sub_eq_zero h.symm).symm⟩
                  (add_pos (mul_pos hp_pos hp_pos) zero_lt_one)
  have hu4_sub_pos : f0 <ᶠ fPow u 4 ⊟ f1 := by
    rw [alg_p4_sub_one]
    exact mul_pos ⟨sub_nonneg_of_le hu2_gt1.1, fun h => hu2_gt1.2 (eq_of_sub_eq_zero h.symm).symm⟩
                  (add_pos (mul_pos hu_pos hu_pos) zero_lt_one)
  have hBpos : f0 <ᶠ dualSinh2 p ⊠ algSinh2 u :=
    mul_pos (div_pos (mul_pos zero_lt_two (mul_pos hp_pos hp_pos)) hp4_sub_pos)
            (div_pos hu4_sub_pos (mul_pos zero_lt_two (mul_pos hu_pos hu_pos)))
  -- Part 1: strict monotonicity
  refine And.intro ?_ ?_
  · have hdiff : (dualCosh2 p ⊠ algCosh2 u ⊟ dualSinh2 p ⊠ algSinh2 u ⊠ c2) ⊟
        (dualCosh2 p ⊠ algCosh2 u ⊟ dualSinh2 p ⊠ algSinh2 u ⊠ c1) =
        (dualSinh2 p ⊠ algSinh2 u) ⊠ (c1 ⊟ c2) := by
      let A := dualCosh2 p ⊠ algCosh2 u
      let B := dualSinh2 p ⊠ algSinh2 u
      show (A ⊞ fNeg (B ⊠ c2)) ⊞ fNeg (A ⊞ fNeg (B ⊠ c1)) = B ⊠ (c1 ⊟ c2)
      rw [neg_add, neg_neg, add_assoc A, ← add_assoc (fNeg (B ⊠ c2)) (fNeg A),
          add_comm (fNeg (B ⊠ c2)) (fNeg A), add_assoc (fNeg A) (fNeg (B ⊠ c2)),
          ← add_assoc A (fNeg A), add_right_neg, zero_add,
          add_comm (fNeg (B ⊠ c2)) (B ⊠ c1)]
      exact (left_distrib_sub B c1 c2).symm
    have hpos : f0 <ᶠ (dualSinh2 p ⊠ algSinh2 u) ⊠ (c1 ⊟ c2) :=
      mul_pos hBpos ⟨sub_nonneg_of_le hcos.1, fun h => hcos.2 (eq_of_sub_eq_zero h.symm).symm⟩
    rw [← hdiff] at hpos
    refine ⟨le_of_sub_nonneg hpos.1, fun heq => ?_⟩
    rw [heq, sub_self] at hpos; exact hpos.2 rfl
  · -- Part 2: A / B > 1 since A - B ≥ 1 > 0
    have hA_gt_B : dualSinh2 p ⊠ algSinh2 u <ᶠ dualCosh2 p ⊠ algCosh2 u := by
      have hge1 := (onsager_zero_mode_cosh hp hu_pos).2
      have hpos : f0 <ᶠ dualCosh2 p ⊠ algCosh2 u ⊟ dualSinh2 p ⊠ algSinh2 u :=
        lt_of_lt_of_le zero_lt_one hge1
      refine ⟨le_of_sub_nonneg hpos.1, fun heq => ?_⟩
      rw [heq, sub_self] at hpos; exact hpos.2 rfl
    have hle : f1 ≤ᶠ (dualCosh2 p ⊠ algCosh2 u) ⊘ (dualSinh2 p ⊠ algSinh2 u) :=
      (le_div_iff hBpos).mpr (by rw [one_mul]; exact hA_gt_B.1)
    refine ⟨hle, fun heq => hA_gt_B.2 ?_⟩
    have h2 := congrArg (fun x => x ⊠ (dualSinh2 p ⊠ algSinh2 u)) heq
    rw [one_mul, div_mul_cancel (Ne.symm hBpos.2)] at h2
    exact h2

end PerturbationAndOnsager

end RateWithoutExtent
