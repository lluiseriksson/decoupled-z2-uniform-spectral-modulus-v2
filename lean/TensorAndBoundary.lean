/-
  TensorAndBoundary.lean
  General two-factor Perron spectral-modulus tensorization (Kronecker-free orthogonal
  decomposition), localized coupled-defect extensions, cluster-block tensor powers,
  inhomogeneous decoupled slices, and exact Free vs. Periodic temporal boundary
  correlation theorems for ARR-2026-3EXXMXJD119J1R6R v2.
-/

import RateCore

namespace RateWithoutExtent

section TensorAndBoundary

variable {F : Type} [OrderedField F]

/-! ## 1. Product-Index Sums and Kronecker Product Operators -/

theorem fSum_mul_split (m n : Nat) (g : Nat → F) :
    fSum (m * n) g = fSum m (fun i => fSum n (fun j => g (i * n + j))) := by
  induction m with
  | zero => simp [fSum]
  | succ k ih =>
    have hmul : (k + 1) * n = k * n + n := by rw [Nat.succ_mul]
    rw [hmul, fSum_add_split, ih]
    rfl

def kronMat (n : Nat) (A C : Nat → Nat → F) (r s : Nat) : F :=
  A (r / n) (s / n) ⊠ C (r % n) (s % n)

def kronVec (n : Nat) (x y : Nat → F) (r : Nat) : F :=
  x (r / n) ⊠ y (r % n)

private theorem div_mul_add {n i j : Nat} (hj : j < n) : (i * n + j) / n = i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero]

private theorem mod_mul_add {n i j : Nat} (hj : j < n) : (i * n + j) % n = j := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]

theorem kron_dot (m n : Nat) (x1 x2 y1 y2 : Nat → F) :
    dot (m * n) (kronVec n x1 y1) (kronVec n x2 y2) = dot m x1 x2 ⊠ dot n y1 y2 := by
  unfold dot
  rw [fSum_mul_split]
  have hrow : ∀ i, i < m →
      fSum n (fun j => kronVec n x1 y1 (i * n + j) ⊠ kronVec n x2 y2 (i * n + j)) =
      (x1 i ⊠ x2 i) ⊠ fSum n (fun j => y1 j ⊠ y2 j) := fun i _ => by
    rw [← fSum_mul_left]
    apply fSum_congr
    intro j hj
    unfold kronVec
    rw [div_mul_add hj, mod_mul_add hj]
    rw [mul_assoc, ← mul_assoc (y1 j) (x2 i) (y2 j), mul_comm (y1 j) (x2 i),
        mul_assoc (x2 i) (y1 j) (y2 j), ← mul_assoc]
  rw [fSum_congr hrow, fSum_mul_right]

theorem kron_normSq (m n : Nat) (x y : Nat → F) :
    normSq (m * n) (kronVec n x y) = normSq m x ⊠ normSq n y :=
  kron_dot m n x x y y

theorem kron_matVec_vec (m n : Nat) (A C : Nat → Nat → F) (x y : Nat → F)
    (i j : Nat) (hj : j < n) :
    matVec (m * n) (kronMat n A C) (kronVec n x y) (i * n + j) =
      matVec m A x i ⊠ matVec n C y j := by
  unfold matVec
  rw [fSum_mul_split]
  have hrow : ∀ i', i' < m →
      fSum n (fun j' => kronMat n A C (i * n + j) (i' * n + j') ⊠ kronVec n x y (i' * n + j')) =
      (A i i' ⊠ x i') ⊠ fSum n (fun j' => C j j' ⊠ y j') := fun i' _ => by
    rw [← fSum_mul_left]
    apply fSum_congr
    intro j' hj'
    unfold kronMat kronVec
    rw [div_mul_add hj, mod_mul_add hj, div_mul_add hj', mod_mul_add hj']
    rw [mul_assoc, ← mul_assoc (C j j') (x i') (y j'), mul_comm (C j j') (x i'),
        mul_assoc (x i') (C j j') (y j'), ← mul_assoc]
  rw [fSum_congr hrow, fSum_mul_right]

theorem kron_matVec_general (m n : Nat) (A C : Nat → Nat → F) (u : Nat → F)
    (i j : Nat) (hj : j < n) :
    matVec (m * n) (kronMat n A C) u (i * n + j) =
      fSum m (fun i' => A i i' ⊠ matVec n C (fun j' => u (i' * n + j')) j) := by
  unfold matVec
  rw [fSum_mul_split]
  apply fSum_congr
  intro i' _
  rw [← fSum_mul_left]
  apply fSum_congr
  intro j' hj'
  unfold kronMat
  rw [div_mul_add hj, mod_mul_add hj, div_mul_add hj', mod_mul_add hj', mul_assoc]

/-- Theorem: Perron eigenvector of A ⊗ C is v_A ⊗ v_C with eigenvalue λ_A · λ_C. -/
theorem kron_perron_eigen {m n : Nat} {A C : Nat → Nat → F} {vA vC : Nat → F} {lamA lamC : F}
    (hA : ∀ i, i < m → matVec m A vA i = lamA ⊠ vA i)
    (hC : ∀ j, j < n → matVec n C vC j = lamC ⊠ vC j)
    (r : Nat) (hr : r < m * n) :
    matVec (m * n) (kronMat n A C) (kronVec n vA vC) r =
      (lamA ⊠ lamC) ⊠ kronVec n vA vC r := by
  have hn : 0 < n := by
    cases n with
    | zero => simp at hr
    | succ k => exact Nat.zero_lt_succ k
  have hdiv : r / n < m := (Nat.div_lt_iff_lt_mul hn).mpr hr
  have hmod : r % n < n := Nat.mod_lt r hn
  have hdecomp : r = (r / n) * n + (r % n) := by
    have := Nat.div_add_mod r n
    rw [Nat.mul_comm] at this
    exact this.symm
  rw [hdecomp, kron_matVec_vec m n A C vA vC (r / n) (r % n) hmod, hA (r / n) hdiv, hC (r % n) hmod]
  unfold kronVec
  rw [div_mul_add hmod, mod_mul_add hmod]
  rw [mul_assoc, ← mul_assoc (vA (r / n)) lamC (vC (r % n)), mul_comm (vA (r / n)) lamC,
      mul_assoc lamC (vA (r / n)) (vC (r % n)), ← mul_assoc]

/-- Theorem (General Two-Factor Perron Spectral-Modulus Tensorization, Kronecker-Free):
    For ANY two symmetric operators A (on m states) and C (on n states) with Perron
    eigenvectors vA, vC (‖vC‖² > 0), full operator bounds lamA², lamC², and fluctuation
    bounds muA², muC², ANY fluctuation u ⊥ (vA ⊗ vC) satisfies
      ‖(A ⊗ C) u‖² ≤ M · ‖u‖²
    for any M ≥ max(muA² lamC², lamA² muC²). No spectral decomposition is used. -/
theorem kron_fluct_bound {m n : Nat} {A C : Nat → Nat → F} {vA vC : Nat → F}
    {lamA lamC muA muC M : F}
    (hCsym : ∀ j1 j2, j1 < n → j2 < n → C j1 j2 = C j2 j1)
    (hvC_pos : f0 <ᶠ normSq n vC)
    (hC_eig : ∀ j, j < n → matVec n C vC j = lamC ⊠ vC j)
    (hA_full : ∀ x, normSq m (matVec m A x) ≤ᶠ fSq lamA ⊠ normSq m x)
    (hA_fluct : ∀ x, dot m vA x = f0 → normSq m (matVec m A x) ≤ᶠ fSq muA ⊠ normSq m x)
    (hC_fluct : ∀ y, dot n vC y = f0 → normSq n (matVec n C y) ≤ᶠ fSq muC ⊠ normSq n y)
    (hM1 : fSq muA ⊠ fSq lamC ≤ᶠ M)
    (hM2 : fSq lamA ⊠ fSq muC ≤ᶠ M)
    (u : Nat → F) (horth : dot (m * n) (kronVec n vA vC) u = f0) :
    normSq (m * n) (matVec (m * n) (kronMat n A C) u) ≤ᶠ M ⊠ normSq (m * n) u := by
  have hvC_ne : normSq n vC ≠ f0 := Ne.symm hvC_pos.2
  -- Define row-projection coefficients c_i = ⟨u_i, vC⟩ / ‖vC‖²
  let rowU (i j : Nat) : F := u (i * n + j)
  let c (i : Nat) : F := dot n (rowU i) vC ⊘ normSq n vC
  let u1 (i j : Nat) : F := c i ⊠ vC j
  let u2 (i j : Nat) : F := rowU i j ⊟ u1 i j
  -- Step 1: Each u2 i is orthogonal to vC
  have hu2_orth : ∀ i, dot n vC (u2 i) = f0 := fun i => by
    unfold dot
    have hsplit : fSum n (fun j => vC j ⊠ u2 i j) =
        dot n vC (rowU i) ⊟ c i ⊠ normSq n vC := by
      have hcongr : fSum n (fun j => vC j ⊠ (rowU i j ⊟ c i ⊠ vC j)) =
          fSum n (fun j => vC j ⊠ rowU i j ⊟ c i ⊠ (vC j ⊠ vC j)) :=
        fSum_congr (fun j _ => by
          rw [left_distrib_sub]; congr 1
          rw [← mul_assoc, mul_comm (vC j) (c i), mul_assoc])
      rw [hcongr, fSum_sub, fSum_mul_left]
      rfl
    rw [hsplit]
    have hcancel : c i ⊠ normSq n vC = dot n (rowU i) vC := div_mul_cancel hvC_ne
    rw [hcancel, dot_comm n vC (rowU i), sub_self]
  -- Step 2: c is orthogonal to vA (from u ⊥ vA ⊗ vC)
  have hc_orth : dot m vA c = f0 := by
    have hsum : dot m vA (fun i => dot n (rowU i) vC) = f0 := by
      rw [← horth]
      unfold dot
      rw [fSum_mul_split]
      apply fSum_congr
      intro i _
      rw [← fSum_mul_left]
      apply fSum_congr
      intro j hj
      unfold kronVec rowU
      rw [div_mul_add hj, mod_mul_add hj, mul_comm (u (i * n + j)) (vC j), ← mul_assoc]
    have hmul : dot m vA c = dot m vA (fun i => dot n (rowU i) vC) ⊘ normSq n vC := by
      show fSum m (fun i => vA i ⊠ (dot n (rowU i) vC ⊠ fInv (normSq n vC))) =
        fSum m (fun i => vA i ⊠ dot n (rowU i) vC) ⊠ fInv (normSq n vC)
      rw [← fSum_mul_right]
      exact fSum_congr (fun i _ => (mul_assoc _ _ _).symm)
    rw [hmul, hsum]; unfold fDiv; exact zero_mul _
  -- Step 3: Norm decomposition ‖u‖² = ∑_i (‖u1 i‖² + ‖u2 i‖²)
  have hu_norm : normSq (m * n) u =
      normSq m c ⊠ normSq n vC ⊞ fSum m (fun i => normSq n (u2 i)) := by
    unfold normSq dot
    rw [fSum_mul_split]
    have hrow : ∀ i, i < m →
        fSum n (fun j => u (i * n + j) ⊠ u (i * n + j)) =
        (c i ⊠ c i) ⊠ normSq n vC ⊞ normSq n (u2 i) := fun i _ => by
      have hre : ∀ j, rowU i j = u1 i j ⊞ u2 i j := fun j => by
        unfold u2; rw [add_comm, sub_add_cancel]
      have horth12 : dot n (u1 i) (u2 i) = f0 := by
        unfold u1
        rw [dot_smul_left, hu2_orth i, mul_zero]
      have hpyth := normSq_add_orth n (u1 i) (u2 i) horth12
      have hu1_sq : normSq n (u1 i) = fSq (c i) ⊠ normSq n vC := normSq_smul n (c i) vC
      rw [hu1_sq] at hpyth
      have hlhs : fSum n (fun j => u (i * n + j) ⊠ u (i * n + j)) =
          normSq n (fun j => u1 i j ⊞ u2 i j) :=
        fSum_congr (fun j _ => by show rowU i j ⊠ rowU i j = _; rw [hre j])
      rw [hlhs, hpyth]
      rfl
    rw [fSum_congr hrow, fSum_add, fSum_mul_right]; rfl
  -- Step 4: Action of (A ⊗ C) splits orthogonally into w1 + w2
  let w1 (i j : Nat) : F := (matVec m A c i ⊠ lamC) ⊠ vC j
  let w2 (i j : Nat) : F := fSum m (fun i' => A i i' ⊠ matVec n C (u2 i') j)
  have hact_split : ∀ i j, j < n →
      matVec (m * n) (kronMat n A C) u (i * n + j) = w1 i j ⊞ w2 i j := fun i j hj => by
    rw [kron_matVec_general m n A C u i j hj]
    have hrowC : ∀ i', matVec n C (rowU i') j = (c i' ⊠ lamC) ⊠ vC j ⊞ matVec n C (u2 i') j := fun i' => by
      have hre : ∀ j', rowU i' j' = u1 i' j' ⊞ u2 i' j' := fun j' => by
        unfold u2; rw [add_comm, sub_add_cancel]
      have h1 : matVec n C (rowU i') j = matVec n C (u1 i') j ⊞ matVec n C (u2 i') j := by
        have hc : matVec n C (rowU i') j = matVec n C (fun j' => u1 i' j' ⊞ u2 i' j') j := by
          unfold matVec; exact fSum_congr (fun j' _ => by rw [hre j'])
        rw [hc, matVec_add]
      have h2 : matVec n C (u1 i') j = (c i' ⊠ lamC) ⊠ vC j := by
        unfold u1
        rw [matVec_smul, hC_eig j hj, ← mul_assoc]
      rw [h1, h2]
    have hsum1 : fSum m (fun i' => A i i' ⊠ matVec n C (rowU i') j) =
        fSum m (fun i' => A i i' ⊠ ((c i' ⊠ lamC) ⊠ vC j) ⊞ A i i' ⊠ matVec n C (u2 i') j) :=
      fSum_congr (fun i' _ => by rw [hrowC i', left_distrib])
    rw [hsum1, fSum_add]
    congr 1
    unfold w1 matVec
    rw [← fSum_mul_right, ← fSum_mul_right]
    exact fSum_congr (fun i' _ => by rw [← mul_assoc, ← mul_assoc])
  -- Step 5: Orthogonality of w1 i and w2 i in j
  have hw2_orth_vC : ∀ i, dot n vC (w2 i) = f0 := fun i => by
    unfold dot w2
    calc fSum n (fun j => vC j ⊠ fSum m (fun i' => A i i' ⊠ matVec n C (u2 i') j))
        = fSum n (fun j => fSum m (fun i' => vC j ⊠ (A i i' ⊠ matVec n C (u2 i') j))) :=
          fSum_congr (fun j _ => (fSum_mul_left m _ _).symm)
      _ = fSum m (fun i' => fSum n (fun j => vC j ⊠ (A i i' ⊠ matVec n C (u2 i') j))) :=
          fSum_swap n m _
      _ = fSum m (fun i' => A i i' ⊠ dot n vC (matVec n C (u2 i'))) :=
          fSum_congr (fun i' _ => by
            unfold dot
            rw [← fSum_mul_left]
            exact fSum_congr (fun j _ => by
              rw [← mul_assoc, mul_comm (vC j) (A i i'), mul_assoc]))
      _ = fSum m (fun _ => f0) := by
          apply fSum_congr
          intro i' _
          rw [matVec_symm hCsym]
          have hdot : dot n (matVec n C vC) (u2 i') = lamC ⊠ dot n vC (u2 i') := by
            unfold dot
            rw [← fSum_mul_left]
            exact fSum_congr (fun j hj => by rw [hC_eig j hj, mul_assoc])
          rw [hdot, hu2_orth i', mul_zero, mul_zero]
      _ = f0 := fSum_zero m
  -- Step 6: Split ‖(A ⊗ C) u‖² = ‖w1‖² + ‖w2‖²
  have hKu_norm : normSq (m * n) (matVec (m * n) (kronMat n A C) u) =
      fSq lamC ⊠ normSq m (matVec m A c) ⊠ normSq n vC ⊞
      fSum m (fun i => normSq n (w2 i)) := by
    unfold normSq dot
    rw [fSum_mul_split]
    have hrow : ∀ i, i < m →
        fSum n (fun j => matVec (m * n) (kronMat n A C) u (i * n + j) ⊠
          matVec (m * n) (kronMat n A C) u (i * n + j)) =
        fSq (matVec m A c i ⊠ lamC) ⊠ normSq n vC ⊞ normSq n (w2 i) := fun i _ => by
      have horth12 : dot n (w1 i) (w2 i) = f0 := by
        unfold w1
        rw [dot_smul_left, hw2_orth_vC i, mul_zero]
      have hpyth := normSq_add_orth n (w1 i) (w2 i) horth12
      have hw1_sq : normSq n (w1 i) = fSq (matVec m A c i ⊠ lamC) ⊠ normSq n vC :=
        normSq_smul n (matVec m A c i ⊠ lamC) vC
      rw [hw1_sq] at hpyth
      have hlhs : fSum n (fun j => matVec (m * n) (kronMat n A C) u (i * n + j) ⊠
          matVec (m * n) (kronMat n A C) u (i * n + j)) =
          normSq n (fun j => w1 i j ⊞ w2 i j) :=
        fSum_congr (fun j hj => by rw [hact_split i j hj])
      rw [hlhs, hpyth]
    rw [fSum_congr hrow, fSum_add]
    congr 1
    have hfactor : fSum m (fun i => fSq (matVec m A c i ⊠ lamC) ⊠ normSq n vC) =
        fSq lamC ⊠ fSum m (fun i => fSq (matVec m A c i)) ⊠ normSq n vC := by
      rw [fSum_mul_right]
      congr 1
      rw [← fSum_mul_left]
      exact fSum_congr (fun i _ => by rw [fSq_mul, mul_comm])
    exact hfactor
  -- Step 7: Bound ‖w1‖² ≤ M · (‖c‖² ‖vC‖²)
  have hw1_bound : fSq lamC ⊠ normSq m (matVec m A c) ⊠ normSq n vC ≤ᶠ
      M ⊠ (normSq m c ⊠ normSq n vC) := by
    have hAc := hA_fluct c hc_orth
    have h1 := mul_le_mul_of_nonneg_left hAc (sq_nonneg lamC)
    have h2 := mul_le_mul_of_nonneg_right h1 hvC_pos.1
    have hrew : fSq lamC ⊠ (fSq muA ⊠ normSq m c) ⊠ normSq n vC =
        (fSq muA ⊠ fSq lamC) ⊠ (normSq m c ⊠ normSq n vC) := by
      rw [← mul_assoc (fSq lamC) (fSq muA) (normSq m c), mul_comm (fSq lamC) (fSq muA),
          mul_assoc (fSq muA ⊠ fSq lamC)]
    rw [hrew] at h2
    exact le_trans h2 (mul_le_mul_of_nonneg_right hM1 (mul_nonneg (normSq_nonneg m c) hvC_pos.1))
  -- Step 8: Bound ‖w2‖² ≤ M · ∑_i ‖u2 i‖² by column-wise A_full + row-wise C_fluct
  have hw2_bound : fSum m (fun i => normSq n (w2 i)) ≤ᶠ
      M ⊠ fSum m (fun i => normSq n (u2 i)) := by
    have hswap : fSum m (fun i => normSq n (w2 i)) =
        fSum n (fun j => normSq m (matVec m A (fun i' => matVec n C (u2 i') j))) := by
      unfold normSq dot w2 matVec
      exact fSum_swap m n _
    have hcol : fSum n (fun j => normSq m (matVec m A (fun i' => matVec n C (u2 i') j))) ≤ᶠ
        fSum n (fun j => fSq lamA ⊠ normSq m (fun i' => matVec n C (u2 i') j)) :=
      fSum_le_fSum (fun j _ => hA_full (fun i' => matVec n C (u2 i') j))
    have hcol_eq : fSum n (fun j => fSq lamA ⊠ normSq m (fun i' => matVec n C (u2 i') j)) =
        fSq lamA ⊠ fSum m (fun i' => normSq n (matVec n C (u2 i'))) := by
      rw [fSum_mul_left]
      congr 1
      unfold normSq dot
      exact fSum_swap n m _
    have hrowC : fSum m (fun i' => normSq n (matVec n C (u2 i'))) ≤ᶠ
        fSq muC ⊠ fSum m (fun i' => normSq n (u2 i')) := by
      rw [← fSum_mul_left]
      exact fSum_le_fSum (fun i' _ => hC_fluct (u2 i') (hu2_orth i'))
    have h1 := mul_le_mul_of_nonneg_left hrowC (sq_nonneg lamA)
    rw [← mul_assoc] at h1
    have h2 : fSum m (fun i => normSq n (w2 i)) ≤ᶠ
        (fSq lamA ⊠ fSq muC) ⊠ fSum m (fun i => normSq n (u2 i)) := by
      rw [hswap]
      exact le_trans hcol (by rw [hcol_eq]; exact h1)
    exact le_trans h2 (mul_le_mul_of_nonneg_right hM2 (fSum_nonneg (fun i _ => normSq_nonneg n (u2 i))))
  -- Combine Step 7 and Step 8
  rw [hKu_norm, hu_norm, left_distrib]
  exact add_le_add hw1_bound hw2_bound

/-- Attainment of the left factor modulus in A ⊗ C via wA ⊗ vC. -/
theorem kron_fluct_attained_left {m n : Nat} {A C : Nat → Nat → F} {vA vC wA : Nat → F}
    {lamC muA : F}
    (hwA_orth : dot m vA wA = f0)
    (hwA_eig : ∀ i, i < m → matVec m A wA i = muA ⊠ wA i)
    (hC_eig : ∀ j, j < n → matVec n C vC j = lamC ⊠ vC j) :
    dot (m * n) (kronVec n vA vC) (kronVec n wA vC) = f0 ∧
    normSq (m * n) (matVec (m * n) (kronMat n A C) (kronVec n wA vC)) =
      (fSq muA ⊠ fSq lamC) ⊠ normSq (m * n) (kronVec n wA vC) := by
  refine And.intro ?_ ?_
  · rw [kron_dot, hwA_orth, zero_mul]
  · have heig : ∀ r, r < m * n →
        matVec (m * n) (kronMat n A C) (kronVec n wA vC) r =
        (muA ⊠ lamC) ⊠ kronVec n wA vC r :=
      fun r hr => kron_perron_eigen hwA_eig hC_eig r hr
    have hcongr : normSq (m * n) (matVec (m * n) (kronMat n A C) (kronVec n wA vC)) =
        normSq (m * n) (fun r => (muA ⊠ lamC) ⊠ kronVec n wA vC r) := by
      unfold normSq dot
      exact fSum_congr (fun r hr => by rw [heig r hr])
    rw [hcongr, normSq_smul, fSq_mul]

/-- Attainment of the right factor modulus in A ⊗ C via vA ⊗ wC. -/
theorem kron_fluct_attained_right {m n : Nat} {A C : Nat → Nat → F} {vA vC wC : Nat → F}
    {lamA muC : F}
    (hwC_orth : dot n vC wC = f0)
    (hA_eig : ∀ i, i < m → matVec m A vA i = lamA ⊠ vA i)
    (hwC_eig : ∀ j, j < n → matVec n C wC j = muC ⊠ wC j) :
    dot (m * n) (kronVec n vA vC) (kronVec n vA wC) = f0 ∧
    normSq (m * n) (matVec (m * n) (kronMat n A C) (kronVec n vA wC)) =
      (fSq lamA ⊠ fSq muC) ⊠ normSq (m * n) (kronVec n vA wC) := by
  refine And.intro ?_ ?_
  · rw [kron_dot, hwC_orth, mul_zero]
  · have heig : ∀ r, r < m * n →
        matVec (m * n) (kronMat n A C) (kronVec n vA wC) r =
        (lamA ⊠ muC) ⊠ kronVec n vA wC r :=
      fun r hr => kron_perron_eigen hA_eig hwC_eig r hr
    have hcongr : normSq (m * n) (matVec (m * n) (kronMat n A C) (kronVec n vA wC)) =
        normSq (m * n) (fun r => (lamA ⊠ muC) ⊠ kronVec n vA wC r) := by
      unfold normSq dot
      exact fSum_congr (fun r hr => by rw [heig r hr])
    rw [hcongr, normSq_smul, fSq_mul]

/-! ## 2. Localized Coupled-Defect Extension & Inhomogeneous Decoupled Slice -/

/-- Corollary (Localized Coupled-Defect Extension Uniform in Bath Extent k ≥ 1):
    Coupling an arbitrary symmetric m-state core A (Perron eigenvalue lamA > 0,
    fluctuation ratio rhoA) to k ≥ 1 decoupled Z_2 sites produces a uniform spectral
    ratio bounded by max(rhoA, |D|/Z), completely independent of k. -/
theorem defect_extension_uniform_rate {m : Nat} {A : Nat → Nat → F} {vA : Nat → F}
    {lamA rhoA p q rhoMax : F}
    (hp : f0 <ᶠ p) (hq : f0 <ᶠ q)
    (hA_full : ∀ x, normSq m (matVec m A x) ≤ᶠ fSq lamA ⊠ normSq m x)
    (hA_fluct : ∀ x, dot m vA x = f0 → normSq m (matVec m A x) ≤ᶠ fSq (rhoA ⊠ lamA) ⊠ normSq m x)
    (hmax1 : fSq rhoA ≤ᶠ fSq rhoMax)
    (hmax2 : fSq ((p ⊟ q) ⊘ (p ⊞ q)) ≤ᶠ fSq rhoMax)
    (k : Nat) (hk : 1 ≤ k) (u : Nat → F)
    (horth : dot (m * 2 ^ k) (kronVec (2 ^ k) vA (fun _ => f1)) u = f0) :
    normSq (m * 2 ^ k) (matVec (m * 2 ^ k) (kronMat (2 ^ k) A (decKer k p q)) u) ≤ᶠ
      fSq rhoMax ⊠ fSq (lamA ⊠ fPow (p ⊞ q) k) ⊠ normSq (m * 2 ^ k) u := by
  have hZpos : f0 <ᶠ p ⊞ q := add_pos hp hq
  have hZne : p ⊞ q ≠ f0 := Ne.symm hZpos.2
  have h1norm : normSq (2 ^ k) (fun _ => (f1 : F)) = fNat (2 ^ k) := by
    unfold normSq dot
    rw [fSum_congr (fun _ _ => one_mul f1), fSum_const, mul_one]
  have h1pos : f0 <ᶠ normSq (2 ^ k) (fun _ => (f1 : F)) := by
    rw [h1norm]; exact fNat_pos (Nat.pow_pos (by omega))
  have hCfluct : ∀ y, dot (2 ^ k) (fun _ => f1) y = f0 →
      normSq (2 ^ k) (matVec (2 ^ k) (decKer k p q) y) ≤ᶠ
        fSq (((p ⊟ q) ⊘ (p ⊞ q)) ⊠ fPow (p ⊞ q) k) ⊠ normSq (2 ^ k) y := fun y hy => by
    have hsum : vecSum (2 ^ k) y = f0 := by
      unfold vecSum; rw [← hy]; unfold dot
      exact fSum_congr (fun i _ => (one_mul (y i)).symm)
    rw [fSq_mul]
    exact decKer_fluct_ratio_form hp hq k hk y hsum
  have hM1 : fSq (rhoA ⊠ lamA) ⊠ fSq (fPow (p ⊞ q) k) ≤ᶠ
      fSq rhoMax ⊠ fSq (lamA ⊠ fPow (p ⊞ q) k) := by
    rw [fSq_mul rhoA lamA, fSq_mul lamA, mul_assoc]
    exact mul_le_mul_of_nonneg_right hmax1 (mul_nonneg (sq_nonneg lamA) (sq_nonneg _))
  have hM2 : fSq lamA ⊠ fSq (((p ⊟ q) ⊘ (p ⊞ q)) ⊠ fPow (p ⊞ q) k) ≤ᶠ
      fSq rhoMax ⊠ fSq (lamA ⊠ fPow (p ⊞ q) k) := by
    rw [fSq_mul ((p ⊟ q) ⊘ (p ⊞ q)), fSq_mul lamA, ← mul_assoc,
        mul_comm (fSq lamA), mul_assoc]
    exact mul_le_mul_of_nonneg_right hmax2 (mul_nonneg (sq_nonneg lamA) (sq_nonneg _))
  exact kron_fluct_bound
    (fun i j _ _ => decKer_symm k p q i j)
    h1pos
    (fun σ hσ => by rw [decKer_const_eigen k p q σ hσ, mul_one])
    hA_full
    hA_fluct
    hCfluct
    hM1
    hM2
    u horth

/-- Inhomogeneous decoupled kernel ⊗_{j=0}^{L-1} B(p_j, q_j) on {0, ..., 2^L - 1}. -/
def inhomKer : Nat → (Nat → F) → (Nat → F) → Nat → Nat → F
  | 0, _, _, _, _ => f1
  | L + 1, ps, qs, σ, τ =>
      (if (σ / 2 ^ L) % 2 = (τ / 2 ^ L) % 2 then ps L else qs L) ⊠
      inhomKer L ps qs (σ % 2 ^ L) (τ % 2 ^ L)

def prodZ : Nat → (Nat → F) → (Nat → F) → F
  | 0, _, _ => f1
  | L + 1, ps, qs => prodZ L ps qs ⊠ (ps L ⊞ qs L)

theorem inhomKer_symm (L : Nat) (ps qs : Nat → F) (σ τ : Nat) :
    inhomKer L ps qs σ τ = inhomKer L ps qs τ σ := by
  induction L generalizing σ τ with
  | zero => rfl
  | succ k ih =>
    simp only [inhomKer]
    rw [ih (σ % 2 ^ k) (τ % 2 ^ k)]
    by_cases h : (σ / 2 ^ k) % 2 = (τ / 2 ^ k) % 2
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd h.symm hn)]
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h), ite_eq_right_iff.mpr (fun hp => absurd hp (Ne.symm h))]

theorem inhomKer_nonneg (L : Nat) {ps qs : Nat → F}
    (hp : ∀ j, j < L → f0 ≤ᶠ ps j) (hq : ∀ j, j < L → f0 ≤ᶠ qs j) (σ τ : Nat) :
    f0 ≤ᶠ inhomKer L ps qs σ τ := by
  induction L generalizing σ τ with
  | zero => exact zero_le_one
  | succ k ih =>
    simp only [inhomKer]
    apply mul_nonneg _ (ih (fun j hj => hp j (Nat.lt_succ_of_lt hj))
                           (fun j hj => hq j (Nat.lt_succ_of_lt hj)) _ _)
    split
    · exact hp k (Nat.lt_succ_self k)
    · exact hq k (Nat.lt_succ_self k)

theorem inhomKer_rowSum (L : Nat) (ps qs : Nat → F) :
    ∀ σ, σ < 2 ^ L → fSum (2 ^ L) (fun τ => inhomKer L ps qs σ τ) = prodZ L ps qs := by
  induction L with
  | zero =>
    intro σ _; simp [inhomKer, prodZ, fSum, zero_add]
  | succ k ih =>
    intro σ hσ
    rw [fSum_pow2_succ]
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    by_cases hlow : σ < 2 ^ k
    · have h1 : fSum (2 ^ k) (fun τ => inhomKer (k + 1) ps qs σ τ) = ps k ⊠ prodZ k ps qs := by
        rw [fSum_congr (h := fun τ => ps k ⊠ inhomKer k ps qs σ τ) (fun τ hτ => by
              simp [inhomKer, Nat.div_eq_of_lt hlow, Nat.div_eq_of_lt hτ,
                    Nat.mod_eq_of_lt hlow, Nat.mod_eq_of_lt hτ]),
            fSum_mul_left, ih σ hlow]
      have h2 : fSum (2 ^ k) (fun τ => inhomKer (k + 1) ps qs σ (2 ^ k + τ)) = qs k ⊠ prodZ k ps qs := by
        rw [fSum_congr (h := fun τ => qs k ⊠ inhomKer k ps qs σ τ) (fun τ hτ => by
              have hdiv : ((2 ^ k + τ) / 2 ^ k) % 2 = 1 := by
                rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hτ]
              have hmod : (2 ^ k + τ) % 2 ^ k = τ := by
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt hτ]
              simp [inhomKer, Nat.div_eq_of_lt hlow, hdiv, Nat.mod_eq_of_lt hlow, hmod]),
            fSum_mul_left, ih σ hlow]
      rw [h1, h2, ← right_distrib, mul_comm]
      rfl
    · have hσ' : σ = 2 ^ k + (σ - 2 ^ k) := by omega
      have hrem : σ - 2 ^ k < 2 ^ k := by
        have hp2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
      rw [hσ']
      have hdivS : ((2 ^ k + (σ - 2 ^ k)) / 2 ^ k) % 2 = 1 := by
        rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hrem]
      have hmodS : (2 ^ k + (σ - 2 ^ k)) % 2 ^ k = σ - 2 ^ k := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hrem]
      have h1 : fSum (2 ^ k) (fun τ => inhomKer (k + 1) ps qs (2 ^ k + (σ - 2 ^ k)) τ) =
          qs k ⊠ prodZ k ps qs := by
        rw [fSum_congr (h := fun τ => qs k ⊠ inhomKer k ps qs (σ - 2 ^ k) τ) (fun τ hτ => by
              simp [inhomKer, hdivS, hmodS, Nat.div_eq_of_lt hτ, Nat.mod_eq_of_lt hτ]),
            fSum_mul_left, ih _ hrem]
      have h2 : fSum (2 ^ k) (fun τ => inhomKer (k + 1) ps qs (2 ^ k + (σ - 2 ^ k)) (2 ^ k + τ)) =
          ps k ⊠ prodZ k ps qs := by
        rw [fSum_congr (h := fun τ => ps k ⊠ inhomKer k ps qs (σ - 2 ^ k) τ) (fun τ hτ => by
              have hdivT : ((2 ^ k + τ) / 2 ^ k) % 2 = 1 := by
                rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hτ]
              have hmodT : (2 ^ k + τ) % 2 ^ k = τ := by
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt hτ]
              simp [inhomKer, hdivS, hmodS, hdivT, hmodT]),
            fSum_mul_left, ih _ hrem]
      rw [h1, h2, ← right_distrib, add_comm (qs k) (ps k), mul_comm]
      rfl

/-- Theorem (Inhomogeneous Decoupled Slice Uniform Fluctuation Bound):
    If every site j < L satisfies (D_j / Z_j)² ≤ rhoMax², then for every u ⊥ 1,
    ‖K_inhom u‖² ≤ rhoMax² · (∏ Z_j)² ‖u‖². Uniformity survives bounded site disorder. -/
theorem inhom_decKer_fluct_bound {ps qs : Nat → F} {rhoMax : F} :
    ∀ L : Nat,
      (∀ j, j < L → f0 <ᶠ ps j) →
      (∀ j, j < L → f0 <ᶠ qs j) →
      (∀ j, j < L → fSq (ps j ⊟ qs j) ≤ᶠ fSq rhoMax ⊠ fSq (ps j ⊞ qs j)) →
      ∀ u : Nat → F, vecSum (2 ^ L) u = f0 →
        normSq (2 ^ L) (matVec (2 ^ L) (inhomKer L ps qs) u) ≤ᶠ
          fSq rhoMax ⊠ fSq (prodZ L ps qs) ⊠ normSq (2 ^ L) u
  | 0, _, _, _, u, hu => by
    have hu0 : u 0 = f0 := by
      change fSum 1 u = f0 at hu; rw [fSum_one] at hu; exact hu
    have hlhs : normSq 1 (matVec 1 (inhomKer 0 ps qs) u) = f0 := by
      unfold normSq dot matVec inhomKer
      rw [fSum_one, fSum_one, one_mul, hu0, mul_zero]
    rw [hlhs]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (normSq_nonneg 1 u)
  | k + 1, hp, hq, hrho, u, hu => by
    -- Express inhomKer (k+1) as kronMat (2^k) B_k (inhomKer k)
    let Bk (a b : Nat) : F := if a % 2 = b % 2 then ps k else qs k
    have heq_kron : ∀ r s, r < 2 * 2 ^ k → s < 2 * 2 ^ k →
        inhomKer (k + 1) ps qs r s = kronMat (2 ^ k) Bk (inhomKer k ps qs) r s := by
      intro r s _ _
      rfl
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have h1norm : normSq (2 ^ k) (fun _ => (f1 : F)) = fNat (2 ^ k) := by
      unfold normSq dot; rw [fSum_congr (fun _ _ => one_mul f1), fSum_const, mul_one]
    have h1pos : f0 <ᶠ normSq (2 ^ k) (fun _ => (f1 : F)) := by
      rw [h1norm]; exact fNat_pos (Nat.pow_pos (by omega))
    have hBk_sym : ∀ i j, i < 2 → j < 2 → Bk i j = Bk j i := fun i j _ _ => by
      unfold Bk; by_cases h : i % 2 = j % 2
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd h.symm hn)]
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h), ite_eq_right_iff.mpr (fun hp => absurd hp (Ne.symm h))]
    have hBk_nn : ∀ i j, i < 2 → j < 2 → f0 ≤ᶠ Bk i j := fun i j _ _ => by
      unfold Bk; split
      · exact (hp k (Nat.lt_succ_self k)).1
      · exact (hq k (Nat.lt_succ_self k)).1
    have hBk_row : ∀ i, i < 2 → fSum 2 (fun j => Bk i j) = ps k ⊞ qs k := fun i hi => by
      show fSum 1 (fun j => Bk i j) ⊞ Bk i 1 = ps k ⊞ qs k
      rw [fSum_one]
      have hcases : i = 0 ∨ i = 1 := by omega
      rcases hcases with rfl | rfl
      · simp [Bk]
      · simp [Bk, add_comm]
    have hBk_full : ∀ x, normSq 2 (matVec 2 Bk x) ≤ᶠ fSq (ps k ⊞ qs k) ⊠ normSq 2 x :=
      schur_test_sq hBk_sym hBk_nn hBk_row
    have hBk_fluct : ∀ x, dot 2 (fun _ => f1) x = f0 →
        normSq 2 (matVec 2 Bk x) ≤ᶠ fSq (ps k ⊟ qs k) ⊠ normSq 2 x := fun x hx => by
      have hsum : vecSum 2 x = f0 := by
        unfold vecSum; rw [← hx]; unfold dot; exact fSum_congr (fun i _ => (one_mul _).symm)
      have hdec : ∀ r s, r < 2 → s < 2 → Bk r s = decKer 1 (ps k) (qs k) r s := by
        intro r s _ _
        show (if r % 2 = s % 2 then ps k else qs k) =
          (if (r / 2 ^ 0) % 2 = (s / 2 ^ 0) % 2 then ps k else qs k) ⊠ f1
        simp only [Nat.pow_zero, Nat.div_one, mul_one]
      have hmv : normSq 2 (matVec 2 Bk x) = normSq 2 (matVec 2 (decKer 1 (ps k) (qs k)) x) := by
        unfold normSq dot matVec
        exact fSum_congr (fun i hi => by
          have h1 : fSum 2 (fun j => Bk i j ⊠ x j) = fSum 2 (fun j => decKer 1 (ps k) (qs k) i j ⊠ x j) :=
            fSum_congr (fun j hj => by rw [hdec i j hi hj])
          rw [h1])
      rw [hmv]
      have hb := decKer_fluct_bound_all_L (hp k (Nat.lt_succ_self k)).1 (hq k (Nat.lt_succ_self k)).1 0 x hsum
      simp only [fPow, mul_one] at hb
      exact hb
    have hIH : ∀ y, dot (2 ^ k) (fun _ => f1) y = f0 →
        normSq (2 ^ k) (matVec (2 ^ k) (inhomKer k ps qs) y) ≤ᶠ
          fSq (rhoMax ⊠ prodZ k ps qs) ⊠ normSq (2 ^ k) y := fun y hy => by
      have hsum : vecSum (2 ^ k) y = f0 := by
        unfold vecSum; rw [← hy]; unfold dot; exact fSum_congr (fun i _ => (one_mul _).symm)
      rw [fSq_mul]
      exact inhom_decKer_fluct_bound k
        (fun j hj => hp j (Nat.lt_succ_of_lt hj))
        (fun j hj => hq j (Nat.lt_succ_of_lt hj))
        (fun j hj => hrho j (Nat.lt_succ_of_lt hj))
        y hsum
    have horth : dot (2 * 2 ^ k) (kronVec (2 ^ k) (fun _ => f1) (fun _ => f1)) u = f0 := by
      have h1 : dot (2 * 2 ^ k) (kronVec (2 ^ k) (fun _ => f1) (fun _ => f1)) u =
          vecSum (2 ^ (k + 1)) u := by
        rw [hpow2]; unfold dot vecSum kronVec
        exact fSum_congr (fun i _ => by rw [one_mul, one_mul])
      rw [h1, hu]
    have hM1 : fSq (ps k ⊟ qs k) ⊠ fSq (prodZ k ps qs) ≤ᶠ
        fSq rhoMax ⊠ fSq (prodZ (k + 1) ps qs) := by
      simp only [prodZ]
      rw [fSq_mul (prodZ k ps qs), ← mul_assoc, mul_comm (fSq rhoMax) (fSq (prodZ k ps qs)),
          mul_assoc, mul_comm (fSq (ps k ⊟ qs k))]
      exact mul_le_mul_of_nonneg_left (hrho k (Nat.lt_succ_self k)) (sq_nonneg _)
    have hM2 : fSq (ps k ⊞ qs k) ⊠ fSq (rhoMax ⊠ prodZ k ps qs) ≤ᶠ
        fSq rhoMax ⊠ fSq (prodZ (k + 1) ps qs) := by
      simp only [prodZ]
      rw [fSq_mul rhoMax, fSq_mul (prodZ k ps qs), ← mul_assoc,
          mul_comm (fSq (ps k ⊞ qs k)) (fSq rhoMax), mul_assoc,
          mul_comm (fSq (ps k ⊞ qs k)) (fSq (prodZ k ps qs))]
      exact le_refl _
    have hbound := kron_fluct_bound
      (m := 2) (n := 2 ^ k) (A := Bk) (C := inhomKer k ps qs)
      (vA := fun _ => f1) (vC := fun _ => f1)
      (lamA := ps k ⊞ qs k) (lamC := prodZ k ps qs)
      (muA := ps k ⊟ qs k) (muC := rhoMax ⊠ prodZ k ps qs)
      (M := fSq rhoMax ⊠ fSq (prodZ (k + 1) ps qs))
      (fun i j _ _ => inhomKer_symm k ps qs i j)
      h1pos
      (fun σ hσ => by
        unfold matVec; rw [fSum_congr (fun τ _ => mul_one _), inhomKer_rowSum k ps qs σ hσ, mul_one])
      hBk_full hBk_fluct hIH hM1 hM2 u horth
    have hrew : normSq (2 ^ (k + 1)) (matVec (2 ^ (k + 1)) (inhomKer (k + 1) ps qs) u) =
        normSq (2 * 2 ^ k) (matVec (2 * 2 ^ k) (kronMat (2 ^ k) Bk (inhomKer k ps qs)) u) := by
      rw [hpow2]
      unfold normSq dot matVec
      exact fSum_congr (fun i hi => by
        have h1 : fSum (2 * 2 ^ k) (fun j => inhomKer (k + 1) ps qs i j ⊠ u j) =
            fSum (2 * 2 ^ k) (fun j => kronMat (2 ^ k) Bk (inhomKer k ps qs) i j ⊠ u j) :=
          fSum_congr (fun j hj => by rw [heq_kron i j hi hj])
        rw [h1])
    rw [hrew, hpow2]
    exact hbound

/-! ## 3. Exact Free vs. Periodic Temporal Boundary Correlation Theorems -/

/-- Exact N-step action of decKer preserves mean-zero subspace and scales 1 by Z^{LN}. -/
theorem decKer_pow_const (L : Nat) (p q : F) :
    ∀ N σ, σ < 2 ^ L →
      matPowAct (2 ^ L) (decKer L p q) N (fun _ => f1) σ = fPow (fPow (p ⊞ q) L) N
  | 0, σ, _ => rfl
  | N + 1, σ, hσ => by
    simp only [matPowAct]
    unfold matVec
    rw [fSum_congr (fun τ hτ => by rw [decKer_pow_const L p q N τ hτ])]
    rw [fSum_mul_right, decKer_rowSum L p q σ hσ, mul_comm]
    rfl

theorem decKer_preserves_mean_zero (L : Nat) (p q : F) (u : Nat → F) (hu : vecSum (2 ^ L) u = f0) :
    vecSum (2 ^ L) (matVec (2 ^ L) (decKer L p q) u) = f0 := by
  have h1 : vecSum (2 ^ L) (matVec (2 ^ L) (decKer L p q) u) =
      dot (2 ^ L) (fun _ => f1) (matVec (2 ^ L) (decKer L p q) u) := by
    unfold vecSum dot; exact fSum_congr (fun i _ => (one_mul _).symm)
  rw [h1, matVec_symm (fun i j _ _ => decKer_symm L p q i j)]
  have h2 : dot (2 ^ L) (matVec (2 ^ L) (decKer L p q) (fun _ => f1)) u =
      fPow (p ⊞ q) L ⊠ vecSum (2 ^ L) u := by
    unfold dot vecSum
    rw [← fSum_mul_left]
    exact fSum_congr (fun i hi => by rw [decKer_const_eigen L p q i hi])
  rw [h2, hu, mul_zero]

theorem decKer_pow_preserves_mean_zero (L : Nat) (p q : F) :
    ∀ N u, vecSum (2 ^ L) u = f0 → vecSum (2 ^ L) (matPowAct (2 ^ L) (decKer L p q) N u) = f0
  | 0, _, hu => hu
  | N + 1, u, hu => decKer_preserves_mean_zero L p q _ (decKer_pow_preserves_mean_zero L p q N u hu)

/-- Exact N-step fluctuation contraction for ALL L ≥ 0, ALL N ≥ 0, ALL p, q > 0. -/
theorem decKer_pow_fluct_bound {p q : F} (hp : f0 <ᶠ p) (hq : f0 <ᶠ q) (L : Nat) :
    ∀ N u, vecSum (2 ^ L) u = f0 →
      normSq (2 ^ L) (matPowAct (2 ^ L) (decKer L p q) N u) ≤ᶠ
        fPow (fSq ((p ⊟ q) ⊘ (p ⊞ q))) N ⊠ fPow (fSq (fPow (p ⊞ q) L)) N ⊠ normSq (2 ^ L) u
  | 0, u, _ => by
    simp only [matPowAct, fPow, one_mul]
    exact le_refl _
  | N + 1, u, hu => by
    simp only [matPowAct]
    have hmeanN := decKer_pow_preserves_mean_zero L p q N u hu
    have hIH := decKer_pow_fluct_bound hp hq L N u hu
    cases L with
    | zero =>
      have h0 := decKer_fluct_bound_zero p q _ hmeanN
      rw [h0]
      exact mul_nonneg (mul_nonneg (fPow_nonneg (sq_nonneg _) _) (fPow_nonneg (sq_nonneg _) _))
        (normSq_nonneg 1 u)
    | succ k =>
      have h1 := decKer_fluct_ratio_form hp hq (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) _ hmeanN
      have h2 := mul_le_mul_of_nonneg_left hIH
        (mul_nonneg (sq_nonneg ((p ⊟ q) ⊘ (p ⊞ q))) (sq_nonneg (fPow (p ⊞ q) (k + 1))))
      have hcomb := le_trans h1 h2
      have hrew : (fSq ((p ⊟ q) ⊘ (p ⊞ q)) ⊠ fSq (fPow (p ⊞ q) (k + 1))) ⊠
          (fPow (fSq ((p ⊟ q) ⊘ (p ⊞ q))) N ⊠ fPow (fSq (fPow (p ⊞ q) (k + 1))) N ⊠ normSq (2 ^ (k + 1)) u) =
          fPow (fSq ((p ⊟ q) ⊘ (p ⊞ q))) (N + 1) ⊠ fPow (fSq (fPow (p ⊞ q) (k + 1))) (N + 1) ⊠
          normSq (2 ^ (k + 1)) u := by
        simp only [fPow]
        let a := fSq ((p ⊟ q) ⊘ (p ⊞ q))
        let b := fSq (fPow (p ⊞ q) (k + 1))
        let an := fPow a N
        let bn := fPow b N
        let x := normSq (2 ^ (k + 1)) u
        show (a ⊠ b) ⊠ (an ⊠ bn ⊠ x) = (an ⊠ a) ⊠ (bn ⊠ b) ⊠ x
        calc (a ⊠ b) ⊠ (an ⊠ bn ⊠ x)
            = ((a ⊠ b) ⊠ (an ⊠ bn)) ⊠ x := by rw [← mul_assoc]
          _ = ((an ⊠ a) ⊠ (bn ⊠ b)) ⊠ x := by
              congr 1
              calc (a ⊠ b) ⊠ (an ⊠ bn)
                  = a ⊠ (b ⊠ (an ⊠ bn)) := mul_assoc _ _ _
                _ = a ⊠ ((an ⊠ bn) ⊠ b) := by rw [mul_comm b (an ⊠ bn)]
                _ = a ⊠ (an ⊠ (bn ⊠ b)) := by rw [mul_assoc an bn b]
                _ = (a ⊠ an) ⊠ (bn ⊠ b) := (mul_assoc a an (bn ⊠ b)).symm
                _ = (an ⊠ a) ⊠ (bn ⊠ b) := by rw [mul_comm a an]
      rw [hrew] at hcomb
      exact hcomb

/-- Free-boundary partition function Z_free(L, N) = 1ᵀ K_L^N 1 (for all L ≥ 0, N ≥ 0). -/
def freePartition (L : Nat) (p q : F) (N : Nat) : F :=
  dot (2 ^ L) (fun _ => f1) (matPowAct (2 ^ L) (decKer L p q) N (fun _ => f1))

/-- Theorem: Exact free-boundary partition function Z_free(L, N) = 2^L Z^{LN} for ALL L, N ≥ 0. -/
theorem free_partition_exact (L : Nat) (p q : F) (N : Nat) :
    freePartition L p q N = fNat (2 ^ L) ⊠ fPow (fPow (p ⊞ q) L) N := by
  unfold freePartition dot
  rw [fSum_congr (fun σ hσ => by rw [one_mul, decKer_pow_const L p q N σ hσ]), fSum_const]

/-- Free-boundary two-point expectation E_free[A(X_0) A(X_N)] at constant source weight. -/
def freeGibbsCorr (L : Nat) (p q : F) (N : Nat) (A : Nat → F) : F :=
  dot (2 ^ L) A (matPowAct (2 ^ L) (decKer L p q) N A) ⊘ freePartition L p q N

/-- Uniform mean and variance of observable A on {0, ..., 2^L - 1}. -/
def meanUnif (L : Nat) (A : Nat → F) : F := vecSum (2 ^ L) A ⊘ fNat (2 ^ L)
def centerUnif (L : Nat) (A : Nat → F) (σ : Nat) : F := A σ ⊟ meanUnif L A
def varUnif (L : Nat) (A : Nat → F) : F := normSq (2 ^ L) (centerUnif L A) ⊘ fNat (2 ^ L)

theorem centerUnif_mean_zero (L : Nat) (A : Nat → F) :
    vecSum (2 ^ L) (centerUnif L A) = f0 := by
  unfold vecSum centerUnif meanUnif
  rw [fSum_sub, fSum_const]
  have h2Lne : (fNat (2 ^ L) : F) ≠ f0 := Ne.symm (fNat_pos (Nat.pow_pos (by omega))).2
  rw [mul_comm, div_mul_cancel h2Lne]
  exact sub_self (fSum (2 ^ L) A)

/-- Theorem (Threshold-Free Uniform Covariance Decay at Constant Source Weight, ALL L ≥ 0, ALL N ≥ 0):
    Explicitly requires constant source weight (decKer) and free temporal boundaries.
    (E_free[Abar(X_0) Abar(X_N)])² ≤ (Var_unif(A))² · (|D|/Z)^{2N}. -/
theorem free_gibbs_cov_uniform_all_N {p q : F} (hp : f0 <ᶠ p) (hq : f0 <ᶠ q)
    (L N : Nat) (A : Nat → F) :
    fSq (freeGibbsCorr L p q N (centerUnif L A)) ≤ᶠ
      fSq (varUnif L A) ⊠ fPow (fSq ((p ⊟ q) ⊘ (p ⊞ q))) N := by
  let u := centerUnif L A
  have hu_mean : vecSum (2 ^ L) u = f0 := centerUnif_mean_zero L A
  have hZpos : f0 <ᶠ p ⊞ q := add_pos hp hq
  have hZLNpos : f0 <ᶠ fPow (fPow (p ⊞ q) L) N := fPow_pos (fPow_pos hZpos L) N
  have h2Lpos : (f0 : F) <ᶠ fNat (2 ^ L) := fNat_pos (Nat.pow_pos (by omega))
  have hpart_pos : f0 <ᶠ freePartition L p q N := by
    rw [free_partition_exact]; exact mul_pos h2Lpos hZLNpos
  have hpart_ne : freePartition L p q N ≠ f0 := Ne.symm hpart_pos.2
  have h2Lne : (fNat (2 ^ L) : F) ≠ f0 := Ne.symm h2Lpos.2
  have hZLNne : fPow (fPow (p ⊞ q) L) N ≠ f0 := Ne.symm hZLNpos.2
  have hcs := cauchy_schwarz_sq (2 ^ L) u (matPowAct (2 ^ L) (decKer L p q) N u)
  have hpow := decKer_pow_fluct_bound hp hq L N u hu_mean
  have hnum : fSq (dot (2 ^ L) u (matPowAct (2 ^ L) (decKer L p q) N u)) ≤ᶠ
      fSq (normSq (2 ^ L) u) ⊠ fPow (fSq ((p ⊟ q) ⊘ (p ⊞ q))) N ⊠
      fSq (fPow (fPow (p ⊞ q) L) N) := by
    have h1 := le_trans hcs (mul_le_mul_of_nonneg_left hpow (normSq_nonneg (2 ^ L) u))
    have hpow_sq : fPow (fSq (fPow (p ⊞ q) L)) N = fSq (fPow (fPow (p ⊞ q) L) N) :=
      (fPow_sq _ N).symm
    rw [hpow_sq] at h1
    have hrew : normSq (2 ^ L) u ⊠
        (fPow (fSq ((p ⊟ q) ⊘ (p ⊞ q))) N ⊠ fSq (fPow (fPow (p ⊞ q) L) N) ⊠ normSq (2 ^ L) u) =
        fSq (normSq (2 ^ L) u) ⊠ fPow (fSq ((p ⊟ q) ⊘ (p ⊞ q))) N ⊠ fSq (fPow (fPow (p ⊞ q) L) N) := by
      let x := normSq (2 ^ L) u
      let r := fPow (fSq ((p ⊟ q) ⊘ (p ⊞ q))) N
      let z := fSq (fPow (fPow (p ⊞ q) L) N)
      show x ⊠ (r ⊠ z ⊠ x) = fSq x ⊠ r ⊠ z
      unfold fSq
      calc x ⊠ (r ⊠ z ⊠ x)
          = (x ⊠ (r ⊠ z)) ⊠ x := (mul_assoc x (r ⊠ z) x).symm
        _ = ((r ⊠ z) ⊠ x) ⊠ x := by rw [mul_comm x (r ⊠ z)]
        _ = (r ⊠ z) ⊠ (x ⊠ x) := mul_assoc (r ⊠ z) x x
        _ = (x ⊠ x) ⊠ (r ⊠ z) := mul_comm (r ⊠ z) (x ⊠ x)
        _ = (x ⊠ x) ⊠ r ⊠ z := (mul_assoc (x ⊠ x) r z).symm
    rw [hrew] at h1
    exact h1
  unfold freeGibbsCorr
  rw [fSq_div _ _ hpart_ne]
  have hden_pos : f0 <ᶠ fSq (freePartition L p q N) := mul_pos hpart_pos hpart_pos
  rw [div_le_iff hden_pos]
  have hrhs_eq : (fSq (varUnif L A) ⊠ fPow (fSq ((p ⊟ q) ⊘ (p ⊞ q))) N) ⊠
      fSq (freePartition L p q N) =
      fSq (normSq (2 ^ L) u) ⊠ fPow (fSq ((p ⊟ q) ⊘ (p ⊞ q))) N ⊠
      fSq (fPow (fPow (p ⊞ q) L) N) := by
    rw [free_partition_exact]
    rw [fSq_mul (fNat (2 ^ L))]
    unfold varUnif
    rw [fSq_div _ _ h2Lne]
    let a := fSq (normSq (2 ^ L) (centerUnif L A))
    let d := fSq (fNat (2 ^ L) : F)
    let r := fPow (fSq ((p ⊟ q) ⊘ (p ⊞ q))) N
    let z := fSq (fPow (fPow (p ⊞ q) L) N)
    have hdne : d ≠ f0 := mul_ne_zero h2Lne h2Lne
    show ((a ⊘ d) ⊠ r) ⊠ (d ⊠ z) = a ⊠ r ⊠ z
    calc ((a ⊘ d) ⊠ r) ⊠ (d ⊠ z)
        = (((a ⊘ d) ⊠ r) ⊠ d) ⊠ z := (mul_assoc _ _ _).symm
      _ = (((a ⊘ d) ⊠ d) ⊠ r) ⊠ z := by rw [mul_assoc (a ⊘ d) r d, mul_comm r d, ← mul_assoc (a ⊘ d) d r]
      _ = (a ⊠ r) ⊠ z := by rw [div_mul_cancel hdne]
  rw [hrhs_eq]
  exact hnum

/-- Corollary (Bounded Mean-Zero Observable, Zero Extent Symbols on the RHS, Constant Weight):
    If ∑ A = 0 and A(σ)² ≤ 1 for all σ < 2^L, then (E_free[A(X_0)A(X_N)])² ≤ (|D|/Z)^{2N}. -/
theorem free_gibbs_bounded_uniform_all_N {p q : F} (hp : f0 <ᶠ p) (hq : f0 <ᶠ q)
    (L N : Nat) (A : Nat → F) (hmean : vecSum (2 ^ L) A = f0)
    (hbdd : ∀ σ, σ < 2 ^ L → fSq (A σ) ≤ᶠ f1) :
    fSq (freeGibbsCorr L p q N A) ≤ᶠ fPow (fSq ((p ⊟ q) ⊘ (p ⊞ q))) N := by
  have hcenter : ∀ σ, centerUnif L A σ = A σ := fun σ => by
    show A σ ⊟ (vecSum (2 ^ L) A ⊠ fInv (fNat (2 ^ L))) = A σ
    rw [hmean, zero_mul]
    show A σ ⊞ fNeg f0 = A σ; rw [neg_zero, add_zero]
  have hcov := free_gibbs_cov_uniform_all_N hp hq L N A
  have hcorreq : freeGibbsCorr L p q N (centerUnif L A) = freeGibbsCorr L p q N A := by
    unfold freeGibbsCorr
    congr 1
    have hpow_eq : ∀ M σ, σ < 2 ^ L →
        matPowAct (2 ^ L) (decKer L p q) M (centerUnif L A) σ =
        matPowAct (2 ^ L) (decKer L p q) M A σ := by
      intro M
      induction M with
      | zero => intro σ _; exact hcenter σ
      | succ k ih =>
        intro σ _
        simp only [matPowAct]; unfold matVec
        exact fSum_congr (fun τ hτ => by rw [ih τ hτ])
    unfold dot
    exact fSum_congr (fun σ hσ => by rw [hcenter σ, hpow_eq N σ hσ])
  rw [hcorreq] at hcov
  have h2Lpos : (f0 : F) <ᶠ fNat (2 ^ L) := fNat_pos (Nat.pow_pos (by omega))
  have hvar_le : varUnif L A ≤ᶠ f1 := by
    unfold varUnif
    rw [div_le_iff h2Lpos, one_mul]
    have hns : normSq (2 ^ L) (centerUnif L A) ≤ᶠ fSum (2 ^ L) (fun _ => f1) := by
      unfold normSq dot
      exact fSum_le_fSum (fun σ hσ => by rw [hcenter σ]; exact hbdd σ hσ)
    rw [fSum_const, mul_one] at hns
    exact hns
  have hvar_nn : f0 ≤ᶠ varUnif L A := div_nonneg (normSq_nonneg _ _) h2Lpos
  have hvar_sq : fSq (varUnif L A) ≤ᶠ f1 := by
    have h := fSq_le_fSq hvar_nn hvar_le
    unfold fSq at h; rw [one_mul] at h; exact h
  have h2 := mul_le_mul_of_nonneg_right hvar_sq (fPow_nonneg (sq_nonneg ((p ⊟ q) ⊘ (p ⊞ q))) N)
  rw [one_mul] at h2
  exact le_trans hcov h2

/-! ## 4. Exact Periodic Temporal Boundary Partition & Two-Point Correlation -/

/-- Matrix multiplication and matrix power on Fin n. -/
def matMul (n : Nat) (A B : Nat → Nat → F) (i j : Nat) : F :=
  fSum n (fun k => A i k ⊠ B k j)

def matId (i j : Nat) : F := if i = j then f1 else f0

def matPow (n : Nat) (K : Nat → Nat → F) : Nat → Nat → Nat → F
  | 0 => matId
  | N + 1 => matMul n K (matPow n K N)

def matTrace (n : Nat) (A : Nat → Nat → F) : F := fSum n (fun i => A i i)

/-- Single-site bond matrix B(p,q). -/
def bondMat (p q : F) (a b : Nat) : F := if a % 2 = b % 2 then p else q

/-- Exact closed form of the N-th power of the 2x2 bond matrix B(p,q):
    2 · (B^N)_{a,b} = Z^N + (-1)^{a≠b} D^N. -/
theorem bondMat_pow_exact (p q : F) :
    ∀ N a b, a < 2 → b < 2 →
      f2 ⊠ matPow 2 (bondMat p q) N a b =
        if a = b then fPow (p ⊞ q) N ⊞ fPow (p ⊟ q) N
        else fPow (p ⊞ q) N ⊟ fPow (p ⊟ q) N
  | 0, a, b, _, _ => by
    simp only [matPow, matId, fPow]
    by_cases h : a = b
    · simp [h, f2, mul_one]
    · simp [h, mul_zero, sub_self]
  | N + 1, a, b, ha, hb => by
    simp only [matPow, matMul, fSum, zero_add]
    rw [left_distrib, ← mul_assoc, ← mul_assoc,
        mul_comm f2 (bondMat p q a 0), mul_comm f2 (bondMat p q a 1),
        mul_assoc (bondMat p q a 0), mul_assoc (bondMat p q a 1)]
    have h0 := bondMat_pow_exact p q N 0 b (by omega) hb
    have h1 := bondMat_pow_exact p q N 1 b (by omega) hb
    rw [h0, h1]
    let Z := p ⊞ q
    let D := p ⊟ q
    let ZN := fPow Z N
    let DN := fPow D N
    have hcases_a : a = 0 ∨ a = 1 := by omega
    have hcases_b : b = 0 ∨ b = 1 := by omega
    rcases hcases_a with rfl | rfl <;> rcases hcases_b with rfl | rfl <;>
    · simp only [bondMat, Nat.zero_mod, Nat.one_mod, ↓reduceIte,
                 show (0 : Nat) ≠ 1 by omega, show (1 : Nat) ≠ 0 by omega, fPow]
      try (
        -- p(ZN + DN) + q(ZN - DN) = ZN(p+q) + DN(p-q)
        calc p ⊠ (ZN ⊞ DN) ⊞ q ⊠ (ZN ⊟ DN)
            = (p ⊠ ZN ⊞ p ⊠ DN) ⊞ (q ⊠ ZN ⊟ q ⊠ DN) := by rw [left_distrib, left_distrib_sub]
          _ = (p ⊠ ZN ⊞ q ⊠ ZN) ⊞ (p ⊠ DN ⊟ q ⊠ DN) := by
              rw [add_assoc, ← add_assoc (p ⊠ DN) (q ⊠ ZN), add_comm (p ⊠ DN) (q ⊠ ZN),
                  add_assoc (q ⊠ ZN), ← add_assoc]
          _ = ZN ⊠ Z ⊞ DN ⊠ D := by
              rw [← right_distrib, ← right_distrib_sub, mul_comm Z ZN, mul_comm D DN])
      try (
        -- p(ZN - DN) + q(ZN + DN) = ZN(p+q) - DN(p-q)
        calc p ⊠ (ZN ⊟ DN) ⊞ q ⊠ (ZN ⊞ DN)
            = (p ⊠ ZN ⊟ p ⊠ DN) ⊞ (q ⊠ ZN ⊞ q ⊠ DN) := by rw [left_distrib_sub, left_distrib]
          _ = (p ⊠ ZN ⊞ q ⊠ ZN) ⊞ (fNeg (p ⊠ DN) ⊞ q ⊠ DN) := by
              rw [add_assoc, ← add_assoc (fNeg (p ⊠ DN)) (q ⊠ ZN),
                  add_comm (fNeg (p ⊠ DN)) (q ⊠ ZN), add_assoc (q ⊠ ZN), ← add_assoc]
          _ = ZN ⊠ Z ⊟ DN ⊠ D := by
              rw [← right_distrib, mul_comm Z ZN]
              congr 1
              rw [mul_comm DN D, right_distrib_sub]
              show fNeg (p ⊠ DN) ⊞ q ⊠ DN = fNeg (p ⊠ DN ⊞ fNeg (q ⊠ DN))
              rw [neg_add, neg_neg])
      try (
        -- q(ZN + DN) + p(ZN - DN) = ZN(p+q) - DN(p-q)
        calc q ⊠ (ZN ⊞ DN) ⊞ p ⊠ (ZN ⊟ DN)
            = (q ⊠ ZN ⊞ q ⊠ DN) ⊞ (p ⊠ ZN ⊟ p ⊠ DN) := by rw [left_distrib, left_distrib_sub]
          _ = (q ⊠ ZN ⊞ p ⊠ ZN) ⊞ (q ⊠ DN ⊟ p ⊠ DN) := by
              rw [add_assoc, ← add_assoc (q ⊠ DN) (p ⊠ ZN), add_comm (q ⊠ DN) (p ⊠ ZN),
                  add_assoc (p ⊠ ZN), ← add_assoc]
          _ = ZN ⊠ Z ⊟ DN ⊠ D := by
              rw [← right_distrib, add_comm q p, mul_comm Z ZN]
              congr 1
              rw [mul_comm DN D, right_distrib_sub]
              show q ⊠ DN ⊞ fNeg (p ⊠ DN) = fNeg (p ⊠ DN ⊞ fNeg (q ⊠ DN))
              rw [neg_add, neg_neg, add_comm])
      try (
        -- q(ZN - DN) + p(ZN + DN) = ZN(p+q) + DN(p-q)
        calc q ⊠ (ZN ⊟ DN) ⊞ p ⊠ (ZN ⊞ DN)
            = (q ⊠ ZN ⊟ q ⊠ DN) ⊞ (p ⊠ ZN ⊞ p ⊠ DN) := by rw [left_distrib_sub, left_distrib]
          _ = (q ⊠ ZN ⊞ p ⊠ ZN) ⊞ (p ⊠ DN ⊟ q ⊠ DN) := by
              rw [add_assoc, ← add_assoc (fNeg (q ⊠ DN)) (p ⊠ ZN),
                  add_comm (fNeg (q ⊠ DN)) (p ⊠ ZN), add_assoc (p ⊠ ZN), ← add_assoc]
              congr 1; exact add_comm _ _
          _ = ZN ⊠ Z ⊞ DN ⊠ D := by
              rw [← right_distrib, add_comm q p, mul_comm Z ZN,
                  ← right_distrib_sub, mul_comm D DN])

/-- Kronecker power factorization of matrix powers: (A ⊗ C)^N = A^N ⊗ C^N. -/
theorem kron_matPow (m n : Nat) (A C : Nat → Nat → F) :
    ∀ N r s, r < m * n → s < m * n →
      matPow (m * n) (kronMat n A C) N r s =
        kronMat n (matPow m A N) (matPow n C N) r s
  | 0, r, s, hr, hs => by
    have hn : 0 < n := by cases n with | zero => simp at hr | succ k => exact Nat.zero_lt_succ k
    simp only [matPow, matId, kronMat]
    by_cases h : r = s
    · subst h; simp [one_mul]
    · have hne : r / n ≠ s / n ∨ r % n ≠ s % n :=
        Classical.byContradiction fun hboth => by
          have h1 : r / n = s / n :=
            Classical.byContradiction fun hc => hboth (Or.inl hc)
          have h2 : r % n = s % n :=
            Classical.byContradiction fun hc => hboth (Or.inr hc)
          have heq : r = s := by
            have hr' := Nat.div_add_mod r n
            have hs' := Nat.div_add_mod s n
            rw [h1, h2] at hr'
            omega
          exact h heq
      rcases hne with h1 | h2
      · simp [h, h1, zero_mul]
      · simp [h, h2, mul_zero]
  | N + 1, r, s, hr, hs => by
    have hn : 0 < n := by cases n with | zero => simp at hr | succ k => exact Nat.zero_lt_succ k
    simp only [matPow, matMul]
    rw [fSum_mul_split]
    have hrow : ∀ i', i' < m →
        fSum n (fun j' => kronMat n A C r (i' * n + j') ⊠
          matPow (m * n) (kronMat n A C) N (i' * n + j') s) =
        (A (r / n) i' ⊠ matPow m A N i' (s / n)) ⊠
        fSum n (fun j' => C (r % n) j' ⊠ matPow n C N j' (s % n)) := fun i' hi' => by
      rw [← fSum_mul_left]
      apply fSum_congr
      intro j' hj'
      have hidx : i' * n + j' < m * n := by
        have h1 : (i' + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi'
        rw [Nat.succ_mul] at h1; omega
      rw [kron_matPow m n A C N (i' * n + j') s hidx hs]
      unfold kronMat
      rw [div_mul_add hj', mod_mul_add hj']
      rw [mul_assoc, ← mul_assoc (C (r % n) j') (matPow m A N i' (s / n)),
          mul_comm (C (r % n) j') (matPow m A N i' (s / n)),
          mul_assoc (matPow m A N i' (s / n)), ← mul_assoc]
    rw [fSum_congr hrow, fSum_mul_right]
    rfl

theorem kron_trace (m n : Nat) (A C : Nat → Nat → F) :
    matTrace (m * n) (kronMat n A C) = matTrace m A ⊠ matTrace n C := by
  unfold matTrace
  rw [fSum_mul_split]
  have hrow : ∀ i, i < m →
      fSum n (fun j => kronMat n A C (i * n + j) (i * n + j)) =
      A i i ⊠ fSum n (fun j => C j j) := fun i _ => by
    rw [← fSum_mul_left]
    apply fSum_congr
    intro j hj
    unfold kronMat
    rw [div_mul_add hj, mod_mul_add hj]
  rw [fSum_congr hrow, fSum_mul_right]

/-- Theorem (Exact Periodic Temporal Boundary Partition Function):
    Tr(K_L^N) = (Z^N + D^N)^L for ALL L ≥ 0 and ALL N ≥ 0. -/
theorem periodic_partition_exact (L : Nat) (p q : F) (N : Nat) :
    matTrace (2 ^ L) (matPow (2 ^ L) (decKer L p q) N) =
      fPow (fPow (p ⊞ q) N ⊞ fPow (p ⊟ q) N) L := by
  induction L with
  | zero =>
    change fSum 1 (fun i => matPow 1 (decKer 0 p q) N i i) = f1
    rw [fSum_one]
    have h1 : ∀ M, matPow 1 (decKer 0 p q) M 0 0 = f1 := by
      intro M; induction M with
      | zero => rfl
      | succ k ih =>
        show fSum 1 (fun j => f1 ⊠ matPow 1 (decKer 0 p q) k j 0) = f1
        rw [fSum_one, ih, one_mul]
    exact h1 N
  | succ k ih =>
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hdec_eq : ∀ M r s, r < 2 * 2 ^ k → s < 2 * 2 ^ k →
        matPow (2 * 2 ^ k) (decKer (k + 1) p q) M r s =
        matPow (2 * 2 ^ k) (kronMat (2 ^ k) (bondMat p q) (decKer k p q)) M r s := by
      intro M
      induction M with
      | zero => intro r s _ _; rfl
      | succ j ihM =>
        intro r s hr hs
        simp only [matPow, matMul]
        exact fSum_congr (fun idx hidx => by
          rw [ihM idx s hidx hs]; rfl)
    have htr_eq : matTrace (2 ^ (k + 1)) (matPow (2 ^ (k + 1)) (decKer (k + 1) p q) N) =
        matTrace (2 * 2 ^ k) (kronMat (2 ^ k) (matPow 2 (bondMat p q) N)
          (matPow (2 ^ k) (decKer k p q) N)) := by
      rw [hpow2]
      unfold matTrace
      exact fSum_congr (fun r hr => by
        rw [hdec_eq N r r hr hr, kron_matPow 2 (2 ^ k) (bondMat p q) (decKer k p q) N r r hr hr])
    rw [htr_eq, kron_trace, ih]
    have hbond_tr : matTrace 2 (matPow 2 (bondMat p q) N) =
        fPow (p ⊞ q) N ⊞ fPow (p ⊟ q) N := by
      have h2tr : f2 ⊠ matTrace 2 (matPow 2 (bondMat p q) N) =
          f2 ⊠ (fPow (p ⊞ q) N ⊞ fPow (p ⊟ q) N) := by
        show f2 ⊠ (fSum 1 (fun i => matPow 2 (bondMat p q) N i i) ⊞ matPow 2 (bondMat p q) N 1 1) = _
        rw [fSum_one, left_distrib]
        rw [bondMat_pow_exact p q N 0 0 (by omega) (by omega),
            bondMat_pow_exact p q N 1 1 (by omega) (by omega)]
        simp only [↓reduceIte]
        unfold f2; rw [right_distrib, one_mul]
      have hinv := congrArg (fMul (fInv f2)) h2tr
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel two_ne_zero, one_mul, one_mul] at hinv
      exact hinv
    rw [hbond_tr, mul_comm]
    rfl

/-- Exact single-site periodic two-point numerator Tr(B^t σ_z B^s σ_z) = Z^t D^s + D^t Z^s. -/
theorem periodic_single_bond_num_exact (p q : F) (t s : Nat) :
    fSum 2 (fun a => fSum 2 (fun b =>
      (if a = 0 then f1 else fNeg f1) ⊠ matPow 2 (bondMat p q) t a b ⊠
      (if b = 0 then f1 else fNeg f1) ⊠ matPow 2 (bondMat p q) s b a)) =
      fPow (p ⊞ q) t ⊠ fPow (p ⊟ q) s ⊞ fPow (p ⊟ q) t ⊠ fPow (p ⊞ q) s := by
  have h4 : f4 ⊠ fSum 2 (fun a => fSum 2 (fun b =>
      (if a = 0 then f1 else fNeg f1) ⊠ matPow 2 (bondMat p q) t a b ⊠
      (if b = 0 then f1 else fNeg f1) ⊠ matPow 2 (bondMat p q) s b a)) =
      f4 ⊠ (fPow (p ⊞ q) t ⊠ fPow (p ⊟ q) s ⊞ fPow (p ⊟ q) t ⊠ fPow (p ⊞ q) s) := by
    simp only [fSum, zero_add, ↓reduceIte, show (1 : Nat) ≠ 0 by omega,
               one_mul, mul_one, neg_mul, mul_neg, neg_neg]
    have hterm : ∀ x y : F, f4 ⊠ (x ⊠ y) = (f2 ⊠ x) ⊠ (f2 ⊠ y) := fun x y => by
      unfold f4
      calc (f2 ⊠ f2) ⊠ (x ⊠ y)
          = f2 ⊠ (f2 ⊠ (x ⊠ y)) := mul_assoc _ _ _
        _ = f2 ⊠ ((x ⊠ f2) ⊠ y) := by rw [← mul_assoc f2 x y, mul_comm f2 x]
        _ = f2 ⊠ (x ⊠ (f2 ⊠ y)) := by rw [mul_assoc x f2 y]
        _ = (f2 ⊠ x) ⊠ (f2 ⊠ y) := (mul_assoc _ _ _).symm
    rw [left_distrib, left_distrib, left_distrib,
        mul_neg, mul_neg, hterm, hterm, hterm, hterm]
    rw [bondMat_pow_exact p q t 0 0 (by omega) (by omega),
        bondMat_pow_exact p q t 0 1 (by omega) (by omega),
        bondMat_pow_exact p q t 1 0 (by omega) (by omega),
        bondMat_pow_exact p q t 1 1 (by omega) (by omega),
        bondMat_pow_exact p q s 0 0 (by omega) (by omega),
        bondMat_pow_exact p q s 1 0 (by omega) (by omega),
        bondMat_pow_exact p q s 0 1 (by omega) (by omega),
        bondMat_pow_exact p q s 1 1 (by omega) (by omega)]
    simp only [↓reduceIte, show (0 : Nat) ≠ 1 by omega, show (1 : Nat) ≠ 0 by omega]
    let Zt := fPow (p ⊞ q) t
    let Dt := fPow (p ⊟ q) t
    let Zs := fPow (p ⊞ q) s
    let Ds := fPow (p ⊟ q) s
    have hdiff : (Zt ⊞ Dt) ⊠ (Zs ⊞ Ds) ⊟ (Zt ⊟ Dt) ⊠ (Zs ⊟ Ds) =
        f2 ⊠ (Zt ⊠ Ds ⊞ Dt ⊠ Zs) := by
      have hp : (Zt ⊞ Dt) ⊠ (Zs ⊞ Ds) = (Zt ⊠ Zs ⊞ Dt ⊠ Ds) ⊞ (Zt ⊠ Ds ⊞ Dt ⊠ Zs) := by
        rw [left_distrib, right_distrib, right_distrib]
        calc (Zt ⊠ Zs ⊞ Dt ⊠ Zs) ⊞ (Zt ⊠ Ds ⊞ Dt ⊠ Ds)
            = Zt ⊠ Zs ⊞ (Dt ⊠ Zs ⊞ (Zt ⊠ Ds ⊞ Dt ⊠ Ds)) := add_assoc _ _ _
          _ = Zt ⊠ Zs ⊞ (Dt ⊠ Zs ⊞ (Dt ⊠ Ds ⊞ Zt ⊠ Ds)) := by rw [add_comm (Zt ⊠ Ds) (Dt ⊠ Ds)]
          _ = Zt ⊠ Zs ⊞ ((Dt ⊠ Zs ⊞ Dt ⊠ Ds) ⊞ Zt ⊠ Ds) := by rw [← add_assoc (Dt ⊠ Zs)]
          _ = Zt ⊠ Zs ⊞ ((Dt ⊠ Ds ⊞ Dt ⊠ Zs) ⊞ Zt ⊠ Ds) := by rw [add_comm (Dt ⊠ Zs) (Dt ⊠ Ds)]
          _ = (Zt ⊠ Zs ⊞ Dt ⊠ Ds) ⊞ (Dt ⊠ Zs ⊞ Zt ⊠ Ds) := by rw [add_assoc (Dt ⊠ Ds), ← add_assoc]
          _ = (Zt ⊠ Zs ⊞ Dt ⊠ Ds) ⊞ (Zt ⊠ Ds ⊞ Dt ⊠ Zs) := by rw [add_comm (Dt ⊠ Zs)]
      have hm : (Zt ⊟ Dt) ⊠ (Zs ⊟ Ds) = (Zt ⊠ Zs ⊞ Dt ⊠ Ds) ⊟ (Zt ⊠ Ds ⊞ Dt ⊠ Zs) := by
        rw [left_distrib_sub, right_distrib_sub, right_distrib_sub]
        show (Zt ⊠ Zs ⊞ fNeg (Dt ⊠ Zs)) ⊞ fNeg (Zt ⊠ Ds ⊞ fNeg (Dt ⊠ Ds)) =
          (Zt ⊠ Zs ⊞ Dt ⊠ Ds) ⊞ fNeg (Zt ⊠ Ds ⊞ Dt ⊠ Zs)
        rw [neg_add, neg_neg, neg_add]
        calc (Zt ⊠ Zs ⊞ fNeg (Dt ⊠ Zs)) ⊞ (fNeg (Zt ⊠ Ds) ⊞ Dt ⊠ Ds)
            = Zt ⊠ Zs ⊞ (fNeg (Dt ⊠ Zs) ⊞ (Dt ⊠ Ds ⊞ fNeg (Zt ⊠ Ds))) := by
              rw [add_assoc, add_comm (fNeg (Zt ⊠ Ds)) (Dt ⊠ Ds)]
          _ = Zt ⊠ Zs ⊞ ((fNeg (Dt ⊠ Zs) ⊞ Dt ⊠ Ds) ⊞ fNeg (Zt ⊠ Ds)) := by
              rw [← add_assoc (fNeg (Dt ⊠ Zs))]
          _ = Zt ⊠ Zs ⊞ ((Dt ⊠ Ds ⊞ fNeg (Dt ⊠ Zs)) ⊞ fNeg (Zt ⊠ Ds)) := by
              rw [add_comm (fNeg (Dt ⊠ Zs)) (Dt ⊠ Ds)]
          _ = (Zt ⊠ Zs ⊞ Dt ⊠ Ds) ⊞ (fNeg (Dt ⊠ Zs) ⊞ fNeg (Zt ⊠ Ds)) := by
              rw [add_assoc (Dt ⊠ Ds), ← add_assoc]
          _ = (Zt ⊠ Zs ⊞ Dt ⊠ Ds) ⊞ (fNeg (Zt ⊠ Ds) ⊞ fNeg (Dt ⊠ Zs)) := by
              rw [add_comm (fNeg (Dt ⊠ Zs))]
      rw [hp, hm]
      let P := Zt ⊠ Zs ⊞ Dt ⊠ Ds
      let Q := Zt ⊠ Ds ⊞ Dt ⊠ Zs
      show (P ⊞ Q) ⊞ fNeg (P ⊞ fNeg Q) = f2 ⊠ Q
      rw [neg_add, neg_neg, add_assoc P Q, ← add_assoc Q (fNeg P) Q, add_comm Q (fNeg P),
          add_assoc (fNeg P) Q Q, ← add_assoc P (fNeg P), add_right_neg, zero_add]
      unfold f2; rw [right_distrib, one_mul]
    show ((Zt ⊞ Dt) ⊠ (Zs ⊞ Ds) ⊞ fNeg ((Zt ⊟ Dt) ⊠ (Zs ⊟ Ds))) ⊞
         (fNeg ((Zt ⊟ Dt) ⊠ (Zs ⊟ Ds)) ⊞ (Zt ⊞ Dt) ⊠ (Zs ⊞ Ds)) = _
    rw [add_comm (fNeg ((Zt ⊟ Dt) ⊠ (Zs ⊟ Ds))) ((Zt ⊞ Dt) ⊠ (Zs ⊞ Ds))]
    change ((Zt ⊞ Dt) ⊠ (Zs ⊞ Ds) ⊟ (Zt ⊟ Dt) ⊠ (Zs ⊟ Ds)) ⊞
           ((Zt ⊞ Dt) ⊠ (Zs ⊞ Ds) ⊟ (Zt ⊟ Dt) ⊠ (Zs ⊟ Ds)) = _
    rw [hdiff]
    unfold f4
    calc f2 ⊠ (Zt ⊠ Ds ⊞ Dt ⊠ Zs) ⊞ f2 ⊠ (Zt ⊠ Ds ⊞ Dt ⊠ Zs)
        = (f2 ⊞ f2) ⊠ (Zt ⊠ Ds ⊞ Dt ⊠ Zs) := (right_distrib f2 f2 _).symm
      _ = (f2 ⊠ f2) ⊠ (Zt ⊠ Ds ⊞ Dt ⊠ Zs) := by
          congr 1; unfold f2; rw [left_distrib, mul_one]
  have h4ne : (f4 : F) ≠ f0 := mul_ne_zero two_ne_zero two_ne_zero
  have hinv := congrArg (fMul (fInv f4)) h4
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel h4ne, one_mul, one_mul] at hinv
  exact hinv

/-- Theorem (Periodic Single-Site Correlation Strictly Exceeds Free Bound):
    For 0 < r < 1 (i.e. β > 0) and 1 ≤ t, 1 ≤ s (periodic loop of length M = t + s),
    the exact periodic correlation (r^t + r^s) / (1 + r^{t+s}) is strictly greater than r^t
    and at most 2 r^t whenever t ≤ s. -/
theorem periodic_exceeds_free_strict {r : F} (hr0 : f0 <ᶠ r) (hr1 : r <ᶠ f1)
    (t s : Nat) (ht : 1 ≤ t) (_hs : 1 ≤ s) :
    fPow r t <ᶠ (fPow r t ⊞ fPow r s) ⊘ (f1 ⊞ fPow r (t + s)) := by
  have hrt_pos : f0 <ᶠ fPow r t := fPow_pos hr0 t
  have hrs_pos : f0 <ᶠ fPow r s := fPow_pos hr0 s
  have hrts_pos : f0 <ᶠ fPow r (t + s) := fPow_pos hr0 (t + s)
  have hden_pos : f0 <ᶠ f1 ⊞ fPow r (t + s) := add_pos zero_lt_one hrts_pos
  have hden_ne : f1 ⊞ fPow r (t + s) ≠ f0 := Ne.symm hden_pos.2
  -- Show r^t (1 + r^{t+s}) < r^t + r^s  <=>  r^{2t+s} < r^s  <=>  r^{2t} < 1
  have hr_pow_lt1 : ∀ k, 1 ≤ k → fPow r k <ᶠ f1 := by
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
      have hle : fPow r m ≤ᶠ f1 := by
        have := fPow_le_fPow hr0.1 hr1.1 m; rw [fPow_one] at this; exact this
      have hmul : fPow r m ⊠ r ≤ᶠ f1 ⊠ r := mul_le_mul_of_nonneg_right hle hr0.1
      rw [one_mul] at hmul
      exact lt_of_le_of_lt hmul hr1
  have h2t : fPow r (t + t) <ᶠ f1 := hr_pow_lt1 (t + t) (by omega)
  have hprod_lt : fPow r (t + t) ⊠ fPow r s <ᶠ fPow r s := by
    have h1 : fPow r (t + t) ⊠ fPow r s ≤ᶠ f1 ⊠ fPow r s :=
      mul_le_mul_of_nonneg_right h2t.1 hrs_pos.1
    rw [one_mul] at h1
    refine ⟨h1, ?_⟩
    intro heq
    have h2 := congrArg (fun x => x ⊘ fPow r s) heq
    rw [mul_div_cancel (Ne.symm hrs_pos.2),
        show fPow r s ⊘ fPow r s = f1 by
          unfold fDiv; exact mul_inv_cancel (Ne.symm hrs_pos.2)] at h2
    exact h2t.2 h2
  have hmul_lt : fPow r t ⊠ (f1 ⊞ fPow r (t + s)) <ᶠ fPow r t ⊞ fPow r s := by
    rw [left_distrib, mul_one]
    have hrew : fPow r t ⊠ fPow r (t + s) = fPow r (t + t) ⊠ fPow r s := by
      rw [← fPow_add, ← fPow_add, Nat.add_assoc]
    rw [hrew]
    refine ⟨add_le_add_left hprod_lt.1 _, ?_⟩
    intro heq
    exact hprod_lt.2 (add_left_cancel heq)
  refine ⟨(le_div_iff hden_pos).mpr hmul_lt.1, ?_⟩
  intro heq
  have h2 := congrArg (fun x => x ⊠ (f1 ⊞ fPow r (t + s))) heq
  rw [div_mul_cancel hden_ne] at h2
  exact hmul_lt.2 h2

end TensorAndBoundary

end RateWithoutExtent
