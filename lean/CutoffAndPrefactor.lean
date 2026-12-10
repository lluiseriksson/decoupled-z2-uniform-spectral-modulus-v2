/-
  CutoffAndPrefactor.lean
  Exact k-body Walsh-sector contraction, extensive/intensive magnetization rate-vs-prefactor
  separation, exact point-mass chi^2 divergence (1 + r^{2N})^L - 1, algebraic Bernoulli and
  rational-exponential windows, and non-asymptotic two-sided Aldous-Diaconis total-variation
  cutoff theorems for ARR-2026-3EXXMXJD119J1R6R v2.
-/

import TensorAndBoundary

namespace RateWithoutExtent

section CutoffAndPrefactor

variable {F : Type} [OrderedField F]

/-! ## 1. Elementary Algebraic Envelopes (Bernoulli & Rational-Exponential) -/

/-- Exact Bernoulli lower bound: (1 + x)^L ≥ 1 + L·x for all x ≥ 0 and L ≥ 0. -/
theorem bernoulli_one_add_ge {x : F} (hx : f0 ≤ᶠ x) :
    ∀ L : Nat, f1 ⊞ fNat L ⊠ x ≤ᶠ fPow (f1 ⊞ x) L
  | 0 => by
    simp only [fPow, fNat, zero_mul, add_zero]
    exact le_refl f1
  | k + 1 => by
    have ih := bernoulli_one_add_ge hx k
    have h1x : f0 ≤ᶠ f1 ⊞ x := by
      have h := add_le_add (zero_le_one (F := F)) hx
      rw [zero_add] at h; exact h
    have hm := mul_le_mul_of_nonneg_right ih h1x
    have hexp : (f1 ⊞ fNat k ⊠ x) ⊠ (f1 ⊞ x) =
        (f1 ⊞ fNat (k + 1) ⊠ x) ⊞ (fNat k ⊠ fSq x) := by
      rw [left_distrib, mul_one, right_distrib, one_mul, mul_assoc]
      simp only [fNat]
      rw [right_distrib, one_mul, add_assoc f1, ← add_assoc (fNat k ⊠ x) x]
      rw [← add_assoc f1 (fNat k ⊠ x ⊞ x)]
      rfl
    have hsq : f0 ≤ᶠ fNat k ⊠ fSq x := mul_nonneg (fNat_nonneg k) (sq_nonneg x)
    have hle : f1 ⊞ fNat (k + 1) ⊠ x ≤ᶠ (f1 ⊞ fNat k ⊠ x) ⊠ (f1 ⊞ x) := by
      rw [hexp]
      have h := add_le_add_left hsq (f1 ⊞ fNat (k + 1) ⊠ x)
      rw [add_zero] at h; exact h
    exact le_trans hle hm

/-- Exact rational-exponential upper inequality: (1 + x)^L · (1 - L·x) ≤ 1 for all x ≥ 0, L ≥ 0. -/
theorem one_add_pow_mul_one_sub_le {x : F} (hx : f0 ≤ᶠ x) :
    ∀ L : Nat, fPow (f1 ⊞ x) L ⊠ (f1 ⊟ fNat L ⊠ x) ≤ᶠ f1
  | 0 => by
    simp only [fPow, fNat, zero_mul, one_mul]
    show f1 ⊞ fNeg f0 ≤ᶠ f1
    rw [neg_zero, add_zero]
    exact le_refl f1
  | k + 1 => by
    have ih := one_add_pow_mul_one_sub_le hx k
    have h1x : f0 ≤ᶠ f1 ⊞ x := by
      have h := add_le_add (zero_le_one (F := F)) hx
      rw [zero_add] at h; exact h
    have hpow_nn : f0 ≤ᶠ fPow (f1 ⊞ x) k := fPow_nonneg h1x k
    -- (1 + x)(1 - (k+1)x) = (1 - kx) - (k+1)x^2 ≤ 1 - kx
    have hstep : (f1 ⊞ x) ⊠ (f1 ⊟ fNat (k + 1) ⊠ x) ≤ᶠ f1 ⊟ fNat k ⊠ x := by
      have hident : (f1 ⊞ x) ⊠ (f1 ⊟ fNat (k + 1) ⊠ x) ⊞ fNat (k + 1) ⊠ fSq x =
          f1 ⊟ fNat k ⊠ x := by
        rw [right_distrib, one_mul, left_distrib_sub, mul_one]
        have hxterm : x ⊠ (fNat (k + 1) ⊠ x) = fNat (k + 1) ⊠ fSq x := by
          unfold fSq; rw [← mul_assoc, mul_comm x (fNat (k + 1)), mul_assoc]
        rw [hxterm]
        -- ((1 - (k+1)x) + (x - (k+1)x^2)) + (k+1)x^2 = (1 - (k+1)x) + x
        rw [add_assoc (f1 ⊟ fNat (k + 1) ⊠ x), sub_add_cancel]
        -- (1 - (k+1)x) + x = 1 - k x
        simp only [fNat]
        rw [right_distrib, one_mul]
        show (f1 ⊞ fNeg (fNat k ⊠ x ⊞ x)) ⊞ x = f1 ⊞ fNeg (fNat k ⊠ x)
        rw [neg_add, add_assoc f1, add_assoc (fNeg (fNat k ⊠ x)), add_left_neg, add_zero]
      have hnn : f0 ≤ᶠ fNat (k + 1) ⊠ fSq x := mul_nonneg (fNat_nonneg (k + 1)) (sq_nonneg x)
      have hle := add_le_add_left hnn ((f1 ⊞ x) ⊠ (f1 ⊟ fNat (k + 1) ⊠ x))
      rw [add_zero, hident] at hle
      exact hle
    have hm := mul_le_mul_of_nonneg_left hstep hpow_nn
    simp only [fPow]
    rw [mul_assoc]
    exact le_trans hm ih

/-- Corollary: Whenever L·x < 1 and x ≥ 0, (1 + x)^L - 1 ≤ (L·x) / (1 - L·x). -/
theorem one_add_pow_sub_one_le {x : F} (hx : f0 ≤ᶠ x) (L : Nat)
    (hlt : fNat L ⊠ x <ᶠ f1) :
    fPow (f1 ⊞ x) L ⊟ f1 ≤ᶠ (fNat L ⊠ x) ⊘ (f1 ⊟ fNat L ⊠ x) := by
  have hden_pos : f0 <ᶠ f1 ⊟ fNat L ⊠ x :=
    ⟨sub_nonneg_of_le hlt.1, fun h => hlt.2 (eq_of_sub_eq_zero h.symm).symm⟩
  rw [le_div_iff hden_pos]
  have hmain := one_add_pow_mul_one_sub_le hx L
  have hrew : (fPow (f1 ⊞ x) L ⊟ f1) ⊠ (f1 ⊟ fNat L ⊠ x) =
      (fPow (f1 ⊞ x) L ⊠ (f1 ⊟ fNat L ⊠ x) ⊟ f1) ⊞ fNat L ⊠ x := by
    rw [right_distrib_sub, one_mul]
    show (fPow (f1 ⊞ x) L ⊠ (f1 ⊟ fNat L ⊠ x)) ⊞ fNeg (f1 ⊞ fNeg (fNat L ⊠ x)) =
      ((fPow (f1 ⊞ x) L ⊠ (f1 ⊟ fNat L ⊠ x)) ⊞ fNeg f1) ⊞ fNat L ⊠ x
    rw [neg_add, neg_neg, add_assoc]
  rw [hrew]
  have hsub_le : fPow (f1 ⊞ x) L ⊠ (f1 ⊟ fNat L ⊠ x) ⊟ f1 ≤ᶠ f0 := by
    have h := add_le_add_right hmain (fNeg f1)
    rw [add_right_neg] at h
    exact h
  have h2 := add_le_add_right hsub_le (fNat L ⊠ x)
  rw [zero_add] at h2
  exact h2

/-! ## 2. Walsh Characters, k-Body Contraction & Extensive Magnetization -/

/-- Walsh character χ_S(σ) = (-1)^{popcount(S & σ)} defined MSB-recursively on {0, ..., 2^L - 1}. -/
def walshChar : Nat → Nat → Nat → F
  | 0, _, _ => f1
  | L + 1, S, σ =>
      (if (S / 2 ^ L) % 2 = 1 ∧ (σ / 2 ^ L) % 2 = 1 then fNeg f1 else f1) ⊠
      walshChar L (S % 2 ^ L) (σ % 2 ^ L)

/-- Hamming weight (number of 1-bits in the lowest L bits) of mask S. -/
def bitWeight : Nat → Nat → Nat
  | 0, _ => 0
  | L + 1, S => ((S / 2 ^ L) % 2) + bitWeight L (S % 2 ^ L)

theorem bitWeight_le (L S : Nat) : bitWeight L S ≤ L := by
  induction L generalizing S with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [bitWeight]
    have h1 : (S / 2 ^ k) % 2 ≤ 1 := by omega
    have h2 := ih (S % 2 ^ k)
    omega

theorem walshChar_sq (L S σ : Nat) : fSq (walshChar L S σ : F) = f1 := by
  induction L generalizing S σ with
  | zero => unfold walshChar fSq; exact one_mul f1
  | succ k ih =>
    simp only [walshChar]
    rw [fSq_mul, ih (S % 2 ^ k) (σ % 2 ^ k), mul_one]
    split
    · unfold fSq; rw [neg_mul_neg, one_mul]
    · unfold fSq; exact one_mul f1

theorem walshChar_normSq (L S : Nat) :
    normSq (2 ^ L) (walshChar L S : Nat → F) = fNat (2 ^ L) := by
  unfold normSq dot
  rw [fSum_congr (h := fun _ => (f1 : F)) (fun σ _ => by
    show fSq (walshChar L S σ : F) = f1; exact walshChar_sq L S σ), fSum_const, mul_one]

/-- Theorem (Exact Walsh Eigenvalue Equation for All L, S, p, q):
    K_L χ_S = Z^{L - |S|} D^{|S|} χ_S. -/
theorem walshChar_eigen (L : Nat) (p q : F) :
    ∀ S σ, S < 2 ^ L → σ < 2 ^ L →
      matVec (2 ^ L) (decKer L p q) (walshChar L S) σ =
        (fPow (p ⊞ q) (L - bitWeight L S) ⊠ fPow (p ⊟ q) (bitWeight L S)) ⊠ walshChar L S σ := by
  induction L with
  | zero =>
    intro S σ _ _
    unfold matVec decKer walshChar bitWeight
    rw [fSum_one]
    simp only [fPow, Nat.sub_zero, one_mul]
  | succ k ih =>
    intro S σ hS hσ
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hSmod : S % 2 ^ k < 2 ^ k := Nat.mod_lt S hpos
    have hσmod : σ % 2 ^ k < 2 ^ k := Nat.mod_lt σ hpos
    have hbw_le := bitWeight_le k (S % 2 ^ k)
    -- Split matVec into low and high halves of τ
    unfold matVec
    rw [fSum_pow2_succ]
    -- Helper: value of walshChar (k+1) S on low τ (< 2^k) and high 2^k + τ
    have hW_low : ∀ τ, τ < 2 ^ k →
        walshChar (k + 1) S τ = (walshChar k (S % 2 ^ k) τ : F) := fun τ hτ => by
      simp [walshChar, Nat.div_eq_of_lt hτ, Nat.mod_eq_of_lt hτ, one_mul]
    have hW_high : ∀ τ, τ < 2 ^ k →
        walshChar (k + 1) S (2 ^ k + τ) =
          (if (S / 2 ^ k) % 2 = 1 then fNeg f1 else f1) ⊠ walshChar k (S % 2 ^ k) τ := fun τ hτ => by
      have hdiv : ((2 ^ k + τ) / 2 ^ k) % 2 = 1 := by
        rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hτ]
      have hmod : (2 ^ k + τ) % 2 ^ k = τ := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hτ]
      show (if (S / 2 ^ k) % 2 = 1 ∧ ((2 ^ k + τ) / 2 ^ k) % 2 = 1 then fNeg (f1 : F) else f1) ⊠
          walshChar k (S % 2 ^ k) ((2 ^ k + τ) % 2 ^ k) =
          (if (S / 2 ^ k) % 2 = 1 then fNeg (f1 : F) else f1) ⊠ walshChar k (S % 2 ^ k) τ
      simp only [hdiv, hmod, and_true]
    have hlow_ker : ∀ τ, τ < 2 ^ k →
        decKer (k + 1) p q σ τ =
          (if (σ / 2 ^ k) % 2 = 0 then p else q) ⊠ decKer k p q (σ % 2 ^ k) τ := fun τ hτ => by
      simp [decKer, Nat.div_eq_of_lt hτ, Nat.mod_eq_of_lt hτ]
    have hhigh_ker : ∀ τ, τ < 2 ^ k →
        decKer (k + 1) p q σ (2 ^ k + τ) =
          (if (σ / 2 ^ k) % 2 = 1 then p else q) ⊠ decKer k p q (σ % 2 ^ k) τ := fun τ hτ => by
      have hdiv : ((2 ^ k + τ) / 2 ^ k) % 2 = 1 := by
        rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hτ]
      have hmod : (2 ^ k + τ) % 2 ^ k = τ := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hτ]
      simp [decKer, hdiv, hmod]
    have hsum1 : fSum (2 ^ k) (fun τ => decKer (k + 1) p q σ τ ⊠ walshChar (k + 1) S τ) =
        (if (σ / 2 ^ k) % 2 = 0 then p else q) ⊠
          matVec (2 ^ k) (decKer k p q) (walshChar k (S % 2 ^ k)) (σ % 2 ^ k) := by
      unfold matVec
      rw [← fSum_mul_left]
      exact fSum_congr (fun τ hτ => by rw [hlow_ker τ hτ, hW_low τ hτ, mul_assoc])
    have hsum2' : fSum (2 ^ k) (fun τ => decKer (k + 1) p q σ (2 ^ k + τ) ⊠ walshChar (k + 1) S (2 ^ k + τ)) =
        ((if (σ / 2 ^ k) % 2 = 1 then p else q) ⊠ (if (S / 2 ^ k) % 2 = 1 then fNeg f1 else f1)) ⊠
          matVec (2 ^ k) (decKer k p q) (walshChar k (S % 2 ^ k)) (σ % 2 ^ k) := by
      unfold matVec
      rw [← fSum_mul_left]
      exact fSum_congr (fun τ hτ => by
        rw [hhigh_ker τ hτ, hW_high τ hτ]
        rw [mul_assoc, ← mul_assoc (decKer k p q (σ % 2 ^ k) τ),
            mul_comm (decKer k p q (σ % 2 ^ k) τ),
            mul_assoc (if (S / 2 ^ k) % 2 = 1 then fNeg f1 else f1), ← mul_assoc])
    rw [hsum1, hsum2', ← right_distrib, ih (S % 2 ^ k) (σ % 2 ^ k) hSmod hσmod]
    -- Case split on top bits of S and σ
    have hSbit : (S / 2 ^ k) % 2 = 0 ∨ (S / 2 ^ k) % 2 = 1 := by omega
    have hσbit : (σ / 2 ^ k) % 2 = 0 ∨ (σ / 2 ^ k) % 2 = 1 := by omega
    rcases hSbit with hSb | hSb <;> rcases hσbit with hσb | hσb
    · -- S_k = 0, σ_k = 0
      simp only [hSb, hσb, bitWeight, walshChar, ↓reduceIte, show (0 : Nat) ≠ 1 by omega,
                 and_false, Nat.zero_add, mul_one, one_mul]
      have hsub : k + 1 - bitWeight k (S % 2 ^ k) = (k - bitWeight k (S % 2 ^ k)) + 1 := by omega
      rw [hsub]; simp only [fPow]
      rw [← mul_assoc, ← mul_assoc, mul_comm (p ⊞ q) (fPow (p ⊞ q) _)]
    · -- S_k = 0, σ_k = 1
      simp only [hSb, hσb, bitWeight, walshChar, ↓reduceIte, show (1 : Nat) ≠ 0 by omega,
                 show (0 : Nat) ≠ 1 by omega, false_and, Nat.zero_add, mul_one, one_mul]
      have hsub : k + 1 - bitWeight k (S % 2 ^ k) = (k - bitWeight k (S % 2 ^ k)) + 1 := by omega
      rw [hsub]; simp only [fPow]
      rw [add_comm q p, ← mul_assoc, ← mul_assoc, mul_comm (p ⊞ q) (fPow (p ⊞ q) _)]
    · -- S_k = 1, σ_k = 0
      simp only [hSb, hσb, bitWeight, walshChar, ↓reduceIte, show (0 : Nat) ≠ 1 by omega,
                 and_false, mul_neg, mul_one, one_mul]
      have hsub : k + 1 - (1 + bitWeight k (S % 2 ^ k)) = k - bitWeight k (S % 2 ^ k) := by omega
      have hadd : 1 + bitWeight k (S % 2 ^ k) = bitWeight k (S % 2 ^ k) + 1 := by omega
      rw [hsub, hadd]; simp only [fPow]
      show (p ⊟ q) ⊠ ((fPow (p ⊞ q) (k - bitWeight k (S % 2 ^ k)) ⊠ fPow (p ⊟ q) (bitWeight k (S % 2 ^ k))) ⊠
            walshChar k (S % 2 ^ k) (σ % 2 ^ k)) = _
      rw [← mul_assoc, ← mul_assoc, mul_comm (p ⊟ q) (fPow (p ⊞ q) _), mul_assoc (fPow (p ⊞ q) _),
          mul_comm (p ⊟ q) (fPow (p ⊟ q) _)]
    · -- S_k = 1, σ_k = 1
      simp only [hSb, hσb, bitWeight, walshChar, ↓reduceIte, show (1 : Nat) ≠ 0 by omega,
                 and_self, mul_neg, mul_one, neg_mul, one_mul]
      have hsub : k + 1 - (1 + bitWeight k (S % 2 ^ k)) = k - bitWeight k (S % 2 ^ k) := by omega
      have hadd : 1 + bitWeight k (S % 2 ^ k) = bitWeight k (S % 2 ^ k) + 1 := by omega
      rw [hsub, hadd]; simp only [fPow]
      have hqp : q ⊞ fNeg p = fNeg (p ⊟ q) := by
        show q ⊞ fNeg p = fNeg (p ⊞ fNeg q)
        rw [neg_add, neg_neg, add_comm]
      rw [hqp, neg_mul]
      congr 1
      rw [← mul_assoc, ← mul_assoc, mul_comm (p ⊟ q) (fPow (p ⊞ q) _), mul_assoc (fPow (p ⊞ q) _),
          mul_comm (p ⊟ q) (fPow (p ⊟ q) _)]

/-- N-step Walsh eigenvalue equation: K_L^N χ_S = (Z^{L-|S|} D^{|S|})^N χ_S. -/
theorem walshChar_pow_eigen (L : Nat) (p q : F) (S : Nat) (hS : S < 2 ^ L) :
    ∀ N σ, σ < 2 ^ L →
      matPowAct (2 ^ L) (decKer L p q) N (walshChar L S) σ =
        fPow (fPow (p ⊞ q) (L - bitWeight L S) ⊠ fPow (p ⊟ q) (bitWeight L S)) N ⊠ walshChar L S σ
  | 0, σ, _ => by simp [matPowAct, fPow, one_mul]
  | N + 1, σ, hσ => by
    simp only [matPowAct]
    have hcongr : matVec (2 ^ L) (decKer L p q) (matPowAct (2 ^ L) (decKer L p q) N (walshChar L S)) σ =
        fPow (fPow (p ⊞ q) (L - bitWeight L S) ⊠ fPow (p ⊟ q) (bitWeight L S)) N ⊠
          matVec (2 ^ L) (decKer L p q) (walshChar L S) σ := by
      unfold matVec
      rw [← fSum_mul_left]
      exact fSum_congr (fun τ hτ => by
        rw [walshChar_pow_eigen L p q S hS N τ hτ, ← mul_assoc,
            mul_comm (decKer L p q σ τ), mul_assoc])
    rw [hcongr, walshChar_eigen L p q S σ hS hσ, ← mul_assoc]
    rfl

/-- Orthogonality of distinct Walsh characters: ⟨χ_S, χ_T⟩ = 0 for S ≠ T. -/
theorem walshChar_orth :
    ∀ L S T, S < 2 ^ L → T < 2 ^ L → S ≠ T →
      dot (2 ^ L) (walshChar L S : Nat → F) (walshChar L T) = f0
  | 0, S, T, hS, hT, hne => by omega
  | k + 1, S, T, hS, hT, hne => by
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have hSmod : S % 2 ^ k < 2 ^ k := Nat.mod_lt S hpos
    have hTmod : T % 2 ^ k < 2 ^ k := Nat.mod_lt T hpos
    unfold dot
    rw [fSum_pow2_succ]
    have hlow : ∀ σ, σ < 2 ^ k →
        (walshChar (k + 1) S σ : F) ⊠ walshChar (k + 1) T σ =
          walshChar k (S % 2 ^ k) σ ⊠ walshChar k (T % 2 ^ k) σ := fun σ hσ => by
      simp [walshChar, Nat.div_eq_of_lt hσ, Nat.mod_eq_of_lt hσ, one_mul]
    have hhigh : ∀ σ, σ < 2 ^ k →
        (walshChar (k + 1) S (2 ^ k + σ) : F) ⊠ walshChar (k + 1) T (2 ^ k + σ) =
          ((if (S / 2 ^ k) % 2 = 1 then fNeg f1 else f1) ⊠
           (if (T / 2 ^ k) % 2 = 1 then fNeg f1 else f1)) ⊠
          (walshChar k (S % 2 ^ k) σ ⊠ walshChar k (T % 2 ^ k) σ) := fun σ hσ => by
      have hdiv : ((2 ^ k + σ) / 2 ^ k) % 2 = 1 := by
        rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hσ]
      have hmod : (2 ^ k + σ) % 2 ^ k = σ := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hσ]
      simp only [walshChar, hdiv, hmod, and_true]
      rw [mul_assoc, ← mul_assoc (walshChar k (S % 2 ^ k) σ),
          mul_comm (walshChar k (S % 2 ^ k) σ),
          mul_assoc (if (T / 2 ^ k) % 2 = 1 then fNeg f1 else f1), ← mul_assoc]
    rw [fSum_congr hlow, fSum_congr hhigh, fSum_mul_left]
    by_cases htop : (S / 2 ^ k) % 2 = (T / 2 ^ k) % 2
    · have hmod_ne : S % 2 ^ k ≠ T % 2 ^ k := by
        intro heq
        have h2pow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
        have hSdiv : S / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [← h2pow]; exact hS)
        have hTdiv : T / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [← h2pow]; exact hT)
        have hd : S / 2 ^ k = T / 2 ^ k := by
          have h1 : (S / 2 ^ k) % 2 = S / 2 ^ k := Nat.mod_eq_of_lt hSdiv
          have h2 : (T / 2 ^ k) % 2 = T / 2 ^ k := Nat.mod_eq_of_lt hTdiv
          omega
        have hS' := Nat.div_add_mod S (2 ^ k)
        have hT' := Nat.div_add_mod T (2 ^ k)
        rw [hd, heq] at hS'
        omega
      have hih := walshChar_orth k (S % 2 ^ k) (T % 2 ^ k) hSmod hTmod hmod_ne
      unfold dot at hih
      rw [hih, mul_zero, add_zero]
    · have hsign : ((if (S / 2 ^ k) % 2 = 1 then fNeg f1 else f1) ⊠
                    (if (T / 2 ^ k) % 2 = 1 then fNeg f1 else f1) : F) = fNeg f1 := by
        have hSb : (S / 2 ^ k) % 2 = 0 ∨ (S / 2 ^ k) % 2 = 1 := by omega
        have hTb : (T / 2 ^ k) % 2 = 0 ∨ (T / 2 ^ k) % 2 = 1 := by omega
        rcases hSb with h1 | h1 <;> rcases hTb with h2 | h2
        · exfalso; exact htop (by omega)
        · simp [h1, h2, one_mul]
        · simp [h1, h2, mul_one]
        · exfalso; exact htop (by omega)
      rw [hsign, neg_mul, one_mul, add_right_neg]

/-- Exact k-body Walsh-sector contraction: for any mask S of weight |S| ≥ k,
    the N-step correlation ratio of χ_S is exactly (D/Z)^{2 |S| N} ≤ (D/Z)^{2 k N}. -/
theorem k_body_walsh_contraction {p q : F} (hp : f0 <ᶠ p) (hq : f0 <ᶠ q)
    (L k N S : Nat) (hS : S < 2 ^ L) (hw : k ≤ bitWeight L S) :
    normSq (2 ^ L) (matPowAct (2 ^ L) (decKer L p q) N (walshChar L S)) ≤ᶠ
      fPow (fSq ((p ⊟ q) ⊘ (p ⊞ q))) (k * N) ⊠
      fPow (fSq (fPow (p ⊞ q) L)) N ⊠ normSq (2 ^ L) (walshChar L S) := by
  have hZpos : f0 <ᶠ p ⊞ q := add_pos hp hq
  have hZne : p ⊞ q ≠ f0 := Ne.symm hZpos.2
  have hble := bitWeight_le L S
  -- First compute exact normSq of K_L^N χ_S
  have hexact : normSq (2 ^ L) (matPowAct (2 ^ L) (decKer L p q) N (walshChar L S)) =
      fPow (fSq ((p ⊟ q) ⊘ (p ⊞ q))) (bitWeight L S * N) ⊠
      fPow (fSq (fPow (p ⊞ q) L)) N ⊠ normSq (2 ^ L) (walshChar L S) := by
    have hcongr : normSq (2 ^ L) (matPowAct (2 ^ L) (decKer L p q) N (walshChar L S)) =
        normSq (2 ^ L) (fun σ =>
          fPow (fPow (p ⊞ q) (L - bitWeight L S) ⊠ fPow (p ⊟ q) (bitWeight L S)) N ⊠ walshChar L S σ) := by
      unfold normSq dot
      exact fSum_congr (fun σ hσ => by rw [walshChar_pow_eigen L p q S hS N σ hσ])
    rw [hcongr, normSq_smul]
    congr 1
    -- Show (Z^{L-w} D^w)^{2N} = (D/Z)^{2wN} · (Z^L)^{2N}
    have hbase : fPow (p ⊞ q) (L - bitWeight L S) ⊠ fPow (p ⊟ q) (bitWeight L S) =
        fPow ((p ⊟ q) ⊘ (p ⊞ q)) (bitWeight L S) ⊠ fPow (p ⊞ q) L := by
      rw [fPow_div (p ⊟ q) (p ⊞ q) hZne (bitWeight L S)]
      have hLsplit : fPow (p ⊞ q) L = fPow (p ⊞ q) (L - bitWeight L S) ⊠ fPow (p ⊞ q) (bitWeight L S) := by
        have hL : L = (L - bitWeight L S) + bitWeight L S := by omega
        rw [← fPow_add, ← hL]
      rw [hLsplit]
      have hZw_ne : fPow (p ⊞ q) (bitWeight L S) ≠ f0 := Ne.symm (fPow_pos hZpos _).2
      rw [← mul_assoc, mul_comm (fPow (p ⊟ q) _ ⊘ fPow (p ⊞ q) _),
          mul_assoc (fPow (p ⊞ q) (L - bitWeight L S)), div_mul_cancel hZw_ne]
    rw [hbase, fPow_mul_base, fSq_mul, fPow_sq, fPow_sq, fPow_sq]
    congr 1
    -- fPow (fPow a w) N = fPow a (w * N)
    have hpow_mul : ∀ (a : F) (w m : Nat), fPow (fPow a w) m = fPow a (w * m) := by
      intro a w m
      induction m with
      | zero => simp [fPow]
      | succ j ih =>
        rw [Nat.mul_succ, fPow_add a (w * j) w]
        show fPow (fPow a w) j ⊠ fPow a w = fPow a (w * j) ⊠ fPow a w
        rw [ih]
    rw [hpow_mul]
  rw [hexact]
  -- Since (D/Z)^2 ≤ 1 and k*N ≤ w*N, (D/Z)^{2wN} ≤ (D/Z)^{2kN}
  have hr2_le1 : fSq ((p ⊟ q) ⊘ (p ⊞ q)) ≤ᶠ f1 := by
    rw [fSq_div _ _ hZne]
    have hZ2pos : f0 <ᶠ fSq (p ⊞ q) := mul_pos hZpos hZpos
    rw [div_le_iff hZ2pos, one_mul]
    -- (p-q)^2 ≤ (p+q)^2 because (p+q)^2 - (p-q)^2 = 4pq ≥ 0
    have h4pq : fSq (p ⊞ q) ⊟ fSq (p ⊟ q) = f4 ⊠ (p ⊠ q) := by
      unfold fSq f4 f2
      rw [left_distrib, right_distrib, right_distrib, left_distrib_sub, right_distrib_sub, right_distrib_sub]
      rw [mul_comm q p]
      show ((p ⊠ p ⊞ p ⊠ q) ⊞ (p ⊠ q ⊞ q ⊠ q)) ⊞
           fNeg ((p ⊠ p ⊞ fNeg (p ⊠ q)) ⊞ fNeg (p ⊠ q ⊞ fNeg (q ⊠ q))) =
           ((f1 ⊞ f1) ⊠ (f1 ⊞ f1)) ⊠ (p ⊠ q)
      rw [neg_add, neg_add, neg_neg, neg_neg]
      have hl : ((p ⊠ p ⊞ p ⊠ q) ⊞ (p ⊠ q ⊞ q ⊠ q)) ⊞
          ((fNeg (p ⊠ p) ⊞ p ⊠ q) ⊞ (p ⊠ q ⊞ fNeg (q ⊠ q))) =
          (p ⊠ q ⊞ p ⊠ q) ⊞ (p ⊠ q ⊞ p ⊠ q) := by
        have c1 : (p ⊠ p ⊞ p ⊠ q) ⊞ (fNeg (p ⊠ p) ⊞ p ⊠ q) = p ⊠ q ⊞ p ⊠ q := by
          rw [add_assoc (p ⊠ p), ← add_assoc (p ⊠ q) (fNeg (p ⊠ p)),
              add_comm (p ⊠ q) (fNeg (p ⊠ p)), add_assoc (fNeg (p ⊠ p)),
              ← add_assoc (p ⊠ p) (fNeg (p ⊠ p)), add_right_neg, zero_add]
        have c2 : (p ⊠ q ⊞ q ⊠ q) ⊞ (p ⊠ q ⊞ fNeg (q ⊠ q)) = p ⊠ q ⊞ p ⊠ q := by
          rw [add_assoc (p ⊠ q), ← add_assoc (q ⊠ q) (p ⊠ q),
              add_comm (q ⊠ q) (p ⊠ q), add_assoc (p ⊠ q), add_right_neg, add_zero]
        have hre : ((p ⊠ p ⊞ p ⊠ q) ⊞ (p ⊠ q ⊞ q ⊠ q)) ⊞
            ((fNeg (p ⊠ p) ⊞ p ⊠ q) ⊞ (p ⊠ q ⊞ fNeg (q ⊠ q))) =
            ((p ⊠ p ⊞ p ⊠ q) ⊞ (fNeg (p ⊠ p) ⊞ p ⊠ q)) ⊞
            ((p ⊠ q ⊞ q ⊠ q) ⊞ (p ⊠ q ⊞ fNeg (q ⊠ q))) := by
          let A := p ⊠ p ⊞ p ⊠ q
          let B := p ⊠ q ⊞ q ⊠ q
          let C := fNeg (p ⊠ p) ⊞ p ⊠ q
          let E := p ⊠ q ⊞ fNeg (q ⊠ q)
          show (A ⊞ B) ⊞ (C ⊞ E) = (A ⊞ C) ⊞ (B ⊞ E)
          rw [add_assoc A B, ← add_assoc B C E, add_comm B C, add_assoc C B E, ← add_assoc A C]
        rw [hre, c1, c2]
      rw [hl, left_distrib, right_distrib, right_distrib, right_distrib, one_mul, one_mul]
    have hnn : f0 ≤ᶠ f4 ⊠ (p ⊠ q) :=
      mul_nonneg (mul_nonneg zero_lt_two.1 zero_lt_two.1) (mul_nonneg hp.1 hq.1)
    rw [← h4pq] at hnn
    exact le_of_sub_nonneg hnn
  have hpow_anti : ∀ (a : F) (m n : Nat), f0 ≤ᶠ a → a ≤ᶠ f1 → m ≤ n → fPow a n ≤ᶠ fPow a m := by
    intro a m n ha0 ha1 hmn
    have hsplit : n = m + (n - m) := by omega
    rw [hsplit, fPow_add]
    have hrem : fPow a (n - m) ≤ᶠ f1 := by
      have := fPow_le_fPow ha0 ha1 (n - m); rw [fPow_one] at this; exact this
    have h1 := mul_le_mul_of_nonneg_left hrem (fPow_nonneg ha0 m)
    rw [mul_one] at h1
    exact h1
  have hle_pow := hpow_anti (fSq ((p ⊟ q) ⊘ (p ⊞ q))) (k * N) (bitWeight L S * N)
    (sq_nonneg _) hr2_le1 (Nat.mul_le_mul_right N hw)
  have hrest_nn : f0 ≤ᶠ fPow (fSq (fPow (p ⊞ q) L)) N ⊠ normSq (2 ^ L) (walshChar L S) :=
    mul_nonneg (fPow_nonneg (sq_nonneg _) N) (normSq_nonneg _ _)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right hle_pow hrest_nn

/-- Single-site spin observable s_j(σ) = χ_{2^j}(σ) for bit j < L. -/
def siteSpin (L j σ : Nat) : F := walshChar L (2 ^ j) σ

/-- Extensive magnetization observable M_L(σ) = ∑_{j=0}^{L-1} s_j(σ). -/
def magVec (L σ : Nat) : F := fSum L (fun j => siteSpin L j σ)

theorem bitWeight_pow2 : ∀ L j, j < L → bitWeight L (2 ^ j) = 1
  | 0, _, hj => by omega
  | k + 1, j, hj => by
    simp only [bitWeight]
    by_cases heq : j = k
    · subst heq
      have hpos : 0 < 2 ^ j := Nat.pow_pos (by omega)
      rw [Nat.div_self hpos, Nat.mod_self]
      have hzero : ∀ m, bitWeight m 0 = 0 := by
        intro m; induction m with
        | zero => rfl
        | succ r ih => simp [bitWeight, ih]
      rw [hzero j]
    · have hlt : j < k := by omega
      have hpowlt : 2 ^ j < 2 ^ k := Nat.pow_lt_pow_right (by omega) hlt
      rw [Nat.div_eq_of_lt hpowlt, Nat.mod_eq_of_lt hpowlt]
      simp only [Nat.zero_mod, Nat.zero_add]
      exact bitWeight_pow2 k j hlt

/-- Exact eigenvalue equation for extensive magnetization: K_L^N M_L = (Z^{L-1} D)^N M_L. -/
theorem extensive_mag_pow_eigen (L : Nat) (_hL : 1 ≤ L) (p q : F) (N σ : Nat) (hσ : σ < 2 ^ L) :
    matPowAct (2 ^ L) (decKer L p q) N (magVec L) σ =
      fPow (fPow (p ⊞ q) (L - 1) ⊠ (p ⊟ q)) N ⊠ magVec L σ := by
  have hlin : ∀ M (g : Nat → Nat → F) (x : Nat),
      matPowAct (2 ^ L) (decKer L p q) M (fun s => fSum L (fun j => g j s)) x =
      fSum L (fun j => matPowAct (2 ^ L) (decKer L p q) M (g j) x) := by
    intro M
    induction M with
    | zero => intro g x; rfl
    | succ m ih =>
      intro g x
      simp only [matPowAct]; unfold matVec
      rw [fSum_congr (h := fun τ => fSum L (fun j => decKer L p q x τ ⊠ matPowAct (2 ^ L) (decKer L p q) m (g j) τ))
            (fun τ _ => by rw [ih g τ, ← fSum_mul_left])]
      exact fSum_swap (2 ^ L) L _
  unfold magVec
  rw [hlin N (fun j => siteSpin L j) σ, ← fSum_mul_left]
  apply fSum_congr
  intro j hj
  have h2j : 2 ^ j < 2 ^ L := Nat.pow_lt_pow_right (by omega) hj
  unfold siteSpin
  rw [walshChar_pow_eigen L p q (2 ^ j) h2j N σ hσ, bitWeight_pow2 L j hj]
  simp only [fPow, one_mul]

/-- Exact norm squared of extensive magnetization: ‖M_L‖² = L · 2^L. -/
theorem extensive_mag_normSq (L : Nat) :
    normSq (2 ^ L) (magVec L : Nat → F) = fNat L ⊠ fNat (2 ^ L) := by
  unfold normSq dot magVec
  -- Expand (∑_j s_j)^2 = ∑_{j1,j2} ⟨s_{j1}, s_{j2}⟩
  have hexp : fSum (2 ^ L) (fun σ => fSum L (fun j1 => siteSpin L j1 σ : Nat → F) ⊠
      fSum L (fun j2 => siteSpin L j2 σ)) =
      fSum L (fun j1 => fSum L (fun j2 => dot (2 ^ L) (siteSpin L j1 : Nat → F) (siteSpin L j2))) := by
    calc fSum (2 ^ L) (fun σ => fSum L (fun j1 => siteSpin L j1 σ : Nat → F) ⊠ fSum L (fun j2 => siteSpin L j2 σ))
        = fSum (2 ^ L) (fun σ => fSum L (fun j1 => siteSpin L j1 σ ⊠ fSum L (fun j2 => siteSpin L j2 σ))) :=
          fSum_congr (fun σ _ => (fSum_mul_right L _ _).symm)
      _ = fSum L (fun j1 => fSum (2 ^ L) (fun σ => siteSpin L j1 σ ⊠ fSum L (fun j2 => siteSpin L j2 σ))) :=
          fSum_swap (2 ^ L) L _
      _ = fSum L (fun j1 => fSum (2 ^ L) (fun σ => fSum L (fun j2 => siteSpin L j1 σ ⊠ siteSpin L j2 σ))) :=
          fSum_congr (fun j1 _ => fSum_congr (fun σ _ => (fSum_mul_left L _ _).symm))
      _ = fSum L (fun j1 => fSum L (fun j2 => fSum (2 ^ L) (fun σ => siteSpin L j1 σ ⊠ siteSpin L j2 σ))) :=
          fSum_congr (fun j1 _ => fSum_swap (2 ^ L) L _)
  rw [hexp]
  have hinner : ∀ j1, j1 < L →
      fSum L (fun j2 => dot (2 ^ L) (siteSpin L j1 : Nat → F) (siteSpin L j2)) = fNat (2 ^ L) := by
    intro j1 hj1
    -- Split at j2 = j1 using general single-nonzero-term sum lemma
    have hdiag : ∀ (n k : Nat) (g : Nat → F), k < n → (∀ i, i < n → i ≠ k → g i = f0) →
        fSum n g = g k := by
      intro n
      induction n with
      | zero => intro k _ hk; omega
      | succ m ih =>
        intro k g hk hzero
        simp only [fSum]
        by_cases heq : k = m
        · subst heq
          have hrest : fSum k g = f0 := by
            rw [fSum_congr (h := fun _ => (f0 : F)) (fun i hi => hzero i (Nat.lt_succ_of_lt hi) (by omega)),
                fSum_zero]
          rw [hrest, zero_add]
        · have hlt : k < m := by omega
          rw [hzero m (Nat.lt_succ_self m) (Ne.symm heq), add_zero]
          exact ih k g hlt (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne)
    rw [hdiag L j1 _ hj1 (fun j2 hj2 hne => by
      unfold siteSpin
      have h21 : 2 ^ j1 < 2 ^ L := Nat.pow_lt_pow_right (by omega) hj1
      have h22 : 2 ^ j2 < 2 ^ L := Nat.pow_lt_pow_right (by omega) hj2
      have hne2 : 2 ^ j2 ≠ 2 ^ j1 := by
        intro heq
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · have := Nat.pow_lt_pow_right (a := 2) (by omega) h; omega
        · have := Nat.pow_lt_pow_right (a := 2) (by omega) h; omega
      exact walshChar_orth L (2 ^ j1) (2 ^ j2) h21 h22 (Ne.symm hne2))]
    exact walshChar_normSq L (2 ^ j1)
  rw [fSum_congr hinner, fSum_const]

/-- Theorem (Exact Rate-vs-Prefactor Separation for Extensive Magnetization):
    At constant source weight, E_free[M_L(X_0) M_L(X_N)] = L · (D/Z)^N for ALL L ≥ 1, N ≥ 0:
    the decay rate D/Z is completely independent of L, while the prefactor grows linearly as L. -/
theorem extensive_mag_corr_exact {p q : F} (hp : f0 <ᶠ p) (hq : f0 <ᶠ q)
    (L : Nat) (hL : 1 ≤ L) (N : Nat) :
    freeGibbsCorr L p q N (magVec L) = fNat L ⊠ fPow ((p ⊟ q) ⊘ (p ⊞ q)) N := by
  have hZpos : f0 <ᶠ p ⊞ q := add_pos hp hq
  have hZne : p ⊞ q ≠ f0 := Ne.symm hZpos.2
  have h2Lne : (fNat (2 ^ L) : F) ≠ f0 := Ne.symm (fNat_pos (Nat.pow_pos (by omega))).2
  have hZLNne : fPow (fPow (p ⊞ q) L) N ≠ f0 := Ne.symm (fPow_pos (fPow_pos hZpos L) N).2
  unfold freeGibbsCorr
  rw [free_partition_exact]
  have hnum : dot (2 ^ L) (magVec L) (matPowAct (2 ^ L) (decKer L p q) N (magVec L)) =
      fPow (fPow (p ⊞ q) (L - 1) ⊠ (p ⊟ q)) N ⊠ (fNat L ⊠ fNat (2 ^ L)) := by
    have h1 : dot (2 ^ L) (magVec L) (matPowAct (2 ^ L) (decKer L p q) N (magVec L)) =
        fPow (fPow (p ⊞ q) (L - 1) ⊠ (p ⊟ q)) N ⊠ normSq (2 ^ L) (magVec L) := by
      unfold normSq dot
      rw [← fSum_mul_left]
      exact fSum_congr (fun σ hσ => by
        rw [extensive_mag_pow_eigen L hL p q N σ hσ, ← mul_assoc,
            mul_comm (magVec L σ), mul_assoc])
    rw [h1, extensive_mag_normSq]
  rw [hnum]
  -- Show numerator = (L * (D/Z)^N) * (2^L * Z^{LN})
  have hident : fPow (fPow (p ⊞ q) (L - 1) ⊠ (p ⊟ q)) N ⊠ (fNat L ⊠ fNat (2 ^ L)) =
      (fNat L ⊠ fPow ((p ⊟ q) ⊘ (p ⊞ q)) N) ⊠ (fNat (2 ^ L) ⊠ fPow (fPow (p ⊞ q) L) N) := by
    have hbase : fPow (p ⊞ q) (L - 1) ⊠ (p ⊟ q) = ((p ⊟ q) ⊘ (p ⊞ q)) ⊠ fPow (p ⊞ q) L := by
      have hZL : fPow (p ⊞ q) L = fPow (p ⊞ q) (L - 1) ⊠ (p ⊞ q) := by
        have hLs : L = (L - 1) + 1 := by omega
        rw [hLs]; rfl
      rw [hZL, mul_comm (fPow (p ⊞ q) (L - 1)) (p ⊞ q), ← mul_assoc, div_mul_cancel hZne, mul_comm]
    rw [hbase, fPow_mul_base]
    let rN := fPow ((p ⊟ q) ⊘ (p ⊞ q)) N
    let zN := fPow (fPow (p ⊞ q) L) N
    let nL : F := fNat L
    let n2 : F := fNat (2 ^ L)
    show (rN ⊠ zN) ⊠ (nL ⊠ n2) = (nL ⊠ rN) ⊠ (n2 ⊠ zN)
    calc (rN ⊠ zN) ⊠ (nL ⊠ n2)
        = rN ⊠ (zN ⊠ (nL ⊠ n2)) := mul_assoc _ _ _
      _ = rN ⊠ ((nL ⊠ n2) ⊠ zN) := by rw [mul_comm zN (nL ⊠ n2)]
      _ = rN ⊠ (nL ⊠ (n2 ⊠ zN)) := by rw [mul_assoc nL n2 zN]
      _ = (rN ⊠ nL) ⊠ (n2 ⊠ zN) := (mul_assoc rN nL (n2 ⊠ zN)).symm
      _ = (nL ⊠ rN) ⊠ (n2 ⊠ zN) := by rw [mul_comm rN nL]
  rw [hident, mul_div_cancel (mul_ne_zero h2Lne hZLNne)]

/-- Corollary (Intensive Magnetization m_L = M_L / L):
    E_free[m_L(X_0) m_L(X_N)] = (1 / L) · (D/Z)^N for all L ≥ 1, N ≥ 0. -/
theorem intensive_mag_corr_exact {p q : F} (hp : f0 <ᶠ p) (hq : f0 <ᶠ q)
    (L : Nat) (hL : 1 ≤ L) (N : Nat) :
    freeGibbsCorr L p q N (fun σ => magVec L σ ⊘ fNat L) =
      fPow ((p ⊟ q) ⊘ (p ⊞ q)) N ⊘ fNat L := by
  have hLne : (fNat L : F) ≠ f0 := Ne.symm (fNat_pos hL).2
  have hscale : ∀ (c : F) (u : Nat → F),
      freeGibbsCorr L p q N (fun σ => c ⊠ u σ) = fSq c ⊠ freeGibbsCorr L p q N u := by
    intro c u
    unfold freeGibbsCorr
    have hpow : ∀ M σ, matPowAct (2 ^ L) (decKer L p q) M (fun τ => c ⊠ u τ) σ =
        c ⊠ matPowAct (2 ^ L) (decKer L p q) M u σ := by
      intro M; induction M with
      | zero => intro σ; rfl
      | succ m ih =>
        intro σ; simp only [matPowAct]; unfold matVec; rw [← fSum_mul_left]
        exact fSum_congr (fun τ _ => by rw [ih τ, ← mul_assoc, mul_comm (decKer L p q σ τ) c, mul_assoc])
    have hdot : dot (2 ^ L) (fun σ => c ⊠ u σ) (matPowAct (2 ^ L) (decKer L p q) N (fun σ => c ⊠ u σ)) =
        fSq c ⊠ dot (2 ^ L) u (matPowAct (2 ^ L) (decKer L p q) N u) := by
      unfold dot fSq
      rw [← fSum_mul_left]
      exact fSum_congr (fun σ _ => by
        rw [hpow N σ, mul_assoc, ← mul_assoc (u σ) c, mul_comm (u σ) c, mul_assoc c (u σ), ← mul_assoc])
    rw [hdot]
    show (fSq c ⊠ dot (2 ^ L) u (matPowAct (2 ^ L) (decKer L p q) N u)) ⊠ fInv (freePartition L p q N) =
      fSq c ⊠ (dot (2 ^ L) u (matPowAct (2 ^ L) (decKer L p q) N u) ⊠ fInv (freePartition L p q N))
    exact mul_assoc _ _ _
  have hrew : (fun σ => magVec L σ ⊘ fNat L) = (fun σ => (fInv (fNat L) : F) ⊠ magVec L σ) := by
    funext σ; show magVec L σ ⊠ fInv (fNat L) = fInv (fNat L) ⊠ magVec L σ; exact mul_comm _ _
  rw [hrew, hscale (fInv (fNat L)) (magVec L), extensive_mag_corr_exact hp hq L hL N]
  unfold fSq fDiv
  rw [← mul_assoc, mul_assoc (fInv (fNat L)) (fInv (fNat L)) (fNat L),
      inv_mul_cancel hLne, mul_one, mul_comm]

/-! ## 3. Exact Point-Mass Chi^2 Divergence & Two-Sided TV Cutoff Theorem -/

/-- Exact normalized N-step product distribution starting from state 0 (all spins +1):
    μ_{L,N}(τ) = ∏_{j=0}^{L-1} (1 + (-1)^{τ_j} r^N) / 2. -/
def stepDist : Nat → F → Nat → F
  | 0, _, _ => f1
  | L + 1, rN, τ =>
      ((if (τ / 2 ^ L) % 2 = 0 then f1 ⊞ rN else f1 ⊟ rN) ⊘ f2) ⊠
      stepDist L rN (τ % 2 ^ L)

theorem stepDist_sum_one (L : Nat) (rN : F) : fSum (2 ^ L) (stepDist L rN) = f1 := by
  induction L with
  | zero =>
    change fSum 1 (fun _ => f1) = f1
    rw [fSum_one]
  | succ k ih =>
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    rw [fSum_pow2_succ]
    have h1 : fSum (2 ^ k) (fun τ => stepDist (k + 1) rN τ) = ((f1 ⊞ rN) ⊘ f2) ⊠ f1 := by
      rw [fSum_congr (h := fun τ => ((f1 ⊞ rN) ⊘ f2) ⊠ stepDist k rN τ)
            (fun τ hτ => by simp [stepDist, Nat.div_eq_of_lt hτ, Nat.mod_eq_of_lt hτ]),
          fSum_mul_left, ih]
    have h2 : fSum (2 ^ k) (fun τ => stepDist (k + 1) rN (2 ^ k + τ)) = ((f1 ⊟ rN) ⊘ f2) ⊠ f1 := by
      rw [fSum_congr (h := fun τ => ((f1 ⊟ rN) ⊘ f2) ⊠ stepDist k rN τ)
            (fun τ hτ => by
        have hd : ((2 ^ k + τ) / 2 ^ k) % 2 = 1 := by rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hτ]
        have hm : (2 ^ k + τ) % 2 ^ k = τ := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hτ]
        simp [stepDist, hd, hm]), fSum_mul_left, ih]
    rw [h1, h2, mul_one, mul_one]
    unfold fDiv
    rw [← right_distrib]
    have hsum : (f1 ⊞ rN) ⊞ (f1 ⊟ rN) = f2 := by
      unfold f2
      show (f1 ⊞ rN) ⊞ (f1 ⊞ fNeg rN) = f1 ⊞ f1
      rw [add_assoc, ← add_assoc rN f1, add_comm rN f1, add_assoc f1, add_right_neg, add_zero]
    rw [hsum, mul_inv_cancel two_ne_zero]

theorem stepDist_nonneg (L : Nat) {rN : F} (hlo : fNeg f1 ≤ᶠ rN) (hhi : rN ≤ᶠ f1) (τ : Nat) :
    f0 ≤ᶠ stepDist L rN τ := by
  induction L generalizing τ with
  | zero => exact zero_le_one
  | succ k ih =>
    simp only [stepDist]
    apply mul_nonneg _ (ih _)
    apply div_nonneg _ zero_lt_two
    split
    · have h := add_le_add_left hlo f1
      rw [add_right_neg] at h; exact h
    · exact sub_nonneg_of_le hhi

/-- Exact sum of squares of the N-step distribution: ∑_τ μ_{L,N}(τ)² = ((1 + r^{2N})/2)^L. -/
theorem stepDist_sum_sq (L : Nat) (rN : F) :
    normSq (2 ^ L) (stepDist L rN) = fPow ((f1 ⊞ fSq rN) ⊘ f2) L := by
  induction L with
  | zero => unfold normSq dot stepDist; rw [fSum_one, one_mul]; rfl
  | succ k ih =>
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    unfold normSq dot
    rw [fSum_pow2_succ]
    have h1 : fSum (2 ^ k) (fun τ => stepDist (k + 1) rN τ ⊠ stepDist (k + 1) rN τ) =
        fSq ((f1 ⊞ rN) ⊘ f2) ⊠ normSq (2 ^ k) (stepDist k rN) := by
      unfold normSq dot
      rw [← fSum_mul_left]
      exact fSum_congr (fun τ hτ => by
        simp only [stepDist, Nat.div_eq_of_lt hτ, Nat.mod_eq_of_lt hτ, Nat.zero_mod, ↓reduceIte]
        exact fSq_mul _ _)
    have h2 : fSum (2 ^ k) (fun τ => stepDist (k + 1) rN (2 ^ k + τ) ⊠ stepDist (k + 1) rN (2 ^ k + τ)) =
        fSq ((f1 ⊟ rN) ⊘ f2) ⊠ normSq (2 ^ k) (stepDist k rN) := by
      unfold normSq dot
      rw [← fSum_mul_left]
      exact fSum_congr (fun τ hτ => by
        have hd : ((2 ^ k + τ) / 2 ^ k) % 2 = 1 := by rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hτ]
        have hm : (2 ^ k + τ) % 2 ^ k = τ := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hτ]
        simp only [stepDist, hd, hm, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
        exact fSq_mul _ _)
    rw [h1, h2, ← right_distrib, ih]
    have hsq_sum : fSq ((f1 ⊞ rN) ⊘ f2) ⊞ fSq ((f1 ⊟ rN) ⊘ f2) = (f1 ⊞ fSq rN) ⊘ f2 := by
      rw [fSq_div _ _ two_ne_zero, fSq_div _ _ two_ne_zero]
      unfold fDiv
      rw [← right_distrib]
      have hnum : fSq (f1 ⊞ rN) ⊞ fSq (f1 ⊟ rN) = f2 ⊠ (f1 ⊞ fSq rN) := by
        unfold fSq
        have hp : (f1 ⊞ rN) ⊠ (f1 ⊞ rN) = (f1 ⊞ rN ⊠ rN) ⊞ f2 ⊠ rN := by
          rw [left_distrib, right_distrib, right_distrib, one_mul, mul_one, one_mul]
          rw [add_assoc f1, ← add_assoc rN rN, add_comm (rN ⊞ rN), ← add_assoc]
          congr 1; unfold f2; rw [right_distrib, one_mul]
        have hm : (f1 ⊟ rN) ⊠ (f1 ⊟ rN) = (f1 ⊞ rN ⊠ rN) ⊟ f2 ⊠ rN := by
          rw [left_distrib_sub, right_distrib_sub, right_distrib_sub, one_mul, mul_one, one_mul]
          show (f1 ⊞ fNeg rN) ⊞ fNeg (rN ⊞ fNeg (rN ⊠ rN)) = (f1 ⊞ rN ⊠ rN) ⊞ fNeg (f2 ⊠ rN)
          rw [neg_add, neg_neg, add_assoc f1, ← add_assoc (fNeg rN) (fNeg rN),
              add_comm (fNeg rN ⊞ fNeg rN), ← add_assoc]
          congr 1; unfold f2; rw [right_distrib, one_mul]
          exact (neg_add rN rN).symm
        rw [hp, hm]
        show ((f1 ⊞ rN ⊠ rN) ⊞ f2 ⊠ rN) ⊞ ((f1 ⊞ rN ⊠ rN) ⊞ fNeg (f2 ⊠ rN)) = f2 ⊠ (f1 ⊞ rN ⊠ rN)
        rw [add_assoc, ← add_assoc (f2 ⊠ rN) (f1 ⊞ rN ⊠ rN), add_comm (f2 ⊠ rN) (f1 ⊞ rN ⊠ rN),
            add_assoc (f1 ⊞ rN ⊠ rN), add_right_neg, add_zero]
        unfold f2; rw [right_distrib, one_mul]
      rw [hnum]
      -- (2 * A) * inv(2 * 2) = A * inv 2
      have h4ne : fSq (f2 : F) ≠ f0 := mul_ne_zero two_ne_zero two_ne_zero
      have hcancel : (f2 ⊠ (f1 ⊞ fSq rN) ⊠ fInv (fSq f2)) ⊠ f2 = (f1 ⊞ fSq rN) := by
        calc (f2 ⊠ (f1 ⊞ fSq rN) ⊠ fInv (fSq f2)) ⊠ f2
            = (f1 ⊞ fSq rN) ⊠ ((f2 ⊠ f2) ⊠ fInv (fSq f2)) := by
              rw [mul_assoc (f2 ⊠ (f1 ⊞ fSq rN)), mul_comm (fInv (fSq f2)) f2,
                  ← mul_assoc (f2 ⊠ (f1 ⊞ fSq rN)), mul_comm f2 (f1 ⊞ fSq rN),
                  mul_assoc (f1 ⊞ fSq rN) f2 f2, mul_assoc (f1 ⊞ fSq rN)]
          _ = f1 ⊞ fSq rN := by
              have h4id : (f2 ⊠ f2) ⊠ fInv (fSq f2) = f1 := mul_inv_cancel h4ne
              rw [h4id, mul_one]
      have hfin := congrArg (fun x => x ⊠ fInv f2) hcancel
      rw [mul_assoc, mul_inv_cancel two_ne_zero, mul_one] at hfin
      exact hfin
    rw [hsq_sum, mul_comm]
    rfl

/-- Exact point-mass χ² divergence against the uniform stationary measure π_L(τ) = 2^{-L}. -/
def chi2Unif (L : Nat) (mu : Nat → F) : F :=
  fNat (2 ^ L) ⊠ normSq (2 ^ L) mu ⊟ f1

/-- Theorem (Exact Point-Mass Chi^2 Divergence Identity for ALL L ≥ 0, ALL N ≥ 0):
    χ²(P_L^N(0, ·) ‖ π_L) = (1 + r^{2N})^L - 1. -/
theorem point_mass_chi2_exact (L : Nat) (rN : F) :
    chi2Unif L (stepDist L rN) = fPow (f1 ⊞ fSq rN) L ⊟ f1 := by
  unfold chi2Unif
  rw [stepDist_sum_sq, fNat_pow, fNat_two, ← fPow_mul_base]
  have hmul : f2 ⊠ ((f1 ⊞ fSq rN) ⊘ f2) = f1 ⊞ fSq rN := by
    rw [mul_comm, div_mul_cancel two_ne_zero]
  rw [hmul]

/-- Theorem (Exact Chi^2 Lower Bound & Upper Cutoff Window):
    (1) For all L ≥ 0: χ²(L, N) ≥ L · r^{2N}.
    (2) Whenever Λ = L · r^{2N} < 1: χ²(L, N) ≤ Λ / (1 - Λ). -/
theorem chi2_two_sided_cutoff (L : Nat) (rN : F) :
    (fNat L ⊠ fSq rN ≤ᶠ chi2Unif L (stepDist L rN)) ∧
    (fNat L ⊠ fSq rN <ᶠ f1 →
      chi2Unif L (stepDist L rN) ≤ᶠ (fNat L ⊠ fSq rN) ⊘ (f1 ⊟ fNat L ⊠ fSq rN)) := by
  rw [point_mass_chi2_exact]
  refine And.intro ?_ ?_
  · have hb := bernoulli_one_add_ge (sq_nonneg rN) L
    have h2 := add_le_add_right hb (fNeg f1)
    rw [add_comm f1 (fNat L ⊠ fSq rN), add_assoc, add_right_neg, add_zero] at h2
    exact h2
  · intro hlt
    exact one_add_pow_sub_one_le (sq_nonneg rN) L hlt

/-- Exact identity relating χ²(μ ‖ π_L) to ∑ (μ(τ) - 2^{-L})² for any distribution ∑ μ = 1. -/
theorem chi2_eq_scaled_l2_sq (L : Nat) (mu : Nat → F) (hsum : fSum (2 ^ L) mu = f1) :
    fNat (2 ^ L) ⊠ fSum (2 ^ L) (fun τ => fSq (mu τ ⊟ fInv (fNat (2 ^ L)))) =
      chi2Unif L mu := by
  have h2Lpos : (f0 : F) <ᶠ fNat (2 ^ L) := fNat_pos (Nat.pow_pos (by omega))
  have h2Lne : (fNat (2 ^ L) : F) ≠ f0 := Ne.symm h2Lpos.2
  let c : F := fInv (fNat (2 ^ L))
  have hexp : ∀ τ, fSq (mu τ ⊟ c) = fSq (mu τ) ⊟ (f2 ⊠ c) ⊠ mu τ ⊞ fSq c := fun τ => by
    unfold fSq
    rw [left_distrib_sub, right_distrib_sub, right_distrib_sub, mul_comm c (mu τ)]
    show (mu τ ⊠ mu τ ⊞ fNeg (mu τ ⊠ c)) ⊞ fNeg (mu τ ⊠ c ⊞ fNeg (c ⊠ c)) =
      (mu τ ⊠ mu τ ⊞ fNeg ((f2 ⊠ c) ⊠ mu τ)) ⊞ c ⊠ c
    rw [neg_add, neg_neg, ← add_assoc, add_assoc (mu τ ⊠ mu τ)]
    congr 1; congr 1
    unfold f2; rw [right_distrib, one_mul, right_distrib, mul_comm c (mu τ), neg_add]
  rw [fSum_congr (fun τ _ => hexp τ), fSum_add, fSum_sub, fSum_mul_left, hsum, mul_one, fSum_const]
  rw [left_distrib, left_distrib_sub]
  have hmid : fNat (2 ^ L) ⊠ (f2 ⊠ c) = f2 := by
    rw [← mul_assoc, mul_comm (fNat (2 ^ L)) f2, mul_assoc, mul_inv_cancel h2Lne, mul_one]
  have hlast : fNat (2 ^ L) ⊠ (fNat (2 ^ L) ⊠ fSq c) = f1 := by
    unfold fSq
    rw [← mul_assoc (fNat (2 ^ L)) c c, mul_inv_cancel h2Lne, one_mul, mul_inv_cancel h2Lne]
  rw [hmid, hlast]
  unfold chi2Unif normSq dot
  show (fNat (2 ^ L) ⊠ fSum (2 ^ L) (fun τ => mu τ ⊠ mu τ) ⊞ fNeg f2) ⊞ f1 =
    fNat (2 ^ L) ⊠ fSum (2 ^ L) (fun τ => mu τ ⊠ mu τ) ⊞ fNeg f1
  rw [add_assoc]
  congr 1
  unfold f2; rw [neg_add, add_assoc, add_left_neg, add_zero]

/-- Theorem (Exact Cauchy-Schwarz TV-to-Chi^2 Bound):
    For any probability distribution μ on {0, ..., 2^L - 1} and any vector d with
    d(τ)² = (μ(τ) - 2^{-L})² (so d(τ) = |μ(τ) - 2^{-L}|), the total variation
    d_TV = (1/2) ∑ d(τ) satisfies 4 · d_TV² ≤ χ²(μ ‖ π_L). -/
theorem tv_sq_le_quarter_chi2 (L : Nat) (mu d : Nat → F) (hsum : fSum (2 ^ L) mu = f1)
    (hd : ∀ τ, τ < 2 ^ L → fSq (d τ) = fSq (mu τ ⊟ fInv (fNat (2 ^ L)))) :
    fSq (fSum (2 ^ L) d) ≤ᶠ chi2Unif L mu := by
  have hcs := cauchy_schwarz_sq (2 ^ L) (fun _ => f1) d
  have hdot : dot (2 ^ L) (fun _ => f1) d = fSum (2 ^ L) d := by
    unfold dot; exact fSum_congr (fun τ _ => one_mul _)
  have h1sq : normSq (2 ^ L) (fun _ => (f1 : F)) = fNat (2 ^ L) := by
    unfold normSq dot; rw [fSum_congr (fun _ _ => one_mul f1), fSum_const, mul_one]
  have hdsq : normSq (2 ^ L) d = fSum (2 ^ L) (fun τ => fSq (mu τ ⊟ fInv (fNat (2 ^ L)))) := by
    unfold normSq dot; exact fSum_congr hd
  rw [hdot, h1sq, hdsq, chi2_eq_scaled_l2_sq L mu hsum] at hcs
  exact hcs

/-- Exact Upper Cutoff Window for Total Variation:
    Whenever Λ = L · r^{2N} < 1, (2 · d_TV(L, N))² ≤ Λ / (1 - Λ). -/
theorem tv_upper_cutoff_window (L : Nat) (rN : F) (d : Nat → F)
    (hd : ∀ τ, τ < 2 ^ L → fSq (d τ) = fSq (stepDist L rN τ ⊟ fInv (fNat (2 ^ L))))
    (hlt : fNat L ⊠ fSq rN <ᶠ f1) :
    fSq (fSum (2 ^ L) d) ≤ᶠ (fNat L ⊠ fSq rN) ⊘ (f1 ⊟ fNat L ⊠ fSq rN) := by
  have h1 := tv_sq_le_quarter_chi2 L (stepDist L rN) d (stepDist_sum_one L rN) hd
  have h2 := (chi2_two_sided_cutoff L rN).2 hlt
  exact le_trans h1 h2

/-! ## 4. Magnetization Moments under μ_{L,N} & Non-Asymptotic Chebyshev TV Lower Bound -/

/-- Exact expectation of siteSpin j under stepDist L rN is rN (for all j < L). -/
theorem stepDist_siteSpin_mean :
    ∀ L j, j < L → ∀ rN : F, fSum (2 ^ L) (fun τ => stepDist L rN τ ⊠ siteSpin L j τ) = rN
  | 0, _, hj, _ => by omega
  | k + 1, j, hj, rN => by
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    rw [fSum_pow2_succ]
    by_cases heq : j = k
    · subst heq
      have h1 : fSum (2 ^ j) (fun τ => stepDist (j + 1) rN τ ⊠ siteSpin (j + 1) j τ) =
          (f1 ⊞ rN) ⊘ f2 := by
        rw [fSum_congr (h := fun τ => ((f1 ⊞ rN) ⊘ f2) ⊠ stepDist j rN τ) (fun τ hτ => by
              unfold siteSpin
              have hdiv0 : (τ / 2 ^ j) % 2 = 0 := by rw [Nat.div_eq_of_lt hτ]
              have hmod : τ % 2 ^ j = τ := Nat.mod_eq_of_lt hτ
              have hw0 : ∀ m x, (walshChar m 0 x : F) = f1 := by
                intro m; induction m with
                | zero => intro _; rfl
                | succ r ih => intro x; simp [walshChar, ih, one_mul]
              simp only [stepDist, walshChar, hdiv0, hmod, Nat.div_self hpos, Nat.mod_self,
                         ↓reduceIte, show (0 : Nat) ≠ 1 by omega, and_false, hw0, mul_one]),
            fSum_mul_left, stepDist_sum_one, mul_one]
      have h2 : fSum (2 ^ j) (fun τ => stepDist (j + 1) rN (2 ^ j + τ) ⊠ siteSpin (j + 1) j (2 ^ j + τ)) =
          fNeg ((f1 ⊟ rN) ⊘ f2) := by
        rw [fSum_congr (h := fun τ => fNeg ((f1 ⊟ rN) ⊘ f2) ⊠ stepDist j rN τ) (fun τ hτ => by
              unfold siteSpin
              have hd : ((2 ^ j + τ) / 2 ^ j) % 2 = 1 := by rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hτ]
              have hm : (2 ^ j + τ) % 2 ^ j = τ := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hτ]
              have hw0 : ∀ m x, (walshChar m 0 x : F) = f1 := by
                intro m; induction m with
                | zero => intro _; rfl
                | succ r ih => intro x; simp [walshChar, ih, one_mul]
              simp only [stepDist, walshChar, hd, hm, Nat.div_self hpos, Nat.mod_self,
                         ↓reduceIte, show (1 : Nat) ≠ 0 by omega, and_self, hw0, mul_one, mul_neg]
              rw [← neg_mul]),
            fSum_mul_left, stepDist_sum_one, mul_one]
      rw [h1, h2]
      unfold fDiv
      rw [← neg_mul, ← right_distrib]
      have hdiff : (f1 ⊞ rN) ⊞ fNeg (f1 ⊟ rN) = f2 ⊠ rN := by
        show (f1 ⊞ rN) ⊞ fNeg (f1 ⊞ fNeg rN) = f2 ⊠ rN
        rw [neg_add, neg_neg, add_assoc f1 rN, ← add_assoc rN (fNeg f1) rN, add_comm rN (fNeg f1),
            add_assoc (fNeg f1) rN rN, ← add_assoc f1 (fNeg f1), add_right_neg, zero_add]
        unfold f2; rw [right_distrib, one_mul]
      rw [hdiff, mul_assoc, mul_comm rN (fInv f2), ← mul_assoc, mul_inv_cancel two_ne_zero, one_mul]
    · have hlt : j < k := by omega
      have hpowlt : 2 ^ j < 2 ^ k := Nat.pow_lt_pow_right (by omega) hlt
      have h1 : fSum (2 ^ k) (fun τ => stepDist (k + 1) rN τ ⊠ siteSpin (k + 1) j τ) =
          ((f1 ⊞ rN) ⊘ f2) ⊠ rN := by
        rw [fSum_congr (h := fun τ => ((f1 ⊞ rN) ⊘ f2) ⊠ (stepDist k rN τ ⊠ siteSpin k j τ)) (fun τ hτ => by
              unfold siteSpin
              simp only [stepDist, walshChar, Nat.div_eq_of_lt hτ, Nat.mod_eq_of_lt hτ,
                         Nat.div_eq_of_lt hpowlt, Nat.mod_eq_of_lt hpowlt,
                         Nat.zero_mod, ↓reduceIte, show (0 : Nat) ≠ 1 by omega, and_false, one_mul]
              rw [mul_assoc]),
            fSum_mul_left, stepDist_siteSpin_mean k j hlt rN]
      have h2 : fSum (2 ^ k) (fun τ => stepDist (k + 1) rN (2 ^ k + τ) ⊠ siteSpin (k + 1) j (2 ^ k + τ)) =
          ((f1 ⊟ rN) ⊘ f2) ⊠ rN := by
        rw [fSum_congr (h := fun τ => ((f1 ⊟ rN) ⊘ f2) ⊠ (stepDist k rN τ ⊠ siteSpin k j τ)) (fun τ hτ => by
              unfold siteSpin
              have hd : ((2 ^ k + τ) / 2 ^ k) % 2 = 1 := by rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hτ]
              have hm : (2 ^ k + τ) % 2 ^ k = τ := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hτ]
              simp only [stepDist, walshChar, hd, hm, Nat.div_eq_of_lt hpowlt, Nat.mod_eq_of_lt hpowlt,
                         Nat.zero_mod, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (0 : Nat) ≠ 1 by omega,
                         false_and, one_mul]
              rw [mul_assoc]),
            fSum_mul_left, stepDist_siteSpin_mean k j hlt rN]
      rw [h1, h2, ← right_distrib]
      have hsum1 : (f1 ⊞ rN) ⊘ f2 ⊞ (f1 ⊟ rN) ⊘ f2 = f1 := by
        unfold fDiv; rw [← right_distrib]
        have h : (f1 ⊞ rN) ⊞ (f1 ⊟ rN) = f2 := by
          unfold f2; show (f1 ⊞ rN) ⊞ (f1 ⊞ fNeg rN) = f1 ⊞ f1
          rw [add_assoc, ← add_assoc rN f1, add_comm rN f1, add_assoc f1, add_right_neg, add_zero]
        rw [h, mul_inv_cancel two_ne_zero]
      rw [hsum1, one_mul]

/-- Exact independence of distinct spins under stepDist: E[s_{j1} s_{j2}] = rN² for j1 ≠ j2. -/
theorem stepDist_siteSpin_pair :
    ∀ L j1 j2, j1 < L → j2 < L → j1 ≠ j2 → ∀ rN : F,
      fSum (2 ^ L) (fun τ => stepDist L rN τ ⊠ (siteSpin L j1 τ ⊠ siteSpin L j2 τ)) = fSq rN
  | 0, _, _, h1, _, _, _ => by omega
  | k + 1, j1, j2, h1, h2, hne, rN => by
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have hw0 : ∀ m x, (walshChar m 0 x : F) = f1 := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ r ih => intro x; simp [walshChar, ih, one_mul]
    rw [fSum_pow2_succ]
    by_cases hj1 : j1 = k
    · subst hj1
      have hlt2 : j2 < j1 := by omega
      have hpow2 : 2 ^ j2 < 2 ^ j1 := Nat.pow_lt_pow_right (by omega) hlt2
      have hlow : fSum (2 ^ j1) (fun τ => stepDist (j1 + 1) rN τ ⊠
          (siteSpin (j1 + 1) j1 τ ⊠ siteSpin (j1 + 1) j2 τ)) = ((f1 ⊞ rN) ⊘ f2) ⊠ rN := by
        rw [fSum_congr (h := fun τ => ((f1 ⊞ rN) ⊘ f2) ⊠ (stepDist j1 rN τ ⊠ siteSpin j1 j2 τ)) (fun τ hτ => by
              unfold siteSpin
              simp only [stepDist, walshChar, Nat.div_eq_of_lt hτ, Nat.mod_eq_of_lt hτ,
                         Nat.div_self hpos, Nat.mod_self, Nat.div_eq_of_lt hpow2, Nat.mod_eq_of_lt hpow2,
                         Nat.zero_mod, ↓reduceIte, show (0 : Nat) ≠ 1 by omega, and_false,
                         one_mul, hw0]
              rw [mul_assoc]),
            fSum_mul_left, stepDist_siteSpin_mean j1 j2 hlt2 rN]
      have hhigh : fSum (2 ^ j1) (fun τ => stepDist (j1 + 1) rN (2 ^ j1 + τ) ⊠
          (siteSpin (j1 + 1) j1 (2 ^ j1 + τ) ⊠ siteSpin (j1 + 1) j2 (2 ^ j1 + τ))) =
          fNeg ((f1 ⊟ rN) ⊘ f2) ⊠ rN := by
        rw [fSum_congr (h := fun τ => fNeg ((f1 ⊟ rN) ⊘ f2) ⊠ (stepDist j1 rN τ ⊠ siteSpin j1 j2 τ)) (fun τ hτ => by
              unfold siteSpin
              have hd : ((2 ^ j1 + τ) / 2 ^ j1) % 2 = 1 := by rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hτ]
              have hm : (2 ^ j1 + τ) % 2 ^ j1 = τ := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hτ]
              simp only [stepDist, walshChar, hd, hm, Nat.div_self hpos, Nat.mod_self,
                         Nat.div_eq_of_lt hpow2, Nat.mod_eq_of_lt hpow2, Nat.zero_mod, ↓reduceIte,
                         show (1 : Nat) ≠ 0 by omega, show (0 : Nat) ≠ 1 by omega, and_self, false_and,
                         one_mul, hw0, mul_one, neg_mul]
              rw [mul_neg, mul_assoc, ← neg_mul]),
            fSum_mul_left, stepDist_siteSpin_mean j1 j2 hlt2 rN]
      rw [hlow, hhigh, ← right_distrib]
      have hdiff : (f1 ⊞ rN) ⊘ f2 ⊞ fNeg ((f1 ⊟ rN) ⊘ f2) = rN := by
        unfold fDiv; rw [← neg_mul, ← right_distrib]
        have h : (f1 ⊞ rN) ⊞ fNeg (f1 ⊟ rN) = f2 ⊠ rN := by
          show (f1 ⊞ rN) ⊞ fNeg (f1 ⊞ fNeg rN) = f2 ⊠ rN
          rw [neg_add, neg_neg, add_assoc f1 rN, ← add_assoc rN (fNeg f1) rN, add_comm rN (fNeg f1),
              add_assoc (fNeg f1) rN rN, ← add_assoc f1 (fNeg f1), add_right_neg, zero_add]
          unfold f2; rw [right_distrib, one_mul]
        rw [h, mul_assoc, mul_comm rN (fInv f2), ← mul_assoc, mul_inv_cancel two_ne_zero, one_mul]
      rw [hdiff]; rfl
    · by_cases hj2 : j2 = k
      · subst hj2
        have hlt1 : j1 < j2 := by omega
        have hpow1 : 2 ^ j1 < 2 ^ j2 := Nat.pow_lt_pow_right (by omega) hlt1
        have hlow : fSum (2 ^ j2) (fun τ => stepDist (j2 + 1) rN τ ⊠
            (siteSpin (j2 + 1) j1 τ ⊠ siteSpin (j2 + 1) j2 τ)) = ((f1 ⊞ rN) ⊘ f2) ⊠ rN := by
          rw [fSum_congr (h := fun τ => ((f1 ⊞ rN) ⊘ f2) ⊠ (stepDist j2 rN τ ⊠ siteSpin j2 j1 τ)) (fun τ hτ => by
                unfold siteSpin
                simp only [stepDist, walshChar, Nat.div_eq_of_lt hτ, Nat.mod_eq_of_lt hτ,
                           Nat.div_self hpos, Nat.mod_self, Nat.div_eq_of_lt hpow1, Nat.mod_eq_of_lt hpow1,
                           Nat.zero_mod, ↓reduceIte, show (0 : Nat) ≠ 1 by omega, and_false,
                           one_mul, mul_one, hw0]
                rw [mul_assoc]),
              fSum_mul_left, stepDist_siteSpin_mean j2 j1 hlt1 rN]
        have hhigh : fSum (2 ^ j2) (fun τ => stepDist (j2 + 1) rN (2 ^ j2 + τ) ⊠
            (siteSpin (j2 + 1) j1 (2 ^ j2 + τ) ⊠ siteSpin (j2 + 1) j2 (2 ^ j2 + τ))) =
            fNeg ((f1 ⊟ rN) ⊘ f2) ⊠ rN := by
          rw [fSum_congr (h := fun τ => fNeg ((f1 ⊟ rN) ⊘ f2) ⊠ (stepDist j2 rN τ ⊠ siteSpin j2 j1 τ)) (fun τ hτ => by
                unfold siteSpin
                have hd : ((2 ^ j2 + τ) / 2 ^ j2) % 2 = 1 := by rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hτ]
                have hm : (2 ^ j2 + τ) % 2 ^ j2 = τ := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hτ]
                simp only [stepDist, walshChar, hd, hm, Nat.div_self hpos, Nat.mod_self,
                           Nat.div_eq_of_lt hpow1, Nat.mod_eq_of_lt hpow1, Nat.zero_mod, ↓reduceIte,
                           show (1 : Nat) ≠ 0 by omega, show (0 : Nat) ≠ 1 by omega, and_self, false_and,
                           one_mul, hw0, mul_one, mul_neg]
                rw [mul_assoc, ← neg_mul]),
              fSum_mul_left, stepDist_siteSpin_mean j2 j1 hlt1 rN]
        rw [hlow, hhigh, ← right_distrib]
        have hdiff : (f1 ⊞ rN) ⊘ f2 ⊞ fNeg ((f1 ⊟ rN) ⊘ f2) = rN := by
          unfold fDiv; rw [← neg_mul, ← right_distrib]
          have h : (f1 ⊞ rN) ⊞ fNeg (f1 ⊟ rN) = f2 ⊠ rN := by
            show (f1 ⊞ rN) ⊞ fNeg (f1 ⊞ fNeg rN) = f2 ⊠ rN
            rw [neg_add, neg_neg, add_assoc f1 rN, ← add_assoc rN (fNeg f1) rN, add_comm rN (fNeg f1),
                add_assoc (fNeg f1) rN rN, ← add_assoc f1 (fNeg f1), add_right_neg, zero_add]
            unfold f2; rw [right_distrib, one_mul]
          rw [h, mul_assoc, mul_comm rN (fInv f2), ← mul_assoc, mul_inv_cancel two_ne_zero, one_mul]
        rw [hdiff]; rfl
      · have hlt1 : j1 < k := by omega
        have hlt2 : j2 < k := by omega
        have hpow1 : 2 ^ j1 < 2 ^ k := Nat.pow_lt_pow_right (by omega) hlt1
        have hpow2 : 2 ^ j2 < 2 ^ k := Nat.pow_lt_pow_right (by omega) hlt2
        have hlow : fSum (2 ^ k) (fun τ => stepDist (k + 1) rN τ ⊠
            (siteSpin (k + 1) j1 τ ⊠ siteSpin (k + 1) j2 τ)) = ((f1 ⊞ rN) ⊘ f2) ⊠ fSq rN := by
          rw [fSum_congr (h := fun τ => ((f1 ⊞ rN) ⊘ f2) ⊠ (stepDist k rN τ ⊠ (siteSpin k j1 τ ⊠ siteSpin k j2 τ))) (fun τ hτ => by
                unfold siteSpin
                simp only [stepDist, walshChar, Nat.div_eq_of_lt hτ, Nat.mod_eq_of_lt hτ,
                           Nat.div_eq_of_lt hpow1, Nat.mod_eq_of_lt hpow1,
                           Nat.div_eq_of_lt hpow2, Nat.mod_eq_of_lt hpow2,
                           Nat.zero_mod, ↓reduceIte, show (0 : Nat) ≠ 1 by omega, and_false, one_mul]
                rw [mul_assoc]),
              fSum_mul_left, stepDist_siteSpin_pair k j1 j2 hlt1 hlt2 hne rN]
        have hhigh : fSum (2 ^ k) (fun τ => stepDist (k + 1) rN (2 ^ k + τ) ⊠
            (siteSpin (k + 1) j1 (2 ^ k + τ) ⊠ siteSpin (k + 1) j2 (2 ^ k + τ))) =
            ((f1 ⊟ rN) ⊘ f2) ⊠ fSq rN := by
          rw [fSum_congr (h := fun τ => ((f1 ⊟ rN) ⊘ f2) ⊠ (stepDist k rN τ ⊠ (siteSpin k j1 τ ⊠ siteSpin k j2 τ))) (fun τ hτ => by
                unfold siteSpin
                have hd : ((2 ^ k + τ) / 2 ^ k) % 2 = 1 := by rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hτ]
                have hm : (2 ^ k + τ) % 2 ^ k = τ := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hτ]
                simp only [stepDist, walshChar, hd, hm, Nat.div_eq_of_lt hpow1, Nat.mod_eq_of_lt hpow1,
                           Nat.div_eq_of_lt hpow2, Nat.mod_eq_of_lt hpow2, Nat.zero_mod, ↓reduceIte,
                           show (1 : Nat) ≠ 0 by omega, show (0 : Nat) ≠ 1 by omega, false_and, one_mul]
                rw [mul_assoc]),
              fSum_mul_left, stepDist_siteSpin_pair k j1 j2 hlt1 hlt2 hne rN]
        rw [hlow, hhigh, ← right_distrib]
        have hsum1 : (f1 ⊞ rN) ⊘ f2 ⊞ (f1 ⊟ rN) ⊘ f2 = f1 := by
          unfold fDiv; rw [← right_distrib]
          have h : (f1 ⊞ rN) ⊞ (f1 ⊟ rN) = f2 := by
            unfold f2; show (f1 ⊞ rN) ⊞ (f1 ⊞ fNeg rN) = f1 ⊞ f1
            rw [add_assoc, ← add_assoc rN f1, add_comm rN f1, add_assoc f1, add_right_neg, add_zero]
          rw [h, mul_inv_cancel two_ne_zero]
        rw [hsum1, one_mul]

/-- Exact mean of magnetization under μ_{L,N}: E_{μ_N}[M_L] = L · r^N. -/
theorem mag_mean_under_step (L : Nat) (rN : F) :
    fSum (2 ^ L) (fun τ => stepDist L rN τ ⊠ magVec L τ) = fNat L ⊠ rN := by
  unfold magVec
  rw [fSum_congr (fun τ _ => (fSum_mul_left L _ _).symm), fSum_swap]
  rw [fSum_congr (h := fun _ => rN) (fun j hj => stepDist_siteSpin_mean L j hj rN), fSum_const]

/-- Exact variance of magnetization under μ_{L,N}: Var_{μ_N}(M_L) = L (1 - r^{2N}). -/
theorem mag_var_under_step (L : Nat) (rN : F) :
    fSum (2 ^ L) (fun τ => stepDist L rN τ ⊠ fSq (magVec L τ ⊟ fNat L ⊠ rN)) =
      fNat L ⊠ (f1 ⊟ fSq rN) := by
  -- First compute E[M_L^2] = L + L(L-1) rN^2 = L(1 - rN^2) + (L rN)^2
  have hM2 : fSum (2 ^ L) (fun τ => stepDist L rN τ ⊠ fSq (magVec L τ)) =
      fNat L ⊠ (f1 ⊟ fSq rN) ⊞ fSq (fNat L ⊠ rN) := by
    unfold magVec fSq
    have hexp : fSum (2 ^ L) (fun τ => stepDist L rN τ ⊠
        (fSum L (fun j1 => siteSpin L j1 τ) ⊠ fSum L (fun j2 => siteSpin L j2 τ))) =
        fSum L (fun j1 => fSum L (fun j2 =>
          fSum (2 ^ L) (fun τ => stepDist L rN τ ⊠ (siteSpin L j1 τ ⊠ siteSpin L j2 τ)))) := by
      calc fSum (2 ^ L) (fun τ => stepDist L rN τ ⊠
            (fSum L (fun j1 => siteSpin L j1 τ) ⊠ fSum L (fun j2 => siteSpin L j2 τ)))
          = fSum (2 ^ L) (fun τ => fSum L (fun j1 => stepDist L rN τ ⊠
              (siteSpin L j1 τ ⊠ fSum L (fun j2 => siteSpin L j2 τ)))) :=
            fSum_congr (fun τ _ => by
              rw [← fSum_mul_right, ← fSum_mul_left])
        _ = fSum L (fun j1 => fSum (2 ^ L) (fun τ => stepDist L rN τ ⊠
              (siteSpin L j1 τ ⊠ fSum L (fun j2 => siteSpin L j2 τ)))) := fSum_swap (2 ^ L) L _
        _ = fSum L (fun j1 => fSum (2 ^ L) (fun τ => fSum L (fun j2 =>
              stepDist L rN τ ⊠ (siteSpin L j1 τ ⊠ siteSpin L j2 τ)))) :=
            fSum_congr (fun j1 _ => fSum_congr (fun τ _ => by
              rw [← fSum_mul_left, ← fSum_mul_left]))
        _ = _ := fSum_congr (fun j1 _ => fSum_swap (2 ^ L) L _)
    rw [hexp]
    -- Each inner sum over j2 equals (1 - rN^2) + L * rN^2
    have hrow : ∀ j1, j1 < L →
        fSum L (fun j2 => fSum (2 ^ L) (fun τ => stepDist L rN τ ⊠ (siteSpin L j1 τ ⊠ siteSpin L j2 τ))) =
        (f1 ⊟ rN ⊠ rN) ⊞ fNat L ⊠ (rN ⊠ rN) := by
      intro j1 hj1
      have hterm : ∀ j2, j2 < L →
          fSum (2 ^ L) (fun τ => stepDist L rN τ ⊠ (siteSpin L j1 τ ⊠ siteSpin L j2 τ)) =
          (if j2 = j1 then f1 ⊟ rN ⊠ rN else f0) ⊞ rN ⊠ rN := by
        intro j2 hj2
        by_cases heq : j2 = j1
        · subst heq
          simp only [↓reduceIte, sub_add_cancel]
          rw [fSum_congr (h := stepDist L rN) (fun τ _ => by
                have hsq1 : (siteSpin L j2 τ : F) ⊠ siteSpin L j2 τ = f1 := walshChar_sq L (2 ^ j2) τ
                rw [hsq1, mul_one]), stepDist_sum_one]
        · simp only [heq, ↓reduceIte, zero_add]
          exact stepDist_siteSpin_pair L j1 j2 hj1 hj2 (Ne.symm heq) rN
      rw [fSum_congr hterm, fSum_add, fSum_const]
      congr 1
      -- Sum of indicator at j1 equals f1 - rN^2
      have hind : ∀ (n k : Nat) (c : F), k < n →
          fSum n (fun i => if i = k then c else f0) = c := by
        intro n
        induction n with
        | zero => intro k _ hk; omega
        | succ m ih =>
          intro k c hk
          simp only [fSum]
          by_cases heq : k = m
          · subst heq
            rw [ite_eq_left_iff.mpr (fun h => absurd rfl h),
                fSum_congr (h := fun _ => (f0 : F)) (fun i hi => ite_eq_right_iff.mpr (fun h => by omega)),
                fSum_zero, zero_add]
          · rw [ite_eq_right_iff.mpr (fun (h : m = k) => False.elim (heq h.symm)), add_zero]
            exact ih k c (by omega)
      exact hind L j1 (f1 ⊟ rN ⊠ rN) hj1
    rw [fSum_congr hrow, fSum_const, left_distrib]
    congr 1
    rw [← mul_assoc, mul_assoc (fNat L) (fNat L) (rN ⊠ rN)]
    rw [mul_assoc (fNat L) rN (fNat L ⊠ rN), ← mul_assoc rN (fNat L) rN,
        mul_comm rN (fNat L), mul_assoc (fNat L) rN rN, ← mul_assoc]
  -- Now expand E[(M - μ)^2] = E[M^2] - 2 μ E[M] + μ^2 = L(1 - rN^2)
  let mu : F := fNat L ⊠ rN
  have hexp : ∀ τ, stepDist L rN τ ⊠ fSq (magVec L τ ⊟ mu) =
      stepDist L rN τ ⊠ fSq (magVec L τ) ⊟
      (f2 ⊠ mu) ⊠ (stepDist L rN τ ⊠ magVec L τ) ⊞
      stepDist L rN τ ⊠ fSq mu := fun τ => by
    have hsq : fSq (magVec L τ ⊟ mu) = fSq (magVec L τ) ⊟ (f2 ⊠ mu) ⊠ magVec L τ ⊞ fSq mu := by
      unfold fSq
      rw [left_distrib_sub, right_distrib_sub, right_distrib_sub, mul_comm mu (magVec L τ)]
      show (magVec L τ ⊠ magVec L τ ⊞ fNeg (magVec L τ ⊠ mu)) ⊞
           fNeg (magVec L τ ⊠ mu ⊞ fNeg (mu ⊠ mu)) =
           (magVec L τ ⊠ magVec L τ ⊞ fNeg ((f2 ⊠ mu) ⊠ magVec L τ)) ⊞ mu ⊠ mu
      rw [neg_add, neg_neg, ← add_assoc, add_assoc (magVec L τ ⊠ magVec L τ)]
      congr 1; congr 1
      unfold f2; rw [right_distrib, one_mul, right_distrib, mul_comm mu (magVec L τ), neg_add]
    rw [hsq, left_distrib, left_distrib_sub]
    congr 1; congr 1
    rw [← mul_assoc, mul_comm (stepDist L rN τ) (f2 ⊠ mu), mul_assoc]
  rw [fSum_congr (fun τ _ => hexp τ), fSum_add, fSum_sub, fSum_mul_left, fSum_mul_right,
      hM2, mag_mean_under_step, stepDist_sum_one, one_mul]
  -- (L(1-rN^2) + mu^2) - 2 mu^2 + mu^2 = L(1-rN^2)
  have h2mu : (f2 ⊠ mu) ⊠ mu = fSq mu ⊞ fSq mu := by
    unfold f2 fSq; rw [right_distrib, one_mul, right_distrib]
  rw [h2mu]
  show ((fNat L ⊠ (f1 ⊟ fSq rN) ⊞ fSq mu) ⊞ fNeg (fSq mu ⊞ fSq mu)) ⊞ fSq mu =
    fNat L ⊠ (f1 ⊟ fSq rN)
  rw [neg_add, add_assoc (fNat L ⊠ (f1 ⊟ fSq rN)), ← add_assoc (fSq mu) (fNeg (fSq mu)),
      add_right_neg, zero_add, add_assoc, add_left_neg, add_zero]

/-- Theorem (Non-Asymptotic Chebyshev Total-Variation Cutoff Lower Bound):
    For any L ≥ 1, rN ∈ [0, 1] with Λ = L · rN² > 0, let E(τ) ∈ {0, 1} be the indicator
    of the event {M_L(τ) ≥ (1/2) L rN}, i.e. E(τ) = 1 whenever M_L(τ) ≥ (1/2) L rN
    and E(τ) = 0 otherwise. Then the distinguishing gap μ_N(E) - π_L(E) satisfies
      μ_N(E) - π_L(E) ≥ 1 - (8 - 4 rN²) / (L · rN²),
    establishing d_TV(L, N) ≥ 1 - 8 / Λ with ZERO asymptotics or transcendental functions. -/
theorem tv_lower_chebyshev_cutoff {L : Nat} {rN : F} (hL : 1 ≤ L)
    (hr0 : f0 ≤ᶠ rN) (hr1 : rN ≤ᶠ f1) (hLam_pos : f0 <ᶠ fNat L ⊠ fSq rN)
    (indE : Nat → F)
    (hE_01 : ∀ τ, τ < 2 ^ L → indE τ = f0 ∨ indE τ = f1)
    (hE_on : ∀ τ, τ < 2 ^ L → indE τ = f1 → (fNat L ⊠ rN) ⊘ f2 ≤ᶠ magVec L τ)
    (hE_off : ∀ τ, τ < 2 ^ L → indE τ = f0 → magVec L τ ≤ᶠ (fNat L ⊠ rN) ⊘ f2) :
    f1 ⊟ (f8 ⊟ f4 ⊠ fSq rN) ⊘ (fNat L ⊠ fSq rN) ≤ᶠ
      fSum (2 ^ L) (fun τ => stepDist L rN τ ⊠ indE τ) ⊟
      fSum (2 ^ L) (fun τ => fInv (fNat (2 ^ L)) ⊠ indE τ) := by
  let halfMu : F := (fNat L ⊠ rN) ⊘ f2
  have hmu_nn : f0 ≤ᶠ fNat L ⊠ rN := mul_nonneg (fNat_nonneg L) hr0
  have hhalf_nn : f0 ≤ᶠ halfMu := div_nonneg hmu_nn zero_lt_two
  have hhalf_sq : fSq halfMu = fNat L ⊠ (fNat L ⊠ fSq rN) ⊘ f4 := by
    unfold halfMu
    rw [fSq_div _ _ two_ne_zero, fSq_mul]
    congr 1
    unfold fSq; rw [mul_assoc]
  have h2Lpos : (f0 : F) <ᶠ fNat (2 ^ L) := fNat_pos (Nat.pow_pos (by omega))
  have h2Lne : (fNat (2 ^ L) : F) ≠ f0 := Ne.symm h2Lpos.2
  have h4pos : (f0 : F) <ᶠ f4 := mul_pos (zero_lt_two (F := F)) (zero_lt_two (F := F))
  have h4ne : (f4 : F) ≠ f0 := Ne.symm h4pos.2
  have hLpos : (f0 : F) <ᶠ fNat L := fNat_pos hL
  have hLne : (fNat L : F) ≠ f0 := Ne.symm hLpos.2
  have hLam_ne : fNat L ⊠ fSq rN ≠ f0 := Ne.symm hLam_pos.2
  have hhalf_sq_pos : f0 <ᶠ fSq halfMu := by
    rw [hhalf_sq]; exact div_pos (mul_pos hLpos hLam_pos) h4pos
  -- Bound 1: π_L(E) ≤ 4 / (L rN²) via Markov on M_L²
  have hpi_E : fSum (2 ^ L) (fun τ => fInv (fNat (2 ^ L)) ⊠ indE τ) ≤ᶠ
      f4 ⊘ (fNat L ⊠ fSq rN) := by
    have hpt : ∀ τ, τ < 2 ^ L →
        fSq halfMu ⊠ (fInv (fNat (2 ^ L)) ⊠ indE τ) ≤ᶠ fInv (fNat (2 ^ L)) ⊠ fSq (magVec L τ) := by
      intro τ hτ
      rcases hE_01 τ hτ with h0 | h1
      · rw [h0, mul_zero, mul_zero]
        exact mul_nonneg (inv_pos h2Lpos).1 (sq_nonneg _)
      · rw [h1, mul_one, mul_comm (fSq halfMu)]
        exact mul_le_mul_of_nonneg_left (fSq_le_fSq hhalf_nn (hE_on τ hτ h1)) (inv_pos h2Lpos).1
    have hsum := fSum_le_fSum hpt
    rw [fSum_mul_left, fSum_mul_left] at hsum
    have hM2_unif : fSum (2 ^ L) (fun τ => fInv (fNat (2 ^ L)) ⊠ fSq (magVec L τ)) = (fNat L : F) := by
      rw [fSum_mul_left]
      have hns : fSum (2 ^ L) (fun τ => fSq (magVec L τ)) = (fNat L : F) ⊠ fNat (2 ^ L) :=
        extensive_mag_normSq L
      rw [hns, mul_comm (fNat L : F), ← mul_assoc, inv_mul_cancel h2Lne, one_mul]
    rw [hM2_unif, ← fSum_mul_left] at hsum
    have hdiv := (le_div_iff hhalf_sq_pos).mpr (by rw [mul_comm]; exact hsum)
    have hrhs_eq : fNat L ⊘ fSq halfMu = f4 ⊘ (fNat L ⊠ fSq rN) := by
      rw [hhalf_sq]
      have hmul : (f4 ⊘ (fNat L ⊠ fSq rN)) ⊠ (fNat L ⊠ (fNat L ⊠ fSq rN) ⊘ f4) = fNat L := by
        let Lam := fNat L ⊠ fSq rN
        show (f4 ⊘ Lam) ⊠ ((fNat L ⊠ Lam) ⊘ f4) = fNat L
        calc (f4 ⊘ Lam) ⊠ ((fNat L ⊠ Lam) ⊘ f4)
            = ((f4 ⊘ Lam) ⊠ (fNat L ⊠ Lam)) ⊠ fInv f4 := (mul_assoc _ _ _).symm
          _ = (((f4 ⊘ Lam) ⊠ Lam) ⊠ fNat L) ⊠ fInv f4 := by
              rw [mul_comm (fNat L) Lam, ← mul_assoc (f4 ⊘ Lam) Lam (fNat L)]
          _ = (f4 ⊠ fNat L) ⊠ fInv f4 := by rw [div_mul_cancel hLam_ne]
          _ = fNat L ⊠ (f4 ⊠ fInv f4) := by rw [mul_comm f4 (fNat L), mul_assoc]
          _ = fNat L := by rw [mul_inv_cancel h4ne, mul_one]
      have hsq_ne : fNat L ⊠ (fNat L ⊠ fSq rN) ⊘ f4 ≠ f0 := Ne.symm (div_pos (mul_pos hLpos hLam_pos) h4pos).2
      have hfin := congrArg (fun x => x ⊘ (fNat L ⊠ (fNat L ⊠ fSq rN) ⊘ f4)) hmul.symm
      rw [mul_div_cancel hsq_ne] at hfin
      exact hfin
    rw [hrhs_eq] at hdiv
    exact hdiv
  -- Bound 2: μ_N(E^c) ≤ 4(1 - rN²) / (L rN²) via Chebyshev on (M_L - L rN)²
  have hmu_Ec : f1 ⊟ fSum (2 ^ L) (fun τ => stepDist L rN τ ⊠ indE τ) ≤ᶠ
      (f4 ⊠ (f1 ⊟ fSq rN)) ⊘ (fNat L ⊠ fSq rN) := by
    have hcomp : f1 ⊟ fSum (2 ^ L) (fun τ => stepDist L rN τ ⊠ indE τ) =
        fSum (2 ^ L) (fun τ => stepDist L rN τ ⊠ (f1 ⊟ indE τ)) := by
      rw [fSum_congr (fun τ _ => left_distrib_sub _ _ _), fSum_sub,
          fSum_congr (fun τ _ => mul_one _), stepDist_sum_one]
    rw [hcomp]
    have hnn_step : ∀ τ, f0 ≤ᶠ stepDist L rN τ :=
      stepDist_nonneg L (le_trans (neg_le_neg (zero_le_one (F := F)) |> fun h => by
        rw [neg_zero] at h; exact h) hr0) hr1
    have hpt : ∀ τ, τ < 2 ^ L →
        fSq halfMu ⊠ (stepDist L rN τ ⊠ (f1 ⊟ indE τ)) ≤ᶠ
        stepDist L rN τ ⊠ fSq (magVec L τ ⊟ fNat L ⊠ rN) := by
      intro τ hτ
      rcases hE_01 τ hτ with h0 | h1
      · rw [h0]
        have h10 : f1 ⊟ (f0 : F) = f1 := by show f1 ⊞ fNeg f0 = f1; rw [neg_zero, add_zero]
        rw [h10, mul_one, mul_comm (fSq halfMu)]
        apply mul_le_mul_of_nonneg_left _ (hnn_step τ)
        -- halfMu ≤ (L rN) - M_L(τ) since M_L(τ) ≤ halfMu
        have hge : halfMu ≤ᶠ fNat L ⊠ rN ⊟ magVec L τ := by
          have hsub := hE_off τ hτ h0
          have h2h : fNat L ⊠ rN ⊟ halfMu = halfMu := by
            have hadd : halfMu ⊞ halfMu = fNat L ⊠ rN := by
              unfold halfMu fDiv; rw [← right_distrib]
              have h2f : (fNat L ⊠ rN) ⊞ (fNat L ⊠ rN) = f2 ⊠ (fNat L ⊠ rN) := by
                unfold f2; rw [right_distrib, one_mul]
              rw [h2f, mul_assoc, mul_comm (fNat L ⊠ rN) (fInv f2), ← mul_assoc,
                  mul_inv_cancel two_ne_zero, one_mul]
            rw [← hadd]
            exact add_sub_cancel halfMu halfMu
          rw [← h2h]
          exact add_le_add_left (neg_le_neg hsub) (fNat L ⊠ rN)
        have hsq_eq : fSq (magVec L τ ⊟ fNat L ⊠ rN) = fSq (fNat L ⊠ rN ⊟ magVec L τ) := by
          rw [← fSq_neg]
          congr 1
          show fNeg (magVec L τ ⊞ fNeg (fNat L ⊠ rN)) = fNat L ⊠ rN ⊞ fNeg (magVec L τ)
          rw [neg_add, neg_neg, add_comm]
        rw [hsq_eq]
        exact fSq_le_fSq hhalf_nn hge
      · rw [h1, sub_self, mul_zero, mul_zero]
        exact mul_nonneg (hnn_step τ) (sq_nonneg _)
    have hsum := fSum_le_fSum hpt
    rw [fSum_mul_left, mag_var_under_step] at hsum
    have hdiv := (le_div_iff hhalf_sq_pos).mpr (by rw [mul_comm]; exact hsum)
    have hrhs_eq : (fNat L ⊠ (f1 ⊟ fSq rN)) ⊘ fSq halfMu =
        (f4 ⊠ (f1 ⊟ fSq rN)) ⊘ (fNat L ⊠ fSq rN) := by
      rw [hhalf_sq]
      have hsq_ne : fNat L ⊠ (fNat L ⊠ fSq rN) ⊘ f4 ≠ f0 := Ne.symm (div_pos (mul_pos hLpos hLam_pos) h4pos).2
      have hmul : ((f4 ⊠ (f1 ⊟ fSq rN)) ⊘ (fNat L ⊠ fSq rN)) ⊠ (fNat L ⊠ (fNat L ⊠ fSq rN) ⊘ f4) =
          fNat L ⊠ (f1 ⊟ fSq rN) := by
        let A := f1 ⊟ fSq rN
        let Lam := fNat L ⊠ fSq rN
        show ((f4 ⊠ A) ⊘ Lam) ⊠ ((fNat L ⊠ Lam) ⊘ f4) = fNat L ⊠ A
        calc ((f4 ⊠ A) ⊘ Lam) ⊠ ((fNat L ⊠ Lam) ⊘ f4)
            = (((f4 ⊠ A) ⊘ Lam) ⊠ (fNat L ⊠ Lam)) ⊠ fInv f4 := (mul_assoc _ _ _).symm
          _ = ((((f4 ⊠ A) ⊘ Lam) ⊠ Lam) ⊠ fNat L) ⊠ fInv f4 := by
              rw [mul_comm (fNat L) Lam, ← mul_assoc ((f4 ⊠ A) ⊘ Lam) Lam (fNat L)]
          _ = ((f4 ⊠ A) ⊠ fNat L) ⊠ fInv f4 := by rw [div_mul_cancel hLam_ne]
          _ = (fNat L ⊠ A) ⊠ (f4 ⊠ fInv f4) := by
              rw [mul_comm f4 A, mul_assoc A f4 (fNat L), mul_comm f4 (fNat L),
                  ← mul_assoc A (fNat L) f4, mul_comm A (fNat L), mul_assoc]
          _ = fNat L ⊠ A := by rw [mul_inv_cancel h4ne, mul_one]
      rw [← hmul, mul_div_cancel hsq_ne]
    rw [hrhs_eq] at hdiv
    exact hdiv
  -- Combine: μ_N(E) - π_L(E) = 1 - μ_N(E^c) - π_L(E) ≥ 1 - (8 - 4 rN^2) / Λ
  have hsum_err := add_le_add hmu_Ec hpi_E
  have hcomb_rhs : (f4 ⊠ (f1 ⊟ fSq rN)) ⊘ (fNat L ⊠ fSq rN) ⊞ f4 ⊘ (fNat L ⊠ fSq rN) =
      (f8 ⊟ f4 ⊠ fSq rN) ⊘ (fNat L ⊠ fSq rN) := by
    unfold fDiv
    rw [← right_distrib]
    congr 1
    rw [left_distrib_sub, mul_one]
    show (f4 ⊞ fNeg (f4 ⊠ fSq rN)) ⊞ f4 = f8 ⊞ fNeg (f4 ⊠ fSq rN)
    rw [add_assoc, add_comm (fNeg (f4 ⊠ fSq rN)) f4, ← add_assoc]
    congr 1
    unfold f8 f2; rw [left_distrib, mul_one]
  rw [hcomb_rhs] at hsum_err
  have hneg := neg_le_neg hsum_err
  have hadd1 := add_le_add_left hneg f1
  have hlhs_eq : f1 ⊞ fNeg ((f1 ⊟ fSum (2 ^ L) (fun τ => stepDist L rN τ ⊠ indE τ)) ⊞
      fSum (2 ^ L) (fun τ => fInv (fNat (2 ^ L)) ⊠ indE τ)) =
      fSum (2 ^ L) (fun τ => stepDist L rN τ ⊠ indE τ) ⊟
      fSum (2 ^ L) (fun τ => fInv (fNat (2 ^ L)) ⊠ indE τ) := by
    let pM := fSum (2 ^ L) (fun τ => stepDist L rN τ ⊠ indE τ)
    let pP := fSum (2 ^ L) (fun τ => fInv (fNat (2 ^ L)) ⊠ indE τ)
    show f1 ⊞ fNeg ((f1 ⊞ fNeg pM) ⊞ pP) = pM ⊞ fNeg pP
    rw [neg_add, neg_add, neg_neg, ← add_assoc, ← add_assoc, add_right_neg, zero_add]
  rw [hlhs_eq] at hadd1
  exact hadd1

/-- Algebraic single-site Hellinger affinity bound:
    If s ≥ 0 satisfies s² = 1 - x (with x = r^{2N} ∈ [0, 1]), then
    h_1² = (1 + s)/2 ≤ 1 - x/4, hence h_1^{2L} ≤ (1 - x/4)^L. -/
theorem hellinger_single_site_bound {x s : F} (hs : f0 ≤ᶠ s) (hsq : fSq s = f1 ⊟ x) (L : Nat) :
    fPow ((f1 ⊞ s) ⊘ f2) L ≤ᶠ fPow (f1 ⊟ x ⊘ f4) L := by
  have hbase : (f1 ⊞ s) ⊘ f2 ≤ᶠ f1 ⊟ x ⊘ f4 := by
    -- Equivalent to 2(1 + s) ≤ 4 - x  <=>  2s ≤ 2 - x = 1 + s^2  <=>  (1 - s)^2 ≥ 0!
    have h4pos : (f0 : F) <ᶠ f4 := mul_pos (zero_lt_two (F := F)) (zero_lt_two (F := F))
    apply le_of_mul_le_mul_right h4pos
    have hlhs : ((f1 ⊞ s) ⊘ f2) ⊠ f4 = f2 ⊠ (f1 ⊞ s) := by
      unfold f4; rw [← mul_assoc, div_mul_cancel two_ne_zero, mul_comm]
    have hrhs : (f1 ⊟ x ⊘ f4) ⊠ f4 = f4 ⊟ x := by
      rw [right_distrib_sub, one_mul, div_mul_cancel (Ne.symm h4pos.2)]
    rw [hlhs, hrhs]
    have hdiff : (f4 ⊟ x) ⊟ f2 ⊠ (f1 ⊞ s) = fSq (f1 ⊟ s) := by
      have hx_eq : x = f1 ⊟ fSq s := by
        have h := congrArg (fun z => z ⊞ x) hsq
        rw [sub_add_cancel] at h
        have h2 := congrArg (fun z => z ⊟ fSq s) h
        rw [add_comm (fSq s) x, add_sub_cancel] at h2
        exact h2
      rw [hx_eq]
      unfold fSq f4 f2
      rw [left_distrib, mul_one, left_distrib, mul_one, left_distrib_sub,
          right_distrib_sub, right_distrib_sub, one_mul, mul_one, one_mul, right_distrib, one_mul]
      show (((f1 ⊞ f1) ⊞ (f1 ⊞ f1)) ⊞ fNeg (f1 ⊞ fNeg (s ⊠ s))) ⊞
           fNeg ((f1 ⊞ f1) ⊞ (s ⊞ s)) =
           (f1 ⊞ fNeg s) ⊞ fNeg (s ⊞ fNeg (s ⊠ s))
      rw [neg_add, neg_neg, neg_add, neg_add, neg_add, neg_add, neg_neg]
      -- Simplify both sides to 1 + (-s + -s) + s*s
      have hr : (f1 ⊞ fNeg s) ⊞ (fNeg s ⊞ s ⊠ s) = (f1 ⊞ s ⊠ s) ⊞ (fNeg s ⊞ fNeg s) := by
        rw [add_assoc f1, ← add_assoc (fNeg s) (fNeg s), add_comm (fNeg s ⊞ fNeg s), ← add_assoc]
      rw [hr]
      have hl1 : (((f1 ⊞ f1) ⊞ (f1 ⊞ f1)) ⊞ (fNeg f1 ⊞ s ⊠ s)) =
          ((f1 ⊞ f1) ⊞ f1) ⊞ s ⊠ s := by
        rw [add_assoc (f1 ⊞ f1), add_assoc (f1 ⊞ f1), ← add_assoc (f1 ⊞ f1) (fNeg f1),
            add_assoc f1 f1 (fNeg f1), add_right_neg, add_zero, ← add_assoc]
      rw [hl1]
      have hl2 : (((f1 ⊞ f1) ⊞ f1) ⊞ s ⊠ s) ⊞ ((fNeg f1 ⊞ fNeg f1) ⊞ (fNeg s ⊞ fNeg s)) =
          (f1 ⊞ s ⊠ s) ⊞ (fNeg s ⊞ fNeg s) := by
        have hcancel : (((f1 : F) ⊞ f1) ⊞ f1) ⊞ (fNeg f1 ⊞ fNeg f1) = f1 := by
          rw [add_assoc (f1 ⊞ f1) f1, add_comm f1 (fNeg f1 ⊞ fNeg f1), ← add_assoc (f1 ⊞ f1),
              ← neg_add (f1 : F) f1, add_right_neg, zero_add]
        let A : F := (f1 ⊞ f1) ⊞ f1
        let B : F := s ⊠ s
        let C : F := fNeg f1 ⊞ fNeg f1
        let E : F := fNeg s ⊞ fNeg s
        have hre : (A ⊞ B) ⊞ (C ⊞ E) = (A ⊞ C) ⊞ (B ⊞ E) := by
          rw [add_assoc A B, ← add_assoc B C E, add_comm B C, add_assoc C B E, ← add_assoc A C]
        show (A ⊞ B) ⊞ (C ⊞ E) = (f1 ⊞ B) ⊞ E
        rw [hre, hcancel, add_assoc]
      exact hl2
    apply le_of_sub_nonneg
    rw [hdiff]
    exact sq_nonneg (f1 ⊟ s)
  have hnn : f0 ≤ᶠ (f1 ⊞ s) ⊘ f2 :=
    div_nonneg (by have h := add_le_add (zero_le_one (F := F)) hs; rw [zero_add] at h; exact h) zero_lt_two
  exact fPow_le_fPow hnn hbase L

end CutoffAndPrefactor

end RateWithoutExtent
