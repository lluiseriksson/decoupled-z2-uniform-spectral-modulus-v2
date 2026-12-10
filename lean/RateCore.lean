/-
  RateCore.lean
  Standalone zero-Mathlib ordered-field algebra, finite-dimensional linear operators,
  Schur's test, exact MSB site-splitting identities (extent L -> L+1), all-beta
  Kronecker-free uniform fluctuation contraction, and exact single-site attainment
  for ARR-2026-3EXXMXJD119J1R6R v2.
-/

namespace RateWithoutExtent

/-! ## 1. Ordered Field Interface & Concrete Rational Model -/

class OrderedField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  le : F → F → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)

section FieldCore

variable {F : Type} [OrderedField F]

abbrev f0 : F := OrderedField.zero
abbrev f1 : F := OrderedField.one
abbrev fAdd (a b : F) : F := OrderedField.add a b
abbrev fNeg (a : F) : F := OrderedField.neg a
abbrev fSub (a b : F) : F := OrderedField.add a (OrderedField.neg b)
abbrev fMul (a b : F) : F := OrderedField.mul a b
abbrev fInv (a : F) : F := OrderedField.inv a
abbrev fDiv (a b : F) : F := OrderedField.mul a (OrderedField.inv b)
abbrev fLe (a b : F) : Prop := OrderedField.le a b
abbrev fLt (a b : F) : Prop := OrderedField.le a b ∧ a ≠ b

infixl:65 " ⊞ " => fAdd
infixl:65 " ⊟ " => fSub
infixl:70 " ⊠ " => fMul
infixl:70 " ⊘ " => fDiv
infix:50 " ≤ᶠ " => fLe
infix:50 " <ᶠ " => fLt

def fNat : Nat → F
  | 0 => f0
  | n + 1 => fNat n ⊞ f1

def f2 : F := f1 ⊞ f1
def f3 : F := f2 ⊞ f1
def f4 : F := f2 ⊠ f2
def f8 : F := f4 ⊠ f2

def fPow (a : F) : Nat → F
  | 0 => f1
  | n + 1 => fPow a n ⊠ a

def fSq (a : F) : F := a ⊠ a

def fSum : Nat → (Nat → F) → F
  | 0, _ => f0
  | k + 1, g => fSum k g ⊞ g k

-- Axiom bridges
theorem add_comm (a b : F) : a ⊞ b = b ⊞ a := OrderedField.add_comm a b
theorem add_assoc (a b c : F) : (a ⊞ b) ⊞ c = a ⊞ (b ⊞ c) := OrderedField.add_assoc a b c
theorem zero_add (a : F) : f0 ⊞ a = a := OrderedField.zero_add a
theorem add_left_neg (a : F) : fNeg a ⊞ a = f0 := OrderedField.add_left_neg a
theorem mul_comm (a b : F) : a ⊠ b = b ⊠ a := OrderedField.mul_comm a b
theorem mul_assoc (a b c : F) : (a ⊠ b) ⊠ c = a ⊠ (b ⊠ c) := OrderedField.mul_assoc a b c
theorem one_mul (a : F) : f1 ⊠ a = a := OrderedField.one_mul a
theorem left_distrib (a b c : F) : a ⊠ (b ⊞ c) = (a ⊠ b) ⊞ (a ⊠ c) := OrderedField.left_distrib a b c
theorem zero_ne_one : (f0 : F) ≠ f1 := OrderedField.zero_ne_one
theorem mul_inv_cancel {a : F} (ha : a ≠ f0) : a ⊠ fInv a = f1 := OrderedField.mul_inv_cancel a ha
theorem le_refl (a : F) : a ≤ᶠ a := OrderedField.le_refl a
theorem le_trans {a b c : F} (h1 : a ≤ᶠ b) (h2 : b ≤ᶠ c) : a ≤ᶠ c := OrderedField.le_trans a b c h1 h2
theorem le_antisymm {a b : F} (h1 : a ≤ᶠ b) (h2 : b ≤ᶠ a) : a = b := OrderedField.le_antisymm a b h1 h2
theorem le_total (a b : F) : a ≤ᶠ b ∨ b ≤ᶠ a := OrderedField.le_total a b
theorem add_le_add_left {a b : F} (h : a ≤ᶠ b) (c : F) : c ⊞ a ≤ᶠ c ⊞ b := OrderedField.add_le_add_left a b c h
theorem mul_nonneg {a b : F} (ha : f0 ≤ᶠ a) (hb : f0 ≤ᶠ b) : f0 ≤ᶠ a ⊠ b := OrderedField.mul_nonneg a b ha hb

-- Basic ring laws
theorem add_zero (a : F) : a ⊞ f0 = a := by rw [add_comm, zero_add]
theorem mul_one (a : F) : a ⊠ f1 = a := by rw [mul_comm, one_mul]
theorem add_right_neg (a : F) : a ⊞ fNeg a = f0 := by rw [add_comm, add_left_neg]
theorem sub_self (a : F) : a ⊟ a = f0 := add_right_neg a

theorem right_distrib (a b c : F) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : F} (h : c ⊞ a = c ⊞ b) : a = b := by
  have h1 : fNeg c ⊞ (c ⊞ a) = fNeg c ⊞ (c ⊞ b) := congrArg (fAdd (fNeg c)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : a ⊞ c = b ⊞ c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : F} (h : a ⊞ b = f0) : fNeg a = b := by
  apply add_left_cancel (c := a)
  rw [add_right_neg, h]

theorem neg_zero : fNeg (f0 : F) = f0 := neg_eq_of_add_eq_zero (zero_add f0)
theorem neg_neg (a : F) : fNeg (fNeg a) = a := neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_add (a b : F) : fNeg (a ⊞ b) = fNeg a ⊞ fNeg b := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (fNeg a), add_comm b (fNeg a), add_assoc (fNeg a),
      add_right_neg, add_zero, add_right_neg]

theorem mul_zero (a : F) : a ⊠ f0 = f0 := by
  have h : a ⊠ f0 ⊞ a ⊠ f0 = a ⊠ f0 ⊞ f0 := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F) : f0 ⊠ a = f0 := by rw [mul_comm, mul_zero]

theorem mul_neg (a b : F) : a ⊠ fNeg b = fNeg (a ⊠ b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : F) : fNeg a ⊠ b = fNeg (a ⊠ b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : F) : fNeg a ⊠ fNeg b = a ⊠ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem left_distrib_sub (a b c : F) : a ⊠ (b ⊟ c) = (a ⊠ b) ⊟ (a ⊠ c) := by
  show a ⊠ (b ⊞ fNeg c) = (a ⊠ b) ⊞ fNeg (a ⊠ c)
  rw [left_distrib, mul_neg]

theorem right_distrib_sub (a b c : F) : (a ⊟ b) ⊠ c = (a ⊠ c) ⊟ (b ⊠ c) := by
  rw [mul_comm, left_distrib_sub, mul_comm c a, mul_comm c b]

theorem sub_add_cancel (a b : F) : (a ⊟ b) ⊞ b = a := by
  show (a ⊞ fNeg b) ⊞ b = a
  rw [add_assoc, add_left_neg, add_zero]

theorem add_sub_cancel (a b : F) : (a ⊞ b) ⊟ b = a := by
  show (a ⊞ b) ⊞ fNeg b = a
  rw [add_assoc, add_right_neg, add_zero]

theorem eq_of_sub_eq_zero {a b : F} (h : a ⊟ b = f0) : a = b := by
  have h1 := congrArg (fun x => x ⊞ b) h
  rw [sub_add_cancel, zero_add] at h1
  exact h1

theorem inv_mul_cancel {a : F} (ha : a ≠ f0) : fInv a ⊠ a = f1 := by
  rw [mul_comm]; exact mul_inv_cancel ha

theorem div_mul_cancel {a b : F} (hb : b ≠ f0) : (a ⊘ b) ⊠ b = a := by
  show (a ⊠ fInv b) ⊠ b = a
  rw [mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : F} (hb : b ≠ f0) : (a ⊠ b) ⊘ b = a := by
  show (a ⊠ b) ⊠ fInv b = a
  rw [mul_assoc, mul_inv_cancel hb, mul_one]

theorem mul_eq_zero {a b : F} (h : a ⊠ b = f0) : a = f0 ∨ b = f0 := by
  by_cases ha : a = f0
  · exact Or.inl ha
  · right
    have h1 := congrArg (fMul (fInv a)) h
    rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
    exact h1

theorem mul_ne_zero {a b : F} (ha : a ≠ f0) (hb : b ≠ f0) : a ⊠ b ≠ f0 := by
  intro h
  rcases mul_eq_zero h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem inv_ne_zero {a : F} (ha : a ≠ f0) : fInv a ≠ f0 := by
  intro h
  have h1 := mul_inv_cancel ha
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

-- Order lemmas
theorem add_le_add_right {a b : F} (h : a ≤ᶠ b) (c : F) : a ⊞ c ≤ᶠ b ⊞ c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_le_add {a b c d : F} (h1 : a ≤ᶠ b) (h2 : c ≤ᶠ d) : a ⊞ c ≤ᶠ b ⊞ d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem sub_nonneg_of_le {a b : F} (h : a ≤ᶠ b) : f0 ≤ᶠ b ⊟ a := by
  have h1 := add_le_add_right h (fNeg a)
  rw [add_right_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : F} (h : f0 ≤ᶠ b ⊟ a) : a ≤ᶠ b := by
  have h1 := add_le_add_right h a
  rw [zero_add, sub_add_cancel] at h1
  exact h1

theorem neg_nonneg_of_nonpos {a : F} (h : a ≤ᶠ f0) : f0 ≤ᶠ fNeg a := by
  have h1 : f0 ≤ᶠ f0 ⊞ fNeg a := sub_nonneg_of_le h
  rw [zero_add] at h1
  exact h1

theorem neg_le_neg {a b : F} (h : a ≤ᶠ b) : fNeg b ≤ᶠ fNeg a := by
  apply le_of_sub_nonneg
  show f0 ≤ᶠ fNeg a ⊞ fNeg (fNeg b)
  rw [neg_neg, add_comm]
  exact sub_nonneg_of_le h

theorem sq_nonneg (a : F) : f0 ≤ᶠ fSq a := by
  rcases le_total f0 a with h | h
  · exact mul_nonneg h h
  · have hn : f0 ≤ᶠ fNeg a := neg_nonneg_of_nonpos h
    have hsq : f0 ≤ᶠ fNeg a ⊠ fNeg a := mul_nonneg hn hn
    rw [neg_mul_neg] at hsq
    exact hsq

theorem zero_le_one : (f0 : F) ≤ᶠ f1 := by
  have h := sq_nonneg (f1 : F)
  unfold fSq at h
  rw [one_mul] at h
  exact h

theorem zero_lt_one : (f0 : F) <ᶠ f1 := ⟨zero_le_one, zero_ne_one⟩

theorem lt_of_le_of_lt {a b c : F} (h1 : a ≤ᶠ b) (h2 : b <ᶠ c) : a <ᶠ c :=
  ⟨le_trans h1 h2.1, fun heq => by
    subst heq
    exact h2.2 (le_antisymm h2.1 h1)⟩

theorem lt_of_lt_of_le {a b c : F} (h1 : a <ᶠ b) (h2 : b ≤ᶠ c) : a <ᶠ c :=
  ⟨le_trans h1.1 h2, fun heq => by
    subst heq
    exact h1.2 (le_antisymm h1.1 h2)⟩

theorem lt_trans {a b c : F} (h1 : a <ᶠ b) (h2 : b <ᶠ c) : a <ᶠ c :=
  lt_of_lt_of_le h1 h2.1

theorem add_pos {a b : F} (ha : f0 <ᶠ a) (hb : f0 <ᶠ b) : f0 <ᶠ a ⊞ b := by
  refine ⟨?_, ?_⟩
  · have h := add_le_add ha.1 hb.1
    rw [zero_add] at h
    exact h
  · intro heq
    have hle : a ≤ᶠ f0 := by
      have h1 := add_le_add_left hb.1 a
      rw [add_zero, ← heq] at h1
      exact h1
    exact ha.2 (le_antisymm ha.1 hle)

theorem add_pos_of_pos_of_nonneg {a b : F} (ha : f0 <ᶠ a) (hb : f0 ≤ᶠ b) : f0 <ᶠ a ⊞ b := by
  refine ⟨?_, ?_⟩
  · have h := add_le_add ha.1 hb
    rw [zero_add] at h
    exact h
  · intro heq
    have hle : a ≤ᶠ f0 := by
      have h1 := add_le_add_left hb a
      rw [add_zero, ← heq] at h1
      exact h1
    exact ha.2 (le_antisymm ha.1 hle)

theorem mul_pos {a b : F} (ha : f0 <ᶠ a) (hb : f0 <ᶠ b) : f0 <ᶠ a ⊠ b :=
  ⟨mul_nonneg ha.1 hb.1, fun h => mul_ne_zero (Ne.symm ha.2) (Ne.symm hb.2) h.symm⟩

theorem zero_lt_two : (f0 : F) <ᶠ f2 := add_pos zero_lt_one zero_lt_one
theorem two_ne_zero : (f2 : F) ≠ f0 := Ne.symm zero_lt_two.2

theorem mul_le_mul_of_nonneg_left {a b c : F} (h : a ≤ᶠ b) (hc : f0 ≤ᶠ c) :
    c ⊠ a ≤ᶠ c ⊠ b := by
  apply le_of_sub_nonneg
  rw [← left_distrib_sub]
  exact mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : F} (h : a ≤ᶠ b) (hc : f0 ≤ᶠ c) :
    a ⊠ c ≤ᶠ b ⊠ c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul {a b c d : F} (h1 : a ≤ᶠ b) (h2 : c ≤ᶠ d) (hc : f0 ≤ᶠ c) (hb : f0 ≤ᶠ b) :
    a ⊠ c ≤ᶠ b ⊠ d :=
  le_trans (mul_le_mul_of_nonneg_right h1 hc) (mul_le_mul_of_nonneg_left h2 hb)

theorem inv_pos {a : F} (ha : f0 <ᶠ a) : f0 <ᶠ fInv a := by
  rcases le_total f0 (fInv a) with h | h
  · exact ⟨h, fun heq => inv_ne_zero (Ne.symm ha.2) heq.symm⟩
  · have h1 := neg_nonneg_of_nonpos h
    have h2 := mul_nonneg ha.1 h1
    rw [mul_neg, mul_inv_cancel (Ne.symm ha.2)] at h2
    have h3 : (f1 : F) ≤ᶠ f0 := by
      have h4 := add_le_add_right h2 f1
      rw [zero_add, add_left_neg] at h4
      exact h4
    exact False.elim (zero_ne_one (le_antisymm zero_le_one h3))

theorem div_nonneg {a b : F} (ha : f0 ≤ᶠ a) (hb : f0 <ᶠ b) : f0 ≤ᶠ a ⊘ b :=
  mul_nonneg ha (inv_pos hb).1

theorem div_pos {a b : F} (ha : f0 <ᶠ a) (hb : f0 <ᶠ b) : f0 <ᶠ a ⊘ b :=
  mul_pos ha (inv_pos hb)

theorem le_of_mul_le_mul_left {a b c : F} (hc : f0 <ᶠ c) (h : c ⊠ a ≤ᶠ c ⊠ b) : a ≤ᶠ b := by
  have h1 := mul_le_mul_of_nonneg_left h (inv_pos hc).1
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel (Ne.symm hc.2), one_mul, one_mul] at h1
  exact h1

theorem le_of_mul_le_mul_right {a b c : F} (hc : f0 <ᶠ c) (h : a ⊠ c ≤ᶠ b ⊠ c) : a ≤ᶠ b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact le_of_mul_le_mul_left hc h

theorem div_le_div_of_nonneg_right {a b c : F} (h : a ≤ᶠ b) (hc : f0 <ᶠ c) :
    a ⊘ c ≤ᶠ b ⊘ c :=
  mul_le_mul_of_nonneg_right h (inv_pos hc).1

theorem le_div_iff {a b c : F} (hc : f0 <ᶠ c) : a ≤ᶠ b ⊘ c ↔ a ⊠ c ≤ᶠ b :=
  Iff.intro
    (fun h => by
      have h1 := mul_le_mul_of_nonneg_right h hc.1
      rw [div_mul_cancel (Ne.symm hc.2)] at h1
      exact h1)
    (fun h => by
      have h1 := mul_le_mul_of_nonneg_right h (inv_pos hc).1
      rw [mul_assoc, mul_inv_cancel (Ne.symm hc.2), mul_one] at h1
      exact h1)

theorem div_le_iff {a b c : F} (hc : f0 <ᶠ c) : a ⊘ c ≤ᶠ b ↔ a ≤ᶠ b ⊠ c :=
  Iff.intro
    (fun h => by
      have h1 := mul_le_mul_of_nonneg_right h hc.1
      rw [div_mul_cancel (Ne.symm hc.2)] at h1
      exact h1)
    (fun h => by
      have h1 := mul_le_mul_of_nonneg_right h (inv_pos hc).1
      rw [mul_assoc, mul_inv_cancel (Ne.symm hc.2), mul_one] at h1
      exact h1)

-- Powers and squares
theorem fSq_mul (a b : F) : fSq (a ⊠ b) = fSq a ⊠ fSq b := by
  unfold fSq
  rw [mul_assoc, ← mul_assoc b a b, mul_comm b a, mul_assoc a b b, ← mul_assoc]

theorem fSq_neg (a : F) : fSq (fNeg a) = fSq a := neg_mul_neg a a

theorem fSq_le_fSq {a b : F} (ha : f0 ≤ᶠ a) (hab : a ≤ᶠ b) : fSq a ≤ᶠ fSq b :=
  mul_le_mul hab hab ha (le_trans ha hab)

theorem fSq_div (a b : F) (hb : b ≠ f0) : fSq (a ⊘ b) = fSq a ⊘ fSq b := by
  have h1 : ((a ⊘ b) ⊠ (a ⊘ b)) ⊠ (b ⊠ b) = a ⊠ a := by
    calc ((a ⊘ b) ⊠ (a ⊘ b)) ⊠ (b ⊠ b)
        = (a ⊘ b) ⊠ ((a ⊘ b) ⊠ (b ⊠ b)) := mul_assoc _ _ _
      _ = (a ⊘ b) ⊠ (((a ⊘ b) ⊠ b) ⊠ b) := by rw [← mul_assoc (a ⊘ b) b b]
      _ = (a ⊘ b) ⊠ (a ⊠ b) := by rw [div_mul_cancel hb]
      _ = (a ⊘ b) ⊠ (b ⊠ a) := by rw [mul_comm a b]
      _ = ((a ⊘ b) ⊠ b) ⊠ a := (mul_assoc _ _ _).symm
      _ = a ⊠ a := by rw [div_mul_cancel hb]
  have hbb : b ⊠ b ≠ f0 := mul_ne_zero hb hb
  unfold fSq
  rw [← h1, mul_div_cancel hbb]

theorem fPow_nonneg {a : F} (ha : f0 ≤ᶠ a) : ∀ n, f0 ≤ᶠ fPow a n
  | 0 => zero_le_one
  | n + 1 => mul_nonneg (fPow_nonneg ha n) ha

theorem fPow_pos {a : F} (ha : f0 <ᶠ a) : ∀ n, f0 <ᶠ fPow a n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (fPow_pos ha n) ha

theorem fPow_add (a : F) (m : Nat) : ∀ n, fPow a (m + n) = fPow a m ⊠ fPow a n
  | 0 => by simp [fPow, mul_one]
  | n + 1 => by
    show fPow a ((m + n) + 1) = fPow a m ⊠ (fPow a n ⊠ a)
    simp only [fPow]
    rw [fPow_add a m n, mul_assoc]

theorem fPow_mul_base (a b : F) : ∀ n, fPow (a ⊠ b) n = fPow a n ⊠ fPow b n
  | 0 => by simp [fPow, one_mul]
  | n + 1 => by
    simp only [fPow]
    rw [fPow_mul_base a b n]
    rw [mul_assoc, ← mul_assoc (fPow b n) a b, mul_comm (fPow b n) a,
        mul_assoc a (fPow b n) b, ← mul_assoc]

theorem fPow_one (n : Nat) : fPow (f1 : F) n = f1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [fPow, ih, one_mul]

theorem fPow_zero_succ (n : Nat) : fPow (f0 : F) (n + 1) = f0 := by
  simp only [fPow, mul_zero]

theorem fPow_le_fPow {a b : F} (ha : f0 ≤ᶠ a) (hab : a ≤ᶠ b) : ∀ n, fPow a n ≤ᶠ fPow b n
  | 0 => le_refl f1
  | n + 1 => mul_le_mul (fPow_le_fPow ha hab n) hab ha (fPow_nonneg (le_trans ha hab) n)

theorem fPow_sq (a : F) : ∀ n, fSq (fPow a n) = fPow (fSq a) n
  | 0 => by simp [fPow, fSq, one_mul]
  | n + 1 => by
    simp only [fPow]
    rw [fSq_mul, fPow_sq a n]

theorem fPow_div (a b : F) (hb : b ≠ f0) : ∀ n, fPow (a ⊘ b) n = fPow a n ⊘ fPow b n
  | 0 => by
    simp only [fPow]
    have h1 : fInv (f1 : F) = f1 := by
      have h := mul_inv_cancel (Ne.symm (zero_ne_one (F := F)))
      rw [one_mul] at h
      exact h
    show f1 = f1 ⊠ fInv f1
    rw [h1, one_mul]
  | n + 1 => by
    simp only [fPow]
    rw [fPow_div a b hb n]
    have hbn : fPow b n ≠ f0 := by
      induction n with
      | zero => exact Ne.symm (zero_ne_one (F := F))
      | succ k ih => exact mul_ne_zero ih hb
    have hbn1 : fPow b n ⊠ b ≠ f0 := mul_ne_zero hbn hb
    have hmul : ((fPow a n ⊘ fPow b n) ⊠ (a ⊘ b)) ⊠ (fPow b n ⊠ b) = fPow a n ⊠ a := by
      calc ((fPow a n ⊘ fPow b n) ⊠ (a ⊘ b)) ⊠ (fPow b n ⊠ b)
          = ((fPow a n ⊘ fPow b n) ⊠ fPow b n) ⊠ ((a ⊘ b) ⊠ b) := by
            rw [mul_assoc (fPow a n ⊘ fPow b n), ← mul_assoc (a ⊘ b) (fPow b n) b,
                mul_comm (a ⊘ b) (fPow b n), mul_assoc (fPow b n) (a ⊘ b) b, ← mul_assoc]
        _ = fPow a n ⊠ a := by rw [div_mul_cancel hbn, div_mul_cancel hb]
    rw [← hmul, mul_div_cancel hbn1]

-- Natural embedding
theorem fNat_nonneg : ∀ n : Nat, (f0 : F) ≤ᶠ fNat n
  | 0 => le_refl f0
  | n + 1 => le_trans (fNat_nonneg n) (by
      have h := add_le_add_left (zero_le_one : (f0 : F) ≤ᶠ f1) (fNat n)
      rw [add_zero] at h; exact h)

theorem fNat_pos {n : Nat} (hn : 0 < n) : (f0 : F) <ᶠ fNat n := by
  cases n with
  | zero => contradiction
  | succ k =>
    have h := add_pos_of_pos_of_nonneg (a := (f1 : F)) (b := fNat k) (zero_lt_one (F := F)) (fNat_nonneg k)
    rw [add_comm] at h
    exact h

theorem fNat_add (m : Nat) : ∀ n, fNat (m + n) = (fNat m : F) ⊞ fNat n
  | 0 => by simp [fNat, add_zero]
  | n + 1 => by
    show fNat ((m + n) + 1) = fNat m ⊞ (fNat n ⊞ f1)
    simp only [fNat]
    rw [fNat_add m n, add_assoc]

theorem fNat_mul (m : Nat) : ∀ n, fNat (m * n) = (fNat m : F) ⊠ fNat n
  | 0 => by simp [fNat, mul_zero]
  | n + 1 => by
    rw [Nat.mul_succ, fNat_add, fNat_mul m n]
    simp only [fNat]
    rw [left_distrib, mul_one]

theorem fNat_pow (m : Nat) : ∀ n, fNat (m ^ n) = fPow (fNat m : F) n
  | 0 => by simp [fNat, fPow, zero_add]
  | n + 1 => by
    rw [Nat.pow_succ, fNat_mul, fNat_pow m n]
    rfl

theorem fNat_two : (fNat 2 : F) = f2 := by
  simp [fNat, f2, zero_add]

-- Finite sums
theorem fSum_congr {n : Nat} {g h : Nat → F} (hfg : ∀ i, i < n → g i = h i) :
    fSum n g = fSum n h := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [fSum]
    rw [ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi)), hfg k (Nat.lt_succ_self k)]

theorem fSum_zero (n : Nat) : fSum n (fun _ => (f0 : F)) = f0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [fSum, ih, add_zero]

theorem fSum_const (n : Nat) (c : F) : fSum n (fun _ => c) = fNat n ⊠ c := by
  induction n with
  | zero => simp [fSum, fNat, zero_mul]
  | succ k ih =>
    simp only [fSum, fNat, ih, right_distrib, one_mul]

theorem fSum_add (n : Nat) (g h : Nat → F) :
    fSum n (fun i => g i ⊞ h i) = fSum n g ⊞ fSum n h := by
  induction n with
  | zero => simp [fSum, add_zero]
  | succ k ih =>
    simp only [fSum, ih]
    rw [add_assoc, ← add_assoc (fSum k h) (g k) (h k), add_comm (fSum k h) (g k),
        add_assoc (g k) (fSum k h) (h k), ← add_assoc]

theorem fSum_one (g : Nat → F) : fSum 1 g = g 0 := by
  show f0 ⊞ g 0 = g 0
  exact zero_add (g 0)

theorem fSum_sub (n : Nat) (g h : Nat → F) :
    fSum n (fun i => g i ⊟ h i) = fSum n g ⊟ fSum n h := by
  induction n with
  | zero =>
    show (f0 : F) = f0 ⊟ f0
    rw [sub_self]
  | succ k ih =>
    simp only [fSum, ih]
    show (fSum k g ⊞ fNeg (fSum k h)) ⊞ (g k ⊞ fNeg (h k)) =
      (fSum k g ⊞ g k) ⊞ fNeg (fSum k h ⊞ h k)
    rw [neg_add, add_assoc, ← add_assoc (fNeg (fSum k h)) (g k), add_comm (fNeg (fSum k h)) (g k),
        add_assoc (g k), ← add_assoc]

theorem fSum_mul_left (n : Nat) (c : F) (g : Nat → F) :
    fSum n (fun i => c ⊠ g i) = c ⊠ fSum n g := by
  induction n with
  | zero => simp [fSum, mul_zero]
  | succ k ih => simp only [fSum, ih, left_distrib]

theorem fSum_mul_right (n : Nat) (g : Nat → F) (c : F) :
    fSum n (fun i => g i ⊠ c) = fSum n g ⊠ c := by
  induction n with
  | zero => simp [fSum, zero_mul]
  | succ k ih => simp only [fSum, ih, right_distrib]

theorem fSum_nonneg {n : Nat} {g : Nat → F} (hg : ∀ i, i < n → f0 ≤ᶠ g i) :
    f0 ≤ᶠ fSum n g := by
  induction n with
  | zero => exact le_refl f0
  | succ k ih =>
    simp only [fSum]
    have h1 := ih (fun i hi => hg i (Nat.lt_succ_of_lt hi))
    have h2 := hg k (Nat.lt_succ_self k)
    have h3 := add_le_add h1 h2
    rw [zero_add] at h3
    exact h3

theorem fSum_le_fSum {n : Nat} {g h : Nat → F} (hgh : ∀ i, i < n → g i ≤ᶠ h i) :
    fSum n g ≤ᶠ fSum n h := by
  induction n with
  | zero => exact le_refl f0
  | succ k ih =>
    simp only [fSum]
    exact add_le_add (ih (fun i hi => hgh i (Nat.lt_succ_of_lt hi))) (hgh k (Nat.lt_succ_self k))

theorem fSum_swap (m n : Nat) (g : Nat → Nat → F) :
    fSum m (fun i => fSum n (fun j => g i j)) =
      fSum n (fun j => fSum m (fun i => g i j)) := by
  induction m with
  | zero => simp [fSum, fSum_zero]
  | succ k ih =>
    simp only [fSum, ih, ← fSum_add]

theorem fSum_add_split (m n : Nat) (g : Nat → F) :
    fSum (m + n) g = fSum m g ⊞ fSum n (fun i => g (m + i)) := by
  induction n with
  | zero => simp [fSum, add_zero]
  | succ k ih =>
    show fSum ((m + k) + 1) g = fSum m g ⊞ (fSum k (fun i => g (m + i)) ⊞ g (m + k))
    simp only [fSum]
    rw [ih, add_assoc]

theorem fSum_pow2_succ (L : Nat) (g : Nat → F) :
    fSum (2 ^ (L + 1)) g = fSum (2 ^ L) g ⊞ fSum (2 ^ L) (fun i => g (2 ^ L + i)) := by
  have h : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by
    rw [Nat.pow_succ]; omega
  rw [h]
  exact fSum_add_split (2 ^ L) (2 ^ L) g

-- Concrete Rational Model proving OrderedField consistency
structure QField where
  num : Int
  den : Nat
  den_pos : 0 < den

def QField.eqv (a b : QField) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem QField.eqv_refl (a : QField) : QField.eqv a a := rfl
theorem QField.eqv_symm {a b : QField} (h : QField.eqv a b) : QField.eqv b a := h.symm
theorem QField.eqv_trans {a b c : QField} (h1 : QField.eqv a b) (h2 : QField.eqv b c) :
    QField.eqv a c := by
  unfold QField.eqv at *
  have hbd_pos : 0 < b.den := b.den_pos
  have hbd : (b.den : Int) ≠ 0 := by omega
  have h3 : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hbd h3

instance : Setoid QField where
  r := QField.eqv
  iseqv := ⟨QField.eqv_refl, QField.eqv_symm, QField.eqv_trans⟩

abbrev Q := Quotient (inferInstance : Setoid QField)

def qMk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk _ ⟨n, d, hd⟩

private def qAddRaw (a b : QField) : QField :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def qNegRaw (a : QField) : QField := ⟨-a.num, a.den, a.den_pos⟩

private def qMulRaw (a b : QField) : QField :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def qInvRaw (a : QField) : QField :=
  if h : a.num = 0 then ⟨0, 1, Nat.zero_lt_one⟩
  else if 0 < a.num then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else ⟨-(a.den : Int), a.num.natAbs, by omega⟩

private def qLeRaw (a b : QField) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

private theorem qAdd_wd {a1 a2 b1 b2 : QField} (ha : QField.eqv a1 a2) (hb : QField.eqv b1 b2) :
    QField.eqv (qAddRaw a1 b1) (qAddRaw a2 b2) := by
  unfold QField.eqv qAddRaw at *
  simp only [Int.natCast_mul]
  have h1 : (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) =
      (a1.num * a2.den) * (b1.den * b2.den) + (b1.num * b2.den) * (a1.den * a2.den) := by
    rw [Int.add_mul]
    have t1 : (a1.num * b1.den) * (a2.den * b2.den) = (a1.num * a2.den) * (b1.den * b2.den) := by
      rw [Int.mul_assoc, Int.mul_left_comm (b1.den : Int), ← Int.mul_assoc]
    have t2 : (b1.num * a1.den) * (a2.den * b2.den) = (b1.num * b2.den) * (a1.den * a2.den) := by
      rw [Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int),
          Int.mul_left_comm (a1.den : Int) (b2.den : Int), ← Int.mul_assoc]
    rw [t1, t2]
  have h2 : (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den) =
      (a2.num * a1.den) * (b1.den * b2.den) + (b2.num * b1.den) * (a1.den * a2.den) := by
    rw [Int.add_mul]
    have t1 : (a2.num * b2.den) * (a1.den * b1.den) = (a2.num * a1.den) * (b1.den * b2.den) := by
      rw [Int.mul_assoc, Int.mul_left_comm (b2.den : Int), ← Int.mul_assoc, Int.mul_comm (b2.den : Int)]
    have t2 : (b2.num * a2.den) * (a1.den * b1.den) = (b2.num * b1.den) * (a1.den * a2.den) := by
      rw [Int.mul_assoc, Int.mul_comm (a1.den : Int) (b1.den : Int),
          Int.mul_left_comm (a2.den : Int) (b1.den : Int), ← Int.mul_assoc, Int.mul_comm (a2.den : Int)]
    rw [t1, t2]
  rw [h1, h2, ha, hb]

private theorem qNeg_wd {a1 a2 : QField} (ha : QField.eqv a1 a2) :
    QField.eqv (qNegRaw a1) (qNegRaw a2) := by
  unfold QField.eqv qNegRaw at *
  rw [Int.neg_mul, Int.neg_mul, ha]

private theorem qMul_wd {a1 a2 b1 b2 : QField} (ha : QField.eqv a1 a2) (hb : QField.eqv b1 b2) :
    QField.eqv (qMulRaw a1 b1) (qMulRaw a2 b2) := by
  unfold QField.eqv qMulRaw at *
  simp only [Int.natCast_mul]
  calc (a1.num * b1.num) * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.num * b2.den) := by
        rw [Int.mul_assoc, Int.mul_left_comm b1.num, ← Int.mul_assoc]
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = (a2.num * b2.num) * (a1.den * b1.den) := by
        rw [Int.mul_assoc, Int.mul_left_comm (a1.den : Int), ← Int.mul_assoc]

private theorem qInv_wd {a1 a2 : QField} (ha : QField.eqv a1 a2) :
    QField.eqv (qInvRaw a1) (qInvRaw a2) := by
  unfold QField.eqv qInvRaw at *
  have hd1n : 0 < a1.den := a1.den_pos
  have hd2n : 0 < a2.den := a2.den_pos
  have hd1 : (0 : Int) < a1.den := by omega
  have hd2 : (0 : Int) < a2.den := by omega
  by_cases h1 : a1.num = 0
  · have h2 : a2.num = 0 := by
      rw [h1, Int.zero_mul] at ha
      rcases Int.mul_eq_zero.mp ha.symm with h | h
      · exact h
      · omega
    simp [h1, h2]
  · have h2 : a2.num ≠ 0 := by
      intro hz; rw [hz, Int.zero_mul] at ha
      rcases Int.mul_eq_zero.mp ha with h | h
      · exact h1 h
      · omega
    by_cases hp1 : 0 < a1.num
    · have hp2 : 0 < a2.num := by
        have hpos : 0 < a1.num * a2.den := Int.mul_pos hp1 hd2
        rw [ha] at hpos
        by_cases hlt : 0 < a2.num
        · exact hlt
        · have hge : a2.num ≤ 0 := by omega
          have h3 : a2.num * a1.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hge (by omega)
          omega
      simp only [h1, h2, hp1, hp2, ↓reduceDIte, ↓reduceIte]
      have ha1 : (a1.num.natAbs : Int) = a1.num := by omega
      have ha2 : (a2.num.natAbs : Int) = a2.num := by omega
      rw [ha1, ha2, Int.mul_comm (a1.den : Int) a2.num, Int.mul_comm (a2.den : Int) a1.num, ha]
    · have hn1 : a1.num < 0 := by omega
      have hn2 : a2.num < 0 := by
        have hneg : a1.num * a2.den < 0 := Int.mul_neg_of_neg_of_pos hn1 hd2
        rw [ha] at hneg
        by_cases hlt : a2.num < 0
        · exact hlt
        · have hge : 0 ≤ a2.num := by omega
          have h3 : 0 ≤ a2.num * a1.den := Int.mul_nonneg hge (by omega)
          omega
      have hp2 : ¬ (0 < a2.num) := by omega
      simp only [h1, h2, hp1, hp2, ↓reduceDIte, ↓reduceIte]
      have ha1 : (a1.num.natAbs : Int) = -a1.num := by omega
      have ha2 : (a2.num.natAbs : Int) = -a2.num := by omega
      rw [ha1, ha2, Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.mul_comm (a1.den : Int) a2.num, Int.mul_comm (a2.den : Int) a1.num, ha]

private theorem qLe_wd {a1 a2 b1 b2 : QField} (ha : QField.eqv a1 a2) (hb : QField.eqv b1 b2) :
    qLeRaw a1 b1 = qLeRaw a2 b2 := by
  apply propext
  unfold QField.eqv qLeRaw at *
  have hd1n : 0 < a1.den := a1.den_pos
  have hd2n : 0 < a2.den := a2.den_pos
  have hb1n : 0 < b1.den := b1.den_pos
  have hb2n : 0 < b2.den := b2.den_pos
  have hd1 : (0 : Int) < a1.den := by omega
  have hd2 : (0 : Int) < a2.den := by omega
  have hb1 : (0 : Int) < b1.den := by omega
  have hb2 : (0 : Int) < b2.den := by omega
  have hpos12 : (0 : Int) < a2.den * b2.den := Int.mul_pos hd2 hb2
  have hpos21 : (0 : Int) < a1.den * b1.den := Int.mul_pos hd1 hb1
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos12)
    have lhs : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
      calc (a1.num * b1.den) * (a2.den * b2.den)
          = (a1.num * a2.den) * (b1.den * b2.den) := by
            rw [Int.mul_assoc, Int.mul_left_comm (b1.den : Int), ← Int.mul_assoc]
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
        _ = (a2.num * b2.den) * (a1.den * b1.den) := by
            rw [Int.mul_assoc, Int.mul_comm (b1.den : Int) (b2.den : Int),
                Int.mul_left_comm (a1.den : Int) (b2.den : Int), ← Int.mul_assoc]
    have rhs : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
      calc (b1.num * a1.den) * (a2.den * b2.den)
          = (b1.num * b2.den) * (a1.den * a2.den) := by
            rw [Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int),
                Int.mul_left_comm (a1.den : Int) (b2.den : Int), ← Int.mul_assoc]
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
        _ = (b2.num * a2.den) * (a1.den * b1.den) := by
            rw [Int.mul_assoc, Int.mul_comm (a1.den : Int) (a2.den : Int),
                Int.mul_left_comm (b1.den : Int) (a2.den : Int), ← Int.mul_assoc, Int.mul_comm (b1.den : Int)]
    rw [lhs, rhs] at hm
    by_cases hle : a2.num * b2.den ≤ b2.num * a2.den
    · exact hle
    · have hgt : b2.num * a2.den < a2.num * b2.den := by omega
      have hlt2 := Int.mul_lt_mul_of_pos_right hgt hpos21
      omega
  · have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos21)
    have lhs : (a2.num * b2.den) * (a1.den * b1.den) = (a1.num * b1.den) * (a2.den * b2.den) := by
      calc (a2.num * b2.den) * (a1.den * b1.den)
          = (a2.num * a1.den) * (b2.den * b1.den) := by
            rw [Int.mul_assoc, Int.mul_left_comm (b2.den : Int), ← Int.mul_assoc]
        _ = (a1.num * a2.den) * (b2.den * b1.den) := by rw [ha.symm]
        _ = (a1.num * b1.den) * (a2.den * b2.den) := by
            rw [Int.mul_assoc, Int.mul_comm (b2.den : Int) (b1.den : Int),
                Int.mul_left_comm (a2.den : Int) (b1.den : Int), ← Int.mul_assoc]
    have rhs : (b2.num * a2.den) * (a1.den * b1.den) = (b1.num * a1.den) * (a2.den * b2.den) := by
      calc (b2.num * a2.den) * (a1.den * b1.den)
          = (b2.num * b1.den) * (a2.den * a1.den) := by
            rw [Int.mul_assoc, Int.mul_comm (a1.den : Int) (b1.den : Int),
                Int.mul_left_comm (a2.den : Int) (b1.den : Int), ← Int.mul_assoc]
        _ = (b1.num * b2.den) * (a2.den * a1.den) := by rw [hb.symm]
        _ = (b1.num * a1.den) * (a2.den * b2.den) := by
            rw [Int.mul_assoc, Int.mul_comm (a2.den : Int) (a1.den : Int),
                Int.mul_left_comm (b2.den : Int) (a1.den : Int), ← Int.mul_assoc, Int.mul_comm (b2.den : Int)]
    rw [lhs, rhs] at hm
    by_cases hle : a1.num * b1.den ≤ b1.num * a1.den
    · exact hle
    · have hgt : b1.num * a1.den < a1.num * b1.den := by omega
      have hlt2 := Int.mul_lt_mul_of_pos_right hgt hpos12
      omega

instance instOrderedFieldQ : OrderedField Q where
  zero := qMk 0 1 Nat.zero_lt_one
  one := qMk 1 1 Nat.zero_lt_one
  add := Quotient.lift₂ (fun a b => Quotient.mk _ (qAddRaw a b)) (fun _ _ _ _ ha hb => Quotient.sound (qAdd_wd ha hb))
  neg := Quotient.lift (fun a => Quotient.mk _ (qNegRaw a)) (fun _ _ ha => Quotient.sound (qNeg_wd ha))
  mul := Quotient.lift₂ (fun a b => Quotient.mk _ (qMulRaw a b)) (fun _ _ _ _ ha hb => Quotient.sound (qMul_wd ha hb))
  inv := Quotient.lift (fun a => Quotient.mk _ (qInvRaw a)) (fun _ _ ha => Quotient.sound (qInv_wd ha))
  le := Quotient.lift₂ qLeRaw (fun _ _ _ _ ha hb => qLe_wd ha hb)
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    change QField.eqv _ _; unfold QField.eqv qAddRaw; simp only [Int.natCast_mul]; rw [Int.add_comm, Int.mul_comm (x.den : Int)])
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    change QField.eqv _ _; unfold QField.eqv qAddRaw; simp only [Int.natCast_mul]; grind)
  zero_add := fun a => Quotient.inductionOn a fun x => Quotient.sound (by
    change QField.eqv _ _; unfold QField.eqv qAddRaw; simp)
  add_left_neg := fun a => Quotient.inductionOn a fun x => Quotient.sound (by
    change QField.eqv _ _; unfold QField.eqv qAddRaw qNegRaw; simp [Int.neg_mul, Int.add_left_neg])
  mul_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    change QField.eqv _ _; unfold QField.eqv qMulRaw; simp only [Int.natCast_mul]; rw [Int.mul_comm x.num, Int.mul_comm (x.den : Int)])
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    change QField.eqv _ _; unfold QField.eqv qMulRaw; simp only [Int.natCast_mul]; rw [Int.mul_assoc x.num, Int.mul_assoc (x.den : Int)])
  one_mul := fun a => Quotient.inductionOn a fun x => Quotient.sound (by
    change QField.eqv _ _; unfold QField.eqv qMulRaw; simp)
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    change QField.eqv _ _; unfold QField.eqv qAddRaw qMulRaw; simp only [Int.natCast_mul]; grind)
  zero_ne_one := by
    intro h
    have h1 := Quotient.exact h
    change QField.eqv ⟨0, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩ at h1
    unfold QField.eqv at h1
    simp at h1
  mul_inv_cancel := fun a ha => Quotient.inductionOn a (fun x hx => Quotient.sound (by
    have hxn : x.num ≠ 0 := by
      intro hz; apply hx; apply Quotient.sound; change QField.eqv _ _; unfold QField.eqv; simp [hz]
    change QField.eqv _ _
    unfold QField.eqv qMulRaw qInvRaw
    by_cases hp : 0 < x.num
    · simp only [hxn, hp, ↓reduceDIte, ↓reduceIte, Int.natCast_mul]
      have hab : (x.num.natAbs : Int) = x.num := by omega
      rw [hab]; grind
    · simp only [hxn, hp, ↓reduceDIte, ↓reduceIte, Int.natCast_mul]
      have hab : (x.num.natAbs : Int) = -x.num := by omega
      rw [hab]; grind)) ha
  le_refl := fun a => Quotient.inductionOn a fun x => Int.le_refl _
  le_trans := fun a b c => Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    change qLeRaw x y at h1
    change qLeRaw y z at h2
    change qLeRaw x z
    unfold qLeRaw at *
    have hdyn : 0 < y.den := y.den_pos
    have hdzn : 0 < z.den := z.den_pos
    have hdxn : 0 < x.den := x.den_pos
    have hdy : (0 : Int) < y.den := by omega
    have hdz : (0 : Int) < z.den := by omega
    have hdx : (0 : Int) < x.den := by omega
    have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hdz)
    have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hdx)
    have t1 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by grind
    rw [t1] at m1
    have m3 := Int.le_trans m1 m2
    have l1 : (x.num * y.den) * z.den = (x.num * z.den) * y.den := by grind
    have r1 : (z.num * y.den) * x.den = (z.num * x.den) * y.den := by grind
    rw [l1, r1] at m3
    by_cases hle : x.num * z.den ≤ z.num * x.den
    · exact hle
    · have hgt : z.num * x.den < x.num * z.den := by omega
      have hlt2 := Int.mul_lt_mul_of_pos_right hgt hdy
      omega
  le_antisymm := fun a b => Quotient.inductionOn₂ a b fun x y h1 h2 => Quotient.sound (by
    change qLeRaw x y at h1; change qLeRaw y x at h2; change QField.eqv x y
    unfold QField.eqv qLeRaw at *; omega)
  le_total := fun a b => Quotient.inductionOn₂ a b fun x y => by
    change qLeRaw x y ∨ qLeRaw y x; unfold qLeRaw; omega
  add_le_add_left := fun a b c => Quotient.inductionOn₃ a b c fun x y z h => by
    change qLeRaw x y at h; change qLeRaw _ _
    unfold qLeRaw qAddRaw at *
    simp only [Int.natCast_mul]
    have hdz2 : (0 : Int) ≤ (z.den : Int) * z.den := Int.mul_nonneg (by omega) (by omega)
    have hm := Int.mul_le_mul_of_nonneg_right h hdz2
    rw [Int.add_mul, Int.add_mul]
    have hsame : (z.num * x.den) * (z.den * y.den) = (z.num * y.den) * (z.den * x.den) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (x.den : Int) (z.den : Int),
          Int.mul_left_comm (y.den : Int) (z.den : Int), Int.mul_comm (x.den : Int) (y.den : Int)]
    have hl : (x.num * z.den) * (z.den * y.den) = (x.num * y.den) * (z.den * z.den) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (y.den : Int) (z.den : Int),
          Int.mul_comm (z.den : Int) (y.den : Int), Int.mul_left_comm (z.den : Int) (y.den : Int),
          ← Int.mul_assoc]
    have hr : (y.num * z.den) * (z.den * x.den) = (y.num * x.den) * (z.den * z.den) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (x.den : Int) (z.den : Int),
          Int.mul_comm (z.den : Int) (x.den : Int), Int.mul_left_comm (z.den : Int) (x.den : Int),
          ← Int.mul_assoc]
    rw [hsame, hl, hr]
    exact Int.add_le_add_left hm _
  mul_nonneg := fun a b => Quotient.inductionOn₂ a b fun x y hx hy => by
    change qLeRaw ⟨0, 1, Nat.zero_lt_one⟩ x at hx
    change qLeRaw ⟨0, 1, Nat.zero_lt_one⟩ y at hy
    change qLeRaw ⟨0, 1, Nat.zero_lt_one⟩ (qMulRaw x y)
    unfold qLeRaw qMulRaw at *
    dsimp only at *
    have hx' : 0 ≤ x.num := by omega
    have hy' : 0 ≤ y.num := by omega
    have hxy : 0 ≤ x.num * y.num := Int.mul_nonneg hx' hy'
    omega

/-! ## 2. Finite-Dimensional Vectors, Operators, Cauchy-Schwarz & Schur's Test -/

def dot (n : Nat) (u v : Nat → F) : F := fSum n (fun i => u i ⊠ v i)
def normSq (n : Nat) (u : Nat → F) : F := dot n u u
def vecSum (n : Nat) (u : Nat → F) : F := fSum n u
def matVec (n : Nat) (K : Nat → Nat → F) (u : Nat → F) (i : Nat) : F :=
  fSum n (fun j => K i j ⊠ u j)
def quadForm (n : Nat) (K : Nat → Nat → F) (u : Nat → F) : F := dot n u (matVec n K u)
def bilinForm (n : Nat) (K : Nat → Nat → F) (u v : Nat → F) : F := dot n u (matVec n K v)

def matPowAct (n : Nat) (K : Nat → Nat → F) : Nat → (Nat → F) → (Nat → F)
  | 0, u => u
  | N + 1, u => matVec n K (matPowAct n K N u)

theorem normSq_nonneg (n : Nat) (u : Nat → F) : f0 ≤ᶠ normSq n u :=
  fSum_nonneg (fun i _ => sq_nonneg (u i))

theorem dot_comm (n : Nat) (u v : Nat → F) : dot n u v = dot n v u :=
  fSum_congr (fun i _ => mul_comm (u i) (v i))

theorem dot_add_left (n : Nat) (u v w : Nat → F) :
    dot n (fun i => u i ⊞ v i) w = dot n u w ⊞ dot n v w := by
  unfold dot
  rw [← fSum_add]
  exact fSum_congr (fun i _ => right_distrib (u i) (v i) (w i))

theorem dot_add_right (n : Nat) (u v w : Nat → F) :
    dot n u (fun i => v i ⊞ w i) = dot n u v ⊞ dot n u w := by
  rw [dot_comm, dot_add_left, dot_comm n v u, dot_comm n w u]

theorem dot_smul_left (n : Nat) (c : F) (u v : Nat → F) :
    dot n (fun i => c ⊠ u i) v = c ⊠ dot n u v := by
  unfold dot
  rw [← fSum_mul_left]
  exact fSum_congr (fun i _ => mul_assoc c (u i) (v i))

theorem dot_smul_right (n : Nat) (c : F) (u v : Nat → F) :
    dot n u (fun i => c ⊠ v i) = c ⊠ dot n u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem normSq_smul (n : Nat) (c : F) (u : Nat → F) :
    normSq n (fun i => c ⊠ u i) = fSq c ⊠ normSq n u := by
  unfold normSq
  rw [dot_smul_left, dot_smul_right, ← mul_assoc]
  rfl

theorem normSq_add_orth (n : Nat) (u v : Nat → F) (horth : dot n u v = f0) :
    normSq n (fun i => u i ⊞ v i) = normSq n u ⊞ normSq n v := by
  unfold normSq
  rw [dot_add_left, dot_add_right, dot_add_right, horth, dot_comm n v u, horth, add_zero, zero_add]

theorem matVec_add (n : Nat) (K : Nat → Nat → F) (u v : Nat → F) (i : Nat) :
    matVec n K (fun j => u j ⊞ v j) i = matVec n K u i ⊞ matVec n K v i := by
  unfold matVec
  rw [← fSum_add]
  exact fSum_congr (fun j _ => left_distrib (K i j) (u j) (v j))

theorem matVec_smul (n : Nat) (K : Nat → Nat → F) (c : F) (u : Nat → F) (i : Nat) :
    matVec n K (fun j => c ⊠ u j) i = c ⊠ matVec n K u i := by
  unfold matVec
  rw [← fSum_mul_left]
  exact fSum_congr (fun j _ => by rw [← mul_assoc, mul_comm (K i j) c, mul_assoc])

theorem matVec_symm {n : Nat} {K : Nat → Nat → F}
    (hsym : ∀ i j, i < n → j < n → K i j = K j i) (u v : Nat → F) :
    dot n u (matVec n K v) = dot n (matVec n K u) v := by
  unfold dot matVec
  calc fSum n (fun i => u i ⊠ fSum n (fun j => K i j ⊠ v j))
      = fSum n (fun i => fSum n (fun j => u i ⊠ (K i j ⊠ v j))) :=
        fSum_congr (fun i _ => (fSum_mul_left n (u i) _).symm)
    _ = fSum n (fun j => fSum n (fun i => u i ⊠ (K i j ⊠ v j))) := fSum_swap n n _
    _ = fSum n (fun j => fSum n (fun i => (K j i ⊠ u i) ⊠ v j)) :=
        fSum_congr (fun j hj => fSum_congr (fun i hi => by
          rw [hsym i j hi hj, ← mul_assoc, mul_comm (u i) (K j i)]))
    _ = fSum n (fun j => fSum n (fun i => K j i ⊠ u i) ⊠ v j) :=
        fSum_congr (fun j _ => fSum_mul_right n _ (v j))

theorem matPowAct_symm {n : Nat} {K : Nat → Nat → F}
    (hsym : ∀ i j, i < n → j < n → K i j = K j i) :
    ∀ N u v, dot n u (matPowAct n K N v) = dot n (matPowAct n K N u) v
  | 0, u, v => rfl
  | N + 1, u, v => by
    simp only [matPowAct]
    rw [matVec_symm hsym, matPowAct_symm hsym N]
    have hcomm : ∀ M w i, i < n → matVec n K (matPowAct n K M w) i = matPowAct n K M (matVec n K w) i := by
      intro M
      induction M with
      | zero => intro w i _; rfl
      | succ k ih =>
        intro w i hi
        simp only [matPowAct]
        exact fSum_congr (fun j hj => by rw [ih w j hj])
    exact fSum_congr (fun i hi => by rw [hcomm N u i hi])

/-- Exact algebraic Lagrange-identity proof of Cauchy-Schwarz over any OrderedField. -/
theorem cauchy_schwarz_sq (n : Nat) (u v : Nat → F) :
    fSq (dot n u v) ≤ᶠ normSq n u ⊠ normSq n v := by
  have hlag : normSq n u ⊠ normSq n v ⊟ fSq (dot n u v) =
      fSum n (fun i => fSum n (fun j => (u i ⊠ v j ⊟ u j ⊠ v i) ⊠ (u i ⊠ v j))) := by
    have h1 : fSum n (fun i => fSum n (fun j => (u i ⊠ v j) ⊠ (u i ⊠ v j))) =
        normSq n u ⊠ normSq n v := by
      unfold normSq dot
      calc fSum n (fun i => fSum n (fun j => (u i ⊠ v j) ⊠ (u i ⊠ v j)))
          = fSum n (fun i => fSum n (fun j => (u i ⊠ u i) ⊠ (v j ⊠ v j))) :=
            fSum_congr (fun i _ => fSum_congr (fun j _ => by
              rw [mul_assoc, ← mul_assoc (v j) (u i) (v j), mul_comm (v j) (u i),
                  mul_assoc (u i) (v j) (v j), ← mul_assoc]))
        _ = fSum n (fun i => (u i ⊠ u i) ⊠ fSum n (fun j => v j ⊠ v j)) :=
            fSum_congr (fun i _ => fSum_mul_left n _ _)
        _ = fSum n (fun i => u i ⊠ u i) ⊠ fSum n (fun j => v j ⊠ v j) :=
            fSum_mul_right n _ _
    have h2 : fSum n (fun i => fSum n (fun j => (u j ⊠ v i) ⊠ (u i ⊠ v j))) =
        fSq (dot n u v) := by
      unfold fSq dot
      calc fSum n (fun i => fSum n (fun j => (u j ⊠ v i) ⊠ (u i ⊠ v j)))
          = fSum n (fun i => fSum n (fun j => (u i ⊠ v i) ⊠ (u j ⊠ v j))) :=
            fSum_congr (fun i _ => fSum_congr (fun j _ => by
              rw [mul_comm (u j) (v i), mul_assoc, ← mul_assoc (u j) (u i) (v j),
                  mul_comm (u j) (u i), mul_assoc (u i) (u j) (v j), ← mul_assoc,
                  mul_comm (v i) (u i)]))
        _ = fSum n (fun i => (u i ⊠ v i) ⊠ fSum n (fun j => u j ⊠ v j)) :=
            fSum_congr (fun i _ => fSum_mul_left n _ _)
        _ = fSum n (fun i => u i ⊠ v i) ⊠ fSum n (fun j => u j ⊠ v j) :=
            fSum_mul_right n _ _
    rw [← h1, ← h2]
    symm
    calc fSum n (fun i => fSum n (fun j => (u i ⊠ v j ⊟ u j ⊠ v i) ⊠ (u i ⊠ v j)))
        = fSum n (fun i => fSum n (fun j =>
            (u i ⊠ v j) ⊠ (u i ⊠ v j) ⊟ (u j ⊠ v i) ⊠ (u i ⊠ v j))) :=
          fSum_congr (fun i _ => fSum_congr (fun j _ => right_distrib_sub _ _ _))
      _ = fSum n (fun i => fSum n (fun j => (u i ⊠ v j) ⊠ (u i ⊠ v j)) ⊟
            fSum n (fun j => (u j ⊠ v i) ⊠ (u i ⊠ v j))) :=
          fSum_congr (fun i _ => fSum_sub n _ _)
      _ = _ := fSum_sub n _ _
  have hsym : fSum n (fun i => fSum n (fun j => (u i ⊠ v j ⊟ u j ⊠ v i) ⊠ (u i ⊠ v j))) =
      fSum n (fun i => fSum n (fun j => (u j ⊠ v i ⊟ u i ⊠ v j) ⊠ (u j ⊠ v i))) :=
    fSum_swap n n _
  have h2sq : f2 ⊠ (normSq n u ⊠ normSq n v ⊟ fSq (dot n u v)) =
      fSum n (fun i => fSum n (fun j => fSq (u i ⊠ v j ⊟ u j ⊠ v i))) := by
    unfold f2
    rw [right_distrib, one_mul, hlag]
    have hcomb : ∀ i j, fSq (u i ⊠ v j ⊟ u j ⊠ v i) =
        (u i ⊠ v j ⊟ u j ⊠ v i) ⊠ (u i ⊠ v j) ⊞ (u j ⊠ v i ⊟ u i ⊠ v j) ⊠ (u j ⊠ v i) := fun i j => by
      unfold fSq
      rw [left_distrib_sub]
      have hneg : fNeg ((u i ⊠ v j ⊟ u j ⊠ v i) ⊠ (u j ⊠ v i)) =
          (u j ⊠ v i ⊟ u i ⊠ v j) ⊠ (u j ⊠ v i) := by
        rw [← neg_mul]
        congr 1
        show fNeg (u i ⊠ v j ⊞ fNeg (u j ⊠ v i)) = u j ⊠ v i ⊞ fNeg (u i ⊠ v j)
        rw [neg_add, neg_neg, add_comm]
      exact congrArg (fAdd _) hneg
    have hinner : ∀ i, fSum n (fun j => fSq (u i ⊠ v j ⊟ u j ⊠ v i)) =
        fSum n (fun j => (u i ⊠ v j ⊟ u j ⊠ v i) ⊠ (u i ⊠ v j)) ⊞
        fSum n (fun j => (u j ⊠ v i ⊟ u i ⊠ v j) ⊠ (u j ⊠ v i)) := fun i => by
      rw [← fSum_add]
      exact fSum_congr (fun j _ => hcomb i j)
    rw [fSum_congr (fun i _ => hinner i), fSum_add, ← hsym]
  have hnn : f0 ≤ᶠ f2 ⊠ (normSq n u ⊠ normSq n v ⊟ fSq (dot n u v)) := by
    rw [h2sq]
    exact fSum_nonneg (fun i _ => fSum_nonneg (fun j _ => sq_nonneg _))
  have hsub : f0 ≤ᶠ normSq n u ⊠ normSq n v ⊟ fSq (dot n u v) := by
    apply le_of_mul_le_mul_left zero_lt_two
    rw [mul_zero]
    exact hnn
  exact le_of_sub_nonneg hsub

/-- Weighted Cauchy-Schwarz: (∑ w_j a_j)^2 ≤ (∑ w_j) (∑ w_j a_j^2) for w_j ≥ 0. -/
theorem weighted_cs_sq {n : Nat} {w a : Nat → F} (hw : ∀ j, j < n → f0 ≤ᶠ w j) :
    fSq (fSum n (fun j => w j ⊠ a j)) ≤ᶠ fSum n w ⊠ fSum n (fun j => w j ⊠ fSq (a j)) := by
  have hlag : fSum n w ⊠ fSum n (fun j => w j ⊠ fSq (a j)) ⊟ fSq (fSum n (fun j => w j ⊠ a j)) =
      fSum n (fun i => fSum n (fun j => (w i ⊠ w j) ⊠ (a j ⊠ (a j ⊟ a i)))) := by
    have h1 : fSum n (fun i => fSum n (fun j => (w i ⊠ w j) ⊠ (a j ⊠ a j))) =
        fSum n w ⊠ fSum n (fun j => w j ⊠ fSq (a j)) := by
      calc fSum n (fun i => fSum n (fun j => (w i ⊠ w j) ⊠ (a j ⊠ a j)))
          = fSum n (fun i => fSum n (fun j => w i ⊠ (w j ⊠ fSq (a j)))) :=
            fSum_congr (fun i _ => fSum_congr (fun j _ => mul_assoc _ _ _))
        _ = fSum n (fun i => w i ⊠ fSum n (fun j => w j ⊠ fSq (a j))) :=
            fSum_congr (fun i _ => fSum_mul_left n _ _)
        _ = fSum n w ⊠ fSum n (fun j => w j ⊠ fSq (a j)) := fSum_mul_right n _ _
    have h2 : fSum n (fun i => fSum n (fun j => (w i ⊠ w j) ⊠ (a j ⊠ a i))) =
        fSq (fSum n (fun j => w j ⊠ a j)) := by
      unfold fSq
      calc fSum n (fun i => fSum n (fun j => (w i ⊠ w j) ⊠ (a j ⊠ a i)))
          = fSum n (fun i => fSum n (fun j => (w i ⊠ a i) ⊠ (w j ⊠ a j))) :=
            fSum_congr (fun i _ => fSum_congr (fun j _ => by
              rw [mul_comm (a j) (a i), mul_assoc, ← mul_assoc (w j) (a i) (a j),
                  mul_comm (w j) (a i), mul_assoc (a i) (w j) (a j), ← mul_assoc]))
        _ = fSum n (fun i => (w i ⊠ a i) ⊠ fSum n (fun j => w j ⊠ a j)) :=
            fSum_congr (fun i _ => fSum_mul_left n _ _)
        _ = _ := fSum_mul_right n _ _
    rw [← h1, ← h2]
    symm
    calc fSum n (fun i => fSum n (fun j => (w i ⊠ w j) ⊠ (a j ⊠ (a j ⊟ a i))))
        = fSum n (fun i => fSum n (fun j =>
            (w i ⊠ w j) ⊠ (a j ⊠ a j) ⊟ (w i ⊠ w j) ⊠ (a j ⊠ a i))) :=
          fSum_congr (fun i _ => fSum_congr (fun j _ => by rw [left_distrib_sub, left_distrib_sub]))
      _ = fSum n (fun i => fSum n (fun j => (w i ⊠ w j) ⊠ (a j ⊠ a j)) ⊟
            fSum n (fun j => (w i ⊠ w j) ⊠ (a j ⊠ a i))) :=
          fSum_congr (fun i _ => fSum_sub n _ _)
      _ = _ := fSum_sub n _ _
  have hsym : fSum n (fun i => fSum n (fun j => (w i ⊠ w j) ⊠ (a j ⊠ (a j ⊟ a i)))) =
      fSum n (fun i => fSum n (fun j => (w i ⊠ w j) ⊠ (a i ⊠ (a i ⊟ a j)))) := by
    rw [fSum_swap]
    exact fSum_congr (fun i _ => fSum_congr (fun j _ => by rw [mul_comm (w j) (w i)]))
  have h2 : f2 ⊠ (fSum n w ⊠ fSum n (fun j => w j ⊠ fSq (a j)) ⊟ fSq (fSum n (fun j => w j ⊠ a j))) =
      fSum n (fun i => fSum n (fun j => (w i ⊠ w j) ⊠ fSq (a j ⊟ a i))) := by
    unfold f2
    rw [right_distrib, one_mul, hlag]
    have hcomb : ∀ i j, (w i ⊠ w j) ⊠ fSq (a j ⊟ a i) =
        (w i ⊠ w j) ⊠ (a j ⊠ (a j ⊟ a i)) ⊞ (w i ⊠ w j) ⊠ (a i ⊠ (a i ⊟ a j)) := fun i j => by
      rw [← left_distrib]
      congr 1
      unfold fSq
      rw [right_distrib_sub]
      have hneg : fNeg (a i ⊠ (a j ⊟ a i)) = a i ⊠ (a i ⊟ a j) := by
        rw [← mul_neg]
        congr 1
        show fNeg (a j ⊞ fNeg (a i)) = a i ⊞ fNeg (a j)
        rw [neg_add, neg_neg, add_comm]
      exact congrArg (fAdd _) hneg
    have hinner : ∀ i, fSum n (fun j => (w i ⊠ w j) ⊠ fSq (a j ⊟ a i)) =
      fSum n (fun j => (w i ⊠ w j) ⊠ (a j ⊠ (a j ⊟ a i))) ⊞
      fSum n (fun j => (w i ⊠ w j) ⊠ (a i ⊠ (a i ⊟ a j))) := fun i => by
      rw [← fSum_add]
      exact fSum_congr (fun j _ => hcomb i j)
    rw [fSum_congr (fun i _ => hinner i), fSum_add, ← hsym]
  have hnn : f0 ≤ᶠ f2 ⊠ (fSum n w ⊠ fSum n (fun j => w j ⊠ fSq (a j)) ⊟ fSq (fSum n (fun j => w j ⊠ a j))) := by
    rw [h2]
    exact fSum_nonneg (fun i hi => fSum_nonneg (fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)))
  have hsub : f0 ≤ᶠ fSum n w ⊠ fSum n (fun j => w j ⊠ fSq (a j)) ⊟ fSq (fSum n (fun j => w j ⊠ a j)) := by
    apply le_of_mul_le_mul_left zero_lt_two
    rw [mul_zero]
    exact hnn
  exact le_of_sub_nonneg hsub

/-- Lemma 2.1 (Schur's test): Any symmetric nonnegative kernel with constant row sum R
    satisfies ‖Ku‖² ≤ R² ‖u‖². -/
theorem schur_test_sq {n : Nat} {K : Nat → Nat → F} {R : F}
    (hsym : ∀ i j, i < n → j < n → K i j = K j i)
    (hnn : ∀ i j, i < n → j < n → f0 ≤ᶠ K i j)
    (hrow : ∀ i, i < n → fSum n (fun j => K i j) = R)
    (u : Nat → F) :
    normSq n (matVec n K u) ≤ᶠ fSq R ⊠ normSq n u := by
  cases n with
  | zero =>
    unfold normSq dot fSum
    rw [mul_zero]
    exact le_refl f0
  | succ m =>
    let N := m + 1
    have hstep1 : normSq N (matVec N K u) ≤ᶠ
        fSum N (fun i => R ⊠ fSum N (fun j => K i j ⊠ fSq (u j))) := by
      unfold normSq dot
      apply fSum_le_fSum
      intro i hi
      have hcs := weighted_cs_sq (n := N) (w := fun j => K i j) (a := u) (fun j hj => hnn i j hi hj)
      rw [hrow i hi] at hcs
      exact hcs
    have hstep2 : fSum N (fun i => R ⊠ fSum N (fun j => K i j ⊠ fSq (u j))) = fSq R ⊠ normSq N u := by
      rw [fSum_mul_left, fSum_swap]
      have hcol : ∀ j, j < N → fSum N (fun i => K i j ⊠ fSq (u j)) = R ⊠ fSq (u j) := fun j hj => by
        rw [fSum_mul_right]
        have hsum : fSum N (fun i => K i j) = R := by
          rw [fSum_congr (fun i hi => hsym i j hi hj)]
          exact hrow j hj
        rw [hsum]
      rw [fSum_congr hcol, fSum_mul_left, ← mul_assoc]
      rfl
    rw [← hstep2]
    exact hstep1

/-! ## 3. Decoupled Z_2^L Transfer Kernel: Inductive vs. Hamming Equivalence -/

/-- MSB-recursive decoupled transfer kernel on {0, ..., 2^L - 1}. -/
def decKer : Nat → F → F → Nat → Nat → F
  | 0, _, _, _, _ => f1
  | L + 1, p, q, σ, τ =>
      (if (σ / 2 ^ L) % 2 = (τ / 2 ^ L) % 2 then p else q) ⊠
      decKer L p q (σ % 2 ^ L) (τ % 2 ^ L)

/-- Hamming distance between the L-bit representations of σ and τ. -/
def hammingDist : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | L + 1, σ, τ =>
      (if (σ / 2 ^ L) % 2 = (τ / 2 ^ L) % 2 then 0 else 1) +
      hammingDist L (σ % 2 ^ L) (τ % 2 ^ L)

theorem hammingDist_le (L σ τ : Nat) : hammingDist L σ τ ≤ L := by
  induction L generalizing σ τ with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [hammingDist]
    have h := ih (σ % 2 ^ k) (τ % 2 ^ k)
    split <;> omega

/-- Direct Hamming-distance definition of the decoupled kernel. -/
def decKerHamming (L : Nat) (p q : F) (σ τ : Nat) : F :=
  fPow p (L - hammingDist L σ τ) ⊠ fPow q (hammingDist L σ τ)

/-- Theorem: The MSB-recursive kernel and direct Hamming-distance product kernel coincide identically. -/
theorem decKer_eq_hamming (L : Nat) (p q : F) (σ τ : Nat) :
    decKer L p q σ τ = decKerHamming L p q σ τ := by
  induction L generalizing σ τ with
  | zero =>
    simp [decKer, decKerHamming, hammingDist, fPow, one_mul]
  | succ k ih =>
    simp only [decKer, decKerHamming, hammingDist]
    rw [ih (σ % 2 ^ k) (τ % 2 ^ k)]
    unfold decKerHamming
    have hle := hammingDist_le k (σ % 2 ^ k) (τ % 2 ^ k)
    split
    · have hsub : k + 1 - hammingDist k (σ % 2 ^ k) (τ % 2 ^ k) =
          (k - hammingDist k (σ % 2 ^ k) (τ % 2 ^ k)) + 1 := by omega
      rw [Nat.zero_add, hsub]
      simp only [fPow]
      rw [← mul_assoc, mul_comm p (fPow p _)]
    · have hsub : k + 1 - (1 + hammingDist k (σ % 2 ^ k) (τ % 2 ^ k)) =
          k - hammingDist k (σ % 2 ^ k) (τ % 2 ^ k) := by omega
      have hadd : 1 + hammingDist k (σ % 2 ^ k) (τ % 2 ^ k) =
          hammingDist k (σ % 2 ^ k) (τ % 2 ^ k) + 1 := by omega
      rw [hsub, hadd]
      simp only [fPow]
      rw [mul_comm q, mul_assoc]

theorem decKer_symm (L : Nat) (p q : F) (σ τ : Nat) :
    decKer L p q σ τ = decKer L p q τ σ := by
  induction L generalizing σ τ with
  | zero => rfl
  | succ k ih =>
    simp only [decKer]
    rw [ih (σ % 2 ^ k) (τ % 2 ^ k)]
    by_cases h : (σ / 2 ^ k) % 2 = (τ / 2 ^ k) % 2
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd h.symm hn)]
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h), ite_eq_right_iff.mpr (fun hp => absurd hp (Ne.symm h))]

theorem decKer_nonneg (L : Nat) {p q : F} (hp : f0 ≤ᶠ p) (hq : f0 ≤ᶠ q) (σ τ : Nat) :
    f0 ≤ᶠ decKer L p q σ τ := by
  induction L generalizing σ τ with
  | zero => exact zero_le_one
  | succ k ih =>
    simp only [decKer]
    apply mul_nonneg _ (ih _ _)
    split
    · exact hp
    · exact hq

private theorem pow2_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by omega)

private theorem div_pow2_low {k i : Nat} (hi : i < 2 ^ k) : (i / 2 ^ k) % 2 = 0 := by
  rw [Nat.div_eq_of_lt hi]

private theorem mod_pow2_low {k i : Nat} (hi : i < 2 ^ k) : i % 2 ^ k = i :=
  Nat.mod_eq_of_lt hi

private theorem div_pow2_high {k i : Nat} (hi : i < 2 ^ k) : ((2 ^ k + i) / 2 ^ k) % 2 = 1 := by
  have hpos := pow2_pos k
  have hdiv : (2 ^ k + i) / 2 ^ k = i / 2 ^ k + 1 := Nat.add_div_left i hpos
  rw [hdiv, Nat.div_eq_of_lt hi]

private theorem mod_pow2_high {k i : Nat} (hi : i < 2 ^ k) : (2 ^ k + i) % 2 ^ k = i := by
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi]

theorem decKer_succ_low_low {L i j : Nat} (p q : F) (hi : i < 2 ^ L) (hj : j < 2 ^ L) :
    decKer (L + 1) p q i j = p ⊠ decKer L p q i j := by
  simp [decKer, div_pow2_low hi, div_pow2_low hj, mod_pow2_low hi, mod_pow2_low hj]

theorem decKer_succ_low_high {L i j : Nat} (p q : F) (hi : i < 2 ^ L) (hj : j < 2 ^ L) :
    decKer (L + 1) p q i (2 ^ L + j) = q ⊠ decKer L p q i j := by
  simp [decKer, div_pow2_low hi, div_pow2_high hj, mod_pow2_low hi, mod_pow2_high hj]

theorem decKer_succ_high_low {L i j : Nat} (p q : F) (hi : i < 2 ^ L) (hj : j < 2 ^ L) :
    decKer (L + 1) p q (2 ^ L + i) j = q ⊠ decKer L p q i j := by
  simp [decKer, div_pow2_high hi, div_pow2_low hj, mod_pow2_high hi, mod_pow2_low hj]

theorem decKer_succ_high_high {L i j : Nat} (p q : F) (hi : i < 2 ^ L) (hj : j < 2 ^ L) :
    decKer (L + 1) p q (2 ^ L + i) (2 ^ L + j) = p ⊠ decKer L p q i j := by
  simp [decKer, div_pow2_high hi, div_pow2_high hj, mod_pow2_high hi, mod_pow2_high hj]

/-- Constant row sum Z^L for every extent L and every configuration σ < 2^L. -/
theorem decKer_rowSum (L : Nat) (p q : F) :
    ∀ σ, σ < 2 ^ L → fSum (2 ^ L) (fun τ => decKer L p q σ τ) = fPow (p ⊞ q) L := by
  induction L with
  | zero =>
    intro σ _
    simp [decKer, fSum, fPow, zero_add]
  | succ k ih =>
    intro σ hσ
    rw [fSum_pow2_succ]
    by_cases hlow : σ < 2 ^ k
    · have h1 : fSum (2 ^ k) (fun τ => decKer (k + 1) p q σ τ) =
          p ⊠ fPow (p ⊞ q) k := by
        rw [fSum_congr (fun τ hτ => decKer_succ_low_low p q hlow hτ), fSum_mul_left, ih σ hlow]
      have h2 : fSum (2 ^ k) (fun τ => decKer (k + 1) p q σ (2 ^ k + τ)) =
          q ⊠ fPow (p ⊞ q) k := by
        rw [fSum_congr (fun τ hτ => decKer_succ_low_high p q hlow hτ), fSum_mul_left, ih σ hlow]
      rw [h1, h2, ← right_distrib, mul_comm]
      rfl
    · have hσ' : σ = 2 ^ k + (σ - 2 ^ k) := by omega
      have hrem : σ - 2 ^ k < 2 ^ k := by
        have hp2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
      rw [hσ']
      have h1 : fSum (2 ^ k) (fun τ => decKer (k + 1) p q (2 ^ k + (σ - 2 ^ k)) τ) =
          q ⊠ fPow (p ⊞ q) k := by
        rw [fSum_congr (fun τ hτ => decKer_succ_high_low p q hrem hτ), fSum_mul_left, ih _ hrem]
      have h2 : fSum (2 ^ k) (fun τ => decKer (k + 1) p q (2 ^ k + (σ - 2 ^ k)) (2 ^ k + τ)) =
          p ⊠ fPow (p ⊞ q) k := by
        rw [fSum_congr (fun τ hτ => decKer_succ_high_high p q hrem hτ), fSum_mul_left, ih _ hrem]
      rw [h1, h2, ← right_distrib, add_comm q p, mul_comm]
      rfl

theorem decKer_const_eigen (L : Nat) (p q : F) (σ : Nat) (hσ : σ < 2 ^ L) :
    matVec (2 ^ L) (decKer L p q) (fun _ => f1) σ = fPow (p ⊞ q) L := by
  unfold matVec
  rw [fSum_congr (fun τ _ => mul_one _)]
  exact decKer_rowSum L p q σ hσ

/-! ## 4. Exact Extent-(L+1) Site-Splitting Identities & All-Beta Induction -/

def splitEven (L : Nat) (u : Nat → F) (i : Nat) : F := u i ⊞ u (2 ^ L + i)
def splitOdd (L : Nat) (u : Nat → F) (i : Nat) : F := u i ⊟ u (2 ^ L + i)

/-- Parallelogram identity for norms under the MSB split at extent L + 1:
    2 ‖u‖² = ‖p‖² + ‖m‖². -/
theorem site_split_normSq (L : Nat) (u : Nat → F) :
    f2 ⊠ normSq (2 ^ (L + 1)) u =
      normSq (2 ^ L) (splitEven L u) ⊞ normSq (2 ^ L) (splitOdd L u) := by
  unfold normSq dot splitEven splitOdd
  rw [fSum_pow2_succ, ← fSum_add, ← fSum_mul_left, ← fSum_add]
  apply fSum_congr
  intro i _
  let a := u i
  let b := u (2 ^ L + i)
  show f2 ⊠ (a ⊠ a ⊞ b ⊠ b) = (a ⊞ b) ⊠ (a ⊞ b) ⊞ (a ⊟ b) ⊠ (a ⊟ b)
  have hp : (a ⊞ b) ⊠ (a ⊞ b) = (a ⊠ a ⊞ b ⊠ b) ⊞ f2 ⊠ (a ⊠ b) := by
    calc (a ⊞ b) ⊠ (a ⊞ b)
        = (a ⊠ a ⊞ b ⊠ a) ⊞ (a ⊠ b ⊞ b ⊠ b) := by rw [left_distrib, right_distrib, right_distrib]
      _ = (a ⊠ a ⊞ a ⊠ b) ⊞ (a ⊠ b ⊞ b ⊠ b) := by rw [mul_comm b a]
      _ = a ⊠ a ⊞ (a ⊠ b ⊞ (a ⊠ b ⊞ b ⊠ b)) := by rw [add_assoc]
      _ = a ⊠ a ⊞ ((a ⊠ b ⊞ a ⊠ b) ⊞ b ⊠ b) := by rw [← add_assoc (a ⊠ b)]
      _ = a ⊠ a ⊞ (b ⊠ b ⊞ (a ⊠ b ⊞ a ⊠ b)) := by rw [add_comm (a ⊠ b ⊞ a ⊠ b)]
      _ = (a ⊠ a ⊞ b ⊠ b) ⊞ f2 ⊠ (a ⊠ b) := by
          rw [← add_assoc]; congr 1; unfold f2; rw [right_distrib, one_mul]
  have hm : (a ⊟ b) ⊠ (a ⊟ b) = (a ⊠ a ⊞ b ⊠ b) ⊟ f2 ⊠ (a ⊠ b) := by
    calc (a ⊟ b) ⊠ (a ⊟ b)
        = (a ⊟ b) ⊠ a ⊟ (a ⊟ b) ⊠ b := left_distrib_sub _ _ _
      _ = (a ⊠ a ⊟ b ⊠ a) ⊟ (a ⊠ b ⊟ b ⊠ b) := by rw [right_distrib_sub, right_distrib_sub]
      _ = (a ⊠ a ⊞ fNeg (a ⊠ b)) ⊞ (fNeg (a ⊠ b) ⊞ b ⊠ b) := by
        rw [mul_comm b a]
        show (a ⊠ a ⊞ fNeg (a ⊠ b)) ⊞ fNeg (a ⊠ b ⊞ fNeg (b ⊠ b)) = _
        rw [neg_add, neg_neg]
      _ = a ⊠ a ⊞ (fNeg (a ⊠ b) ⊞ (fNeg (a ⊠ b) ⊞ b ⊠ b)) := by rw [add_assoc]
      _ = a ⊠ a ⊞ ((fNeg (a ⊠ b) ⊞ fNeg (a ⊠ b)) ⊞ b ⊠ b) := by rw [← add_assoc (fNeg (a ⊠ b))]
      _ = a ⊠ a ⊞ (b ⊠ b ⊞ (fNeg (a ⊠ b) ⊞ fNeg (a ⊠ b))) := by rw [add_comm (fNeg (a ⊠ b) ⊞ fNeg (a ⊠ b))]
      _ = (a ⊠ a ⊞ b ⊠ b) ⊞ fNeg (f2 ⊠ (a ⊠ b)) := by
        rw [← add_assoc]; congr 1
        unfold f2; rw [right_distrib, one_mul, neg_add]
  rw [hp, hm]
  show f2 ⊠ (a ⊠ a ⊞ b ⊠ b) =
    ((a ⊠ a ⊞ b ⊠ b) ⊞ f2 ⊠ (a ⊠ b)) ⊞ ((a ⊠ a ⊞ b ⊠ b) ⊞ fNeg (f2 ⊠ (a ⊠ b)))
  rw [add_assoc, ← add_assoc (f2 ⊠ (a ⊠ b)), add_comm (f2 ⊠ (a ⊠ b)) (a ⊠ a ⊞ b ⊠ b),
      add_assoc (a ⊠ a ⊞ b ⊠ b), add_right_neg, add_zero]
  unfold f2; rw [right_distrib, one_mul]

/-- The even split preserves mean zero from extent L + 1 down to extent L. -/
theorem site_split_sum_even (L : Nat) (u : Nat → F) :
    vecSum (2 ^ L) (splitEven L u) = vecSum (2 ^ (L + 1)) u := by
  unfold vecSum splitEven
  rw [fSum_add, fSum_pow2_succ]

/-- Exact block action of K_{L+1} on the low and high halves in terms of K_L p and K_L m. -/
theorem site_split_kernel_action (L : Nat) (p q : F) (u : Nat → F) (i : Nat) (hi : i < 2 ^ L) :
    (f2 ⊠ matVec (2 ^ (L + 1)) (decKer (L + 1) p q) u i =
      (p ⊞ q) ⊠ matVec (2 ^ L) (decKer L p q) (splitEven L u) i ⊞
      (p ⊟ q) ⊠ matVec (2 ^ L) (decKer L p q) (splitOdd L u) i) ∧
    (f2 ⊠ matVec (2 ^ (L + 1)) (decKer (L + 1) p q) u (2 ^ L + i) =
      (p ⊞ q) ⊠ matVec (2 ^ L) (decKer L p q) (splitEven L u) i ⊟
      (p ⊟ q) ⊠ matVec (2 ^ L) (decKer L p q) (splitOdd L u) i) := by
  let Ku0 := matVec (2 ^ L) (decKer L p q) u i
  let Ku1 := matVec (2 ^ L) (decKer L p q) (fun j => u (2 ^ L + j)) i
  have hlow : matVec (2 ^ (L + 1)) (decKer (L + 1) p q) u i = p ⊠ Ku0 ⊞ q ⊠ Ku1 := by
    unfold matVec
    rw [fSum_pow2_succ]
    congr 1
    · rw [fSum_congr (fun j hj => by rw [decKer_succ_low_low p q hi hj, mul_assoc]), fSum_mul_left]; rfl
    · rw [fSum_congr (fun j hj => by rw [decKer_succ_low_high p q hi hj, mul_assoc]), fSum_mul_left]; rfl
  have hhigh : matVec (2 ^ (L + 1)) (decKer (L + 1) p q) u (2 ^ L + i) = q ⊠ Ku0 ⊞ p ⊠ Ku1 := by
    unfold matVec
    rw [fSum_pow2_succ]
    congr 1
    · rw [fSum_congr (fun j hj => by rw [decKer_succ_high_low p q hi hj, mul_assoc]), fSum_mul_left]; rfl
    · rw [fSum_congr (fun j hj => by rw [decKer_succ_high_high p q hi hj, mul_assoc]), fSum_mul_left]; rfl
  have hKp : matVec (2 ^ L) (decKer L p q) (splitEven L u) i = Ku0 ⊞ Ku1 :=
    matVec_add (2 ^ L) (decKer L p q) u (fun j => u (2 ^ L + j)) i
  have hKm : matVec (2 ^ L) (decKer L p q) (splitOdd L u) i = Ku0 ⊟ Ku1 := by
    change fSum (2 ^ L) (fun j => decKer L p q i j ⊠ (u j ⊟ u (2 ^ L + j))) =
      fSum (2 ^ L) (fun j => decKer L p q i j ⊠ u j) ⊟
      fSum (2 ^ L) (fun j => decKer L p q i j ⊠ u (2 ^ L + j))
    rw [← fSum_sub]
    exact fSum_congr (fun j _ => left_distrib_sub _ _ _)
  rw [hlow, hhigh, hKp, hKm]
  refine And.intro ?_ ?_
  · calc f2 ⊠ (p ⊠ Ku0 ⊞ q ⊠ Ku1)
        = (p ⊠ Ku0 ⊞ p ⊠ Ku0) ⊞ (q ⊠ Ku1 ⊞ q ⊠ Ku1) := by
          unfold f2; rw [right_distrib, one_mul, add_assoc, ← add_assoc (q ⊠ Ku1) (p ⊠ Ku0),
            add_comm (q ⊠ Ku1) (p ⊠ Ku0), add_assoc (p ⊠ Ku0), ← add_assoc]
      _ = ((p ⊠ Ku0 ⊞ q ⊠ Ku0) ⊞ (p ⊠ Ku1 ⊞ q ⊠ Ku1)) ⊞
          ((p ⊠ Ku0 ⊟ q ⊠ Ku0) ⊞ (fNeg (p ⊠ Ku1) ⊞ q ⊠ Ku1)) := by
          have t1 : (p ⊠ Ku0 ⊞ q ⊠ Ku0) ⊞ (p ⊠ Ku0 ⊟ q ⊠ Ku0) = p ⊠ Ku0 ⊞ p ⊠ Ku0 := by
            rw [add_assoc, ← add_assoc (q ⊠ Ku0) (p ⊠ Ku0), add_comm (q ⊠ Ku0) (p ⊠ Ku0),
                add_assoc (p ⊠ Ku0), add_right_neg, add_zero]
          have t2 : (p ⊠ Ku1 ⊞ q ⊠ Ku1) ⊞ (fNeg (p ⊠ Ku1) ⊞ q ⊠ Ku1) = q ⊠ Ku1 ⊞ q ⊠ Ku1 := by
            rw [add_assoc (p ⊠ Ku1), ← add_assoc (q ⊠ Ku1) (fNeg (p ⊠ Ku1)),
                add_comm (q ⊠ Ku1) (fNeg (p ⊠ Ku1)), add_assoc (fNeg (p ⊠ Ku1)),
                ← add_assoc (p ⊠ Ku1) (fNeg (p ⊠ Ku1)), add_right_neg, zero_add]
          rw [← t1, ← t2]
          let A := p ⊠ Ku0 ⊞ q ⊠ Ku0
          let B := p ⊠ Ku0 ⊟ q ⊠ Ku0
          let C := p ⊠ Ku1 ⊞ q ⊠ Ku1
          let E := fNeg (p ⊠ Ku1) ⊞ q ⊠ Ku1
          show (A ⊞ B) ⊞ (C ⊞ E) = (A ⊞ C) ⊞ (B ⊞ E)
          rw [add_assoc A B, ← add_assoc B C E, add_comm B C, add_assoc C B E, ← add_assoc A C]
      _ = (p ⊞ q) ⊠ (Ku0 ⊞ Ku1) ⊞ (p ⊟ q) ⊠ (Ku0 ⊟ Ku1) := by
          congr 1
          · rw [left_distrib, right_distrib, right_distrib]
          · rw [left_distrib_sub, right_distrib_sub, right_distrib_sub]
            congr 1
            show fNeg (p ⊠ Ku1) ⊞ q ⊠ Ku1 = fNeg (p ⊠ Ku1 ⊞ fNeg (q ⊠ Ku1))
            rw [neg_add, neg_neg]
  · calc f2 ⊠ (q ⊠ Ku0 ⊞ p ⊠ Ku1)
        = (q ⊠ Ku0 ⊞ q ⊠ Ku0) ⊞ (p ⊠ Ku1 ⊞ p ⊠ Ku1) := by
          unfold f2; rw [right_distrib, one_mul, add_assoc, ← add_assoc (p ⊠ Ku1) (q ⊠ Ku0),
            add_comm (p ⊠ Ku1) (q ⊠ Ku0), add_assoc (q ⊠ Ku0), ← add_assoc]
      _ = ((p ⊠ Ku0 ⊞ q ⊠ Ku0) ⊞ (p ⊠ Ku1 ⊞ q ⊠ Ku1)) ⊞
          ((fNeg (p ⊠ Ku0) ⊞ q ⊠ Ku0) ⊞ (p ⊠ Ku1 ⊟ q ⊠ Ku1)) := by
          have t1 : (p ⊠ Ku0 ⊞ q ⊠ Ku0) ⊞ (fNeg (p ⊠ Ku0) ⊞ q ⊠ Ku0) = q ⊠ Ku0 ⊞ q ⊠ Ku0 := by
            rw [add_assoc (p ⊠ Ku0), ← add_assoc (q ⊠ Ku0) (fNeg (p ⊠ Ku0)),
                add_comm (q ⊠ Ku0) (fNeg (p ⊠ Ku0)), add_assoc (fNeg (p ⊠ Ku0)),
                ← add_assoc (p ⊠ Ku0) (fNeg (p ⊠ Ku0)), add_right_neg, zero_add]
          have t2 : (p ⊠ Ku1 ⊞ q ⊠ Ku1) ⊞ (p ⊠ Ku1 ⊟ q ⊠ Ku1) = p ⊠ Ku1 ⊞ p ⊠ Ku1 := by
            rw [add_assoc, ← add_assoc (q ⊠ Ku1) (p ⊠ Ku1), add_comm (q ⊠ Ku1) (p ⊠ Ku1),
                add_assoc (p ⊠ Ku1), add_right_neg, add_zero]
          rw [← t1, ← t2]
          let A := p ⊠ Ku0 ⊞ q ⊠ Ku0
          let B := fNeg (p ⊠ Ku0) ⊞ q ⊠ Ku0
          let C := p ⊠ Ku1 ⊞ q ⊠ Ku1
          let E := p ⊠ Ku1 ⊟ q ⊠ Ku1
          show (A ⊞ B) ⊞ (C ⊞ E) = (A ⊞ C) ⊞ (B ⊞ E)
          rw [add_assoc A B, ← add_assoc B C E, add_comm B C, add_assoc C B E, ← add_assoc A C]
      _ = (p ⊞ q) ⊠ (Ku0 ⊞ Ku1) ⊟ (p ⊟ q) ⊠ (Ku0 ⊟ Ku1) := by
          congr 1
          · rw [left_distrib, right_distrib, right_distrib]
          · rw [left_distrib_sub, right_distrib_sub, right_distrib_sub]
            show (fNeg (p ⊠ Ku0) ⊞ q ⊠ Ku0) ⊞ (p ⊠ Ku1 ⊟ q ⊠ Ku1) =
              fNeg ((p ⊠ Ku0 ⊟ q ⊠ Ku0) ⊟ (p ⊠ Ku1 ⊟ q ⊠ Ku1))
            rw [neg_add, neg_neg, neg_add, neg_neg]

/-- Theorem (Exact Extent-(L+1) Operator-Norm Splitting Identity — fixing v1 Sec. 3 off-by-one):
    2 ‖K_{L+1} u‖² = Z² ‖K_L p‖² + D² ‖K_L m‖². -/
theorem site_split_kernel_normSq (L : Nat) (p q : F) (u : Nat → F) :
    f2 ⊠ normSq (2 ^ (L + 1)) (matVec (2 ^ (L + 1)) (decKer (L + 1) p q) u) =
      fSq (p ⊞ q) ⊠ normSq (2 ^ L) (matVec (2 ^ L) (decKer L p q) (splitEven L u)) ⊞
      fSq (p ⊟ q) ⊠ normSq (2 ^ L) (matVec (2 ^ L) (decKer L p q) (splitOdd L u)) := by
  have h2eq : f2 ⊠ (f2 ⊠ normSq (2 ^ (L + 1)) (matVec (2 ^ (L + 1)) (decKer (L + 1) p q) u)) =
      f2 ⊠ (fSq (p ⊞ q) ⊠ normSq (2 ^ L) (matVec (2 ^ L) (decKer L p q) (splitEven L u)) ⊞
            fSq (p ⊟ q) ⊠ normSq (2 ^ L) (matVec (2 ^ L) (decKer L p q) (splitOdd L u))) := by
    rw [← mul_assoc]
    have h4lhs : (f2 ⊠ f2) ⊠ normSq (2 ^ (L + 1)) (matVec (2 ^ (L + 1)) (decKer (L + 1) p q) u) =
        normSq (2 ^ (L + 1)) (fun i => f2 ⊠ matVec (2 ^ (L + 1)) (decKer (L + 1) p q) u i) :=
      (normSq_smul (2 ^ (L + 1)) f2 _).symm
    rw [h4lhs]
    unfold normSq dot
    rw [fSum_pow2_succ, ← fSum_add]
    rw [← fSum_mul_left, ← fSum_mul_left, ← fSum_add, ← fSum_mul_left]
    apply fSum_congr
    intro i hi
    dsimp only
    rcases site_split_kernel_action L p q u i hi with ⟨h0, h1⟩
    rw [h0, h1]
    let X := (p ⊞ q) ⊠ matVec (2 ^ L) (decKer L p q) (splitEven L u) i
    let Y := (p ⊟ q) ⊠ matVec (2 ^ L) (decKer L p q) (splitOdd L u) i
    show (X ⊞ Y) ⊠ (X ⊞ Y) ⊞ (X ⊟ Y) ⊠ (X ⊟ Y) =
      f2 ⊠ (fSq (p ⊞ q) ⊠ (matVec (2 ^ L) (decKer L p q) (splitEven L u) i ⊠
        matVec (2 ^ L) (decKer L p q) (splitEven L u) i) ⊞
      fSq (p ⊟ q) ⊠ (matVec (2 ^ L) (decKer L p q) (splitOdd L u) i ⊠
        matVec (2 ^ L) (decKer L p q) (splitOdd L u) i))
    have hpar : (X ⊞ Y) ⊠ (X ⊞ Y) ⊞ (X ⊟ Y) ⊠ (X ⊟ Y) = f2 ⊠ (X ⊠ X ⊞ Y ⊠ Y) := by
      have hp : (X ⊞ Y) ⊠ (X ⊞ Y) = (X ⊠ X ⊞ Y ⊠ Y) ⊞ f2 ⊠ (X ⊠ Y) := by
        calc (X ⊞ Y) ⊠ (X ⊞ Y)
            = (X ⊠ X ⊞ Y ⊠ X) ⊞ (X ⊠ Y ⊞ Y ⊠ Y) := by rw [left_distrib, right_distrib, right_distrib]
          _ = (X ⊠ X ⊞ X ⊠ Y) ⊞ (X ⊠ Y ⊞ Y ⊠ Y) := by rw [mul_comm Y X]
          _ = X ⊠ X ⊞ ((X ⊠ Y ⊞ X ⊠ Y) ⊞ Y ⊠ Y) := by rw [add_assoc, ← add_assoc (X ⊠ Y)]
          _ = (X ⊠ X ⊞ Y ⊠ Y) ⊞ f2 ⊠ (X ⊠ Y) := by
            rw [add_comm (X ⊠ Y ⊞ X ⊠ Y), ← add_assoc]
            congr 1; unfold f2; rw [right_distrib, one_mul]
      have hm : (X ⊟ Y) ⊠ (X ⊟ Y) = (X ⊠ X ⊞ Y ⊠ Y) ⊟ f2 ⊠ (X ⊠ Y) := by
        calc (X ⊟ Y) ⊠ (X ⊟ Y)
            = (X ⊠ X ⊟ Y ⊠ X) ⊟ (X ⊠ Y ⊟ Y ⊠ Y) := by rw [left_distrib_sub, right_distrib_sub, right_distrib_sub]
          _ = (X ⊠ X ⊞ fNeg (X ⊠ Y)) ⊞ (fNeg (X ⊠ Y) ⊞ Y ⊠ Y) := by
            rw [mul_comm Y X]
            show (X ⊠ X ⊞ fNeg (X ⊠ Y)) ⊞ fNeg (X ⊠ Y ⊞ fNeg (Y ⊠ Y)) = _
            rw [neg_add, neg_neg]
          _ = X ⊠ X ⊞ ((fNeg (X ⊠ Y) ⊞ fNeg (X ⊠ Y)) ⊞ Y ⊠ Y) := by rw [add_assoc, ← add_assoc (fNeg (X ⊠ Y))]
          _ = (X ⊠ X ⊞ Y ⊠ Y) ⊟ f2 ⊠ (X ⊠ Y) := by
            rw [add_comm (fNeg (X ⊠ Y) ⊞ fNeg (X ⊠ Y)), ← add_assoc]
            congr 1; unfold f2; rw [right_distrib, one_mul]
            exact (neg_add (X ⊠ Y) (X ⊠ Y)).symm
      rw [hp, hm]
      show ((X ⊠ X ⊞ Y ⊠ Y) ⊞ f2 ⊠ (X ⊠ Y)) ⊞ ((X ⊠ X ⊞ Y ⊠ Y) ⊞ fNeg (f2 ⊠ (X ⊠ Y))) = _
      rw [add_assoc, ← add_assoc (f2 ⊠ (X ⊠ Y)), add_comm (f2 ⊠ (X ⊠ Y)) (X ⊠ X ⊞ Y ⊠ Y),
          add_assoc (X ⊠ X ⊞ Y ⊠ Y), add_right_neg, add_zero]
      unfold f2; rw [right_distrib, one_mul]
    rw [hpar]
    congr 1
    have hX : X ⊠ X = fSq (p ⊞ q) ⊠ (matVec (2 ^ L) (decKer L p q) (splitEven L u) i ⊠
        matVec (2 ^ L) (decKer L p q) (splitEven L u) i) := fSq_mul _ _
    have hY : Y ⊠ Y = fSq (p ⊟ q) ⊠ (matVec (2 ^ L) (decKer L p q) (splitOdd L u) i ⊠
        matVec (2 ^ L) (decKer L p q) (splitOdd L u) i) := fSq_mul _ _
    rw [hX, hY]
  have hinv := congrArg (fMul (fInv f2)) h2eq
  rw [← mul_assoc (fInv f2), inv_mul_cancel two_ne_zero, one_mul] at hinv
  rw [← mul_assoc (fInv f2), inv_mul_cancel two_ne_zero, one_mul] at hinv
  exact hinv

/-- Theorem (All-Beta Uniform Fluctuation Contraction, L = 0):
    At extent L = 0, mean-zero u vanishes identically so K_0 u = 0. -/
theorem decKer_fluct_bound_zero (p q : F) (u : Nat → F) (hu : vecSum 1 u = f0) :
    normSq 1 (matVec 1 (decKer 0 p q) u) = f0 := by
  have hu0 : u 0 = f0 := by
    unfold vecSum at hu; rw [fSum_one] at hu; exact hu
  unfold normSq dot matVec decKer
  rw [fSum_one, fSum_one, one_mul, hu0, mul_zero]

/-- Theorem (All-Beta Uniform Fluctuation Contraction for Every Extent L ≥ 1):
    For ALL p, q ≥ 0 (covering BOTH β ≥ 0 and β < 0!), every extent L ≥ 1,
    and every mean-zero observable u (∑ u(σ) = 0),
    ‖K_L u‖² ≤ (D Z^{L-1})² ‖u‖²  (with Z = p+q, D = p-q).
    Proved purely by induction on L using Schur's test and site-splitting (no Kronecker spectrum). -/
theorem decKer_fluct_bound_all_L {p q : F} (hp : f0 ≤ᶠ p) (hq : f0 ≤ᶠ q) :
    ∀ L : Nat, ∀ u : Nat → F, vecSum (2 ^ (L + 1)) u = f0 →
      normSq (2 ^ (L + 1)) (matVec (2 ^ (L + 1)) (decKer (L + 1) p q) u) ≤ᶠ
        fSq ((p ⊟ q) ⊠ fPow (p ⊞ q) L) ⊠ normSq (2 ^ (L + 1)) u
  | 0, u, hu => by
    have hsplit := site_split_kernel_normSq 0 p q u
    have hpe : vecSum 1 (splitEven 0 u) = f0 := by
      rw [site_split_sum_even 0 u]; exact hu
    have hK0p : normSq 1 (matVec 1 (decKer 0 p q) (splitEven 0 u)) = f0 :=
      decKer_fluct_bound_zero p q (splitEven 0 u) hpe
    have hK0m : normSq 1 (matVec 1 (decKer 0 p q) (splitOdd 0 u)) = normSq 1 (splitOdd 0 u) := by
      unfold normSq dot matVec decKer
      rw [fSum_one, fSum_one, fSum_one, one_mul]
    rw [hK0p, mul_zero, zero_add, hK0m] at hsplit
    have hnorm := site_split_normSq 0 u
    have hp0 : normSq 1 (splitEven 0 u) = f0 := by
      have he0 : splitEven 0 u 0 = f0 := by
        unfold vecSum at hpe; rw [fSum_one] at hpe; exact hpe
      unfold normSq dot; rw [fSum_one, he0, mul_zero]
    rw [hp0, zero_add] at hnorm
    have hbound : f2 ⊠ normSq 2 (matVec 2 (decKer 1 p q) u) ≤ᶠ
        f2 ⊠ (fSq ((p ⊟ q) ⊠ fPow (p ⊞ q) 0) ⊠ normSq 2 u) := by
      rw [hsplit, ← mul_assoc, mul_comm f2, mul_assoc, hnorm]
      simp only [fPow, mul_one]
      exact le_refl _
    exact le_of_mul_le_mul_left zero_lt_two hbound
  | k + 1, u, hu => by
    let Z := p ⊞ q
    let D := p ⊟ q
    have hsplit := site_split_kernel_normSq (k + 1) p q u
    have hpe : vecSum (2 ^ (k + 1)) (splitEven (k + 1) u) = f0 := by
      rw [site_split_sum_even (k + 1) u]; exact hu
    have hIH := decKer_fluct_bound_all_L hp hq k (splitEven (k + 1) u) hpe
    have hSchur : normSq (2 ^ (k + 1)) (matVec (2 ^ (k + 1)) (decKer (k + 1) p q) (splitOdd (k + 1) u)) ≤ᶠ
        fSq (fPow Z (k + 1)) ⊠ normSq (2 ^ (k + 1)) (splitOdd (k + 1) u) :=
      schur_test_sq
        (fun i j _ _ => decKer_symm (k + 1) p q i j)
        (fun i j _ _ => decKer_nonneg (k + 1) hp hq i j)
        (fun i hi => decKer_rowSum (k + 1) p q i hi)
        (splitOdd (k + 1) u)
    have h1 := mul_le_mul_of_nonneg_left hIH (sq_nonneg Z)
    have h2 := mul_le_mul_of_nonneg_left hSchur (sq_nonneg D)
    have hcoef1 : fSq Z ⊠ fSq (D ⊠ fPow Z k) = fSq (D ⊠ fPow Z (k + 1)) := by
      rw [← fSq_mul]; congr 1
      simp only [fPow]
      rw [mul_comm Z, mul_assoc]
    have hcoef2 : fSq D ⊠ fSq (fPow Z (k + 1)) = fSq (D ⊠ fPow Z (k + 1)) :=
      (fSq_mul D (fPow Z (k + 1))).symm
    rw [← mul_assoc, hcoef1] at h1
    rw [← mul_assoc, hcoef2] at h2
    have hsum := add_le_add h1 h2
    rw [← hsplit, ← left_distrib, ← site_split_normSq (k + 1) u,
        ← mul_assoc, mul_comm (fSq (D ⊠ fPow Z (k + 1))) f2, mul_assoc] at hsum
    exact le_of_mul_le_mul_left zero_lt_two hsum

/-- Ratio form of the all-beta uniform contraction bound (valid for all p, q > 0 and all L ≥ 1):
    ‖K_L u‖² ≤ (|D|/Z)² · (Z^L)² ‖u‖²  (written identically as (D/Z)² (Z^L)² ‖u‖²). -/
theorem decKer_fluct_ratio_form {p q : F} (hp : f0 <ᶠ p) (hq : f0 <ᶠ q)
    (L : Nat) (hL : 1 ≤ L) (u : Nat → F) (hu : vecSum (2 ^ L) u = f0) :
    normSq (2 ^ L) (matVec (2 ^ L) (decKer L p q) u) ≤ᶠ
      fSq ((p ⊟ q) ⊘ (p ⊞ q)) ⊠ fSq (fPow (p ⊞ q) L) ⊠ normSq (2 ^ L) u := by
  cases L with
  | zero => omega
  | succ k =>
    have hZpos : f0 <ᶠ p ⊞ q := add_pos hp hq
    have hZne : p ⊞ q ≠ f0 := Ne.symm hZpos.2
    have hident : fSq ((p ⊟ q) ⊘ (p ⊞ q)) ⊠ fSq (fPow (p ⊞ q) (k + 1)) =
        fSq ((p ⊟ q) ⊠ fPow (p ⊞ q) k) := by
      rw [← fSq_mul]; congr 1
      simp only [fPow]
      rw [mul_comm (fPow (p ⊞ q) k), ← mul_assoc, div_mul_cancel hZne]
    rw [hident]
    exact decKer_fluct_bound_all_L hp.1 hq.1 k u hu

/-! ## 5. Exact Single-Site Attainment & Sharpness for All L ≥ 1 and All β ∈ ℝ -/

/-- Top-site spin observable s_top(σ) = +1 if σ < 2^{L-1} else -1 (defined at extent k + 1). -/
def topSiteSpin (k : Nat) (σ : Nat) : F :=
  if σ < 2 ^ k then f1 else fNeg f1

theorem single_site_spin_mean_zero (k : Nat) :
    vecSum (2 ^ (k + 1)) (topSiteSpin k : Nat → F) = f0 := by
  unfold vecSum
  rw [fSum_pow2_succ]
  have h1 : fSum (2 ^ k) (fun i => (topSiteSpin k i : F)) = fNat (2 ^ k) ⊠ f1 := by
    rw [fSum_congr (h := fun _ => (f1 : F)) (fun i hi => by simp [topSiteSpin, hi]), fSum_const]
  have h2 : fSum (2 ^ k) (fun i => (topSiteSpin k (2 ^ k + i) : F)) = fNat (2 ^ k) ⊠ fNeg f1 := by
    rw [fSum_congr (h := fun _ => fNeg (f1 : F)) (fun i _ => by
      have hge : ¬ (2 ^ k + i < 2 ^ k) := by omega
      simp [topSiteSpin, hge]), fSum_const]
  rw [h1, h2, mul_one, mul_neg, mul_one, add_right_neg]

theorem single_site_spin_normSq (k : Nat) :
    normSq (2 ^ (k + 1)) (topSiteSpin k : Nat → F) = fNat (2 ^ (k + 1)) := by
  unfold normSq dot
  have hsq : ∀ i, i < 2 ^ (k + 1) → (topSiteSpin k i : F) ⊠ topSiteSpin k i = f1 := fun i _ => by
    unfold topSiteSpin
    split
    · exact one_mul f1
    · rw [neg_mul_neg, one_mul]
  rw [fSum_congr hsq, fSum_const, mul_one]

/-- Exact eigenvector identity: K_{k+1} s_top = (D · Z^k) s_top for EVERY k ≥ 0 and ALL p, q. -/
theorem single_site_spin_eigen (k : Nat) (p q : F) (σ : Nat) (hσ : σ < 2 ^ (k + 1)) :
    matVec (2 ^ (k + 1)) (decKer (k + 1) p q) (topSiteSpin k) σ =
      ((p ⊟ q) ⊠ fPow (p ⊞ q) k) ⊠ topSiteSpin k σ := by
  unfold matVec
  rw [fSum_pow2_succ]
  by_cases hlow : σ < 2 ^ k
  · have h1 : fSum (2 ^ k) (fun j => decKer (k + 1) p q σ j ⊠ topSiteSpin k j) =
        p ⊠ fPow (p ⊞ q) k := by
      rw [fSum_congr (fun j hj => by
            simp only [topSiteSpin, hj, ↓reduceIte, mul_one]
            exact decKer_succ_low_low p q hlow hj),
          fSum_mul_left, decKer_rowSum k p q σ hlow]
    have h2 : fSum (2 ^ k) (fun j => decKer (k + 1) p q σ (2 ^ k + j) ⊠ topSiteSpin k (2 ^ k + j)) =
        fNeg (q ⊠ fPow (p ⊞ q) k) := by
      rw [fSum_congr (fun j hj => by
            have hge : ¬ (2 ^ k + j < 2 ^ k) := by omega
            simp only [topSiteSpin, hge, ↓reduceIte]
            rw [decKer_succ_low_high p q hlow hj, mul_neg, mul_one, ← neg_mul]),
          fSum_mul_left, decKer_rowSum k p q σ hlow, neg_mul]
    rw [h1, h2]
    simp only [topSiteSpin, hlow, ↓reduceIte, mul_one]
    exact (right_distrib_sub p q (fPow (p ⊞ q) k)).symm
  · have hσ' : σ = 2 ^ k + (σ - 2 ^ k) := by omega
    have hrem : σ - 2 ^ k < 2 ^ k := by
      have hp2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
    have h1 : fSum (2 ^ k) (fun j => decKer (k + 1) p q σ j ⊠ topSiteSpin k j) =
        q ⊠ fPow (p ⊞ q) k := by
      rw [hσ']
      rw [fSum_congr (fun j hj => by
            simp only [topSiteSpin, hj, ↓reduceIte, mul_one]
            exact decKer_succ_high_low p q hrem hj),
          fSum_mul_left, decKer_rowSum k p q _ hrem]
    have h2 : fSum (2 ^ k) (fun j => decKer (k + 1) p q σ (2 ^ k + j) ⊠ topSiteSpin k (2 ^ k + j)) =
        fNeg (p ⊠ fPow (p ⊞ q) k) := by
      rw [hσ']
      rw [fSum_congr (fun j hj => by
            have hge : ¬ (2 ^ k + j < 2 ^ k) := by omega
            simp only [topSiteSpin, hge, ↓reduceIte]
            rw [decKer_succ_high_high p q hrem hj, mul_neg, mul_one, ← neg_mul]),
          fSum_mul_left, decKer_rowSum k p q _ hrem, neg_mul]
    rw [h1, h2]
    simp only [topSiteSpin, hlow, ↓reduceIte, mul_neg, mul_one]
    rw [right_distrib_sub]
    show q ⊠ fPow (p ⊞ q) k ⊞ fNeg (p ⊠ fPow (p ⊞ q) k) =
      fNeg (p ⊠ fPow (p ⊞ q) k ⊞ fNeg (q ⊠ fPow (p ⊞ q) k))
    rw [neg_add, neg_neg, add_comm]

/-- Theorem (Exact Sharp Spectral Modulus for ALL L ≥ 1 and ALL β ∈ ℝ):
    On the fluctuation sector 1^⊥ of K_L (L = k + 1 ≥ 1), the squared norm ratio
    is bounded above by (D · Z^k)² and attained with equality by topSiteSpin k. -/
theorem decKer_specGap_exact_all_beta {p q : F} (hp : f0 ≤ᶠ p) (hq : f0 ≤ᶠ q) (k : Nat) :
    (∀ u : Nat → F, vecSum (2 ^ (k + 1)) u = f0 →
      normSq (2 ^ (k + 1)) (matVec (2 ^ (k + 1)) (decKer (k + 1) p q) u) ≤ᶠ
        fSq ((p ⊟ q) ⊠ fPow (p ⊞ q) k) ⊠ normSq (2 ^ (k + 1)) u) ∧
    (vecSum (2 ^ (k + 1)) (topSiteSpin k : Nat → F) = f0 ∧
     f0 <ᶠ normSq (2 ^ (k + 1)) (topSiteSpin k : Nat → F) ∧
     normSq (2 ^ (k + 1)) (matVec (2 ^ (k + 1)) (decKer (k + 1) p q) (topSiteSpin k)) =
        fSq ((p ⊟ q) ⊠ fPow (p ⊞ q) k) ⊠ normSq (2 ^ (k + 1)) (topSiteSpin k)) := by
  refine ⟨decKer_fluct_bound_all_L hp hq k, single_site_spin_mean_zero k, ?_, ?_⟩
  · rw [single_site_spin_normSq]
    exact fNat_pos (Nat.pow_pos (by omega))
  · have hcongr : normSq (2 ^ (k + 1)) (matVec (2 ^ (k + 1)) (decKer (k + 1) p q) (topSiteSpin k)) =
        normSq (2 ^ (k + 1)) (fun σ => ((p ⊟ q) ⊠ fPow (p ⊞ q) k) ⊠ topSiteSpin k σ) := by
      unfold normSq dot
      exact fSum_congr (fun σ hσ => by rw [single_site_spin_eigen k p q σ hσ])
    rw [hcongr, normSq_smul]

end FieldCore

end RateWithoutExtent
