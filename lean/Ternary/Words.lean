module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Ternary separation of Syracuse words

A list stores the positive division exponents in **forward** order.
Thus for the inverse word `e₁,...,eₙ` of `Two-clusters.tex` we use
`w = [eₙ,...,e₁]`. The integer `num w` is `2^(w.sum) * Bₙ`.
This file does not assume any dynamical or probabilistic conjecture.
-/

@[expose] public section

set_option autoImplicit false

namespace Ternary.Words

/-- All division counts are positive. -/
def Valid (w : List ℕ) : Prop := ∀ e ∈ w, 0 < e

/-- Clearing all powers of two in the offset of the word. -/
def num : List ℕ → ℕ
  | [] => 0
  | a :: w => 2 ^ a * num w + 3 ^ w.length

@[simp] theorem valid_cons {a : ℕ} {w : List ℕ} :
    Valid (a :: w) ↔ 0 < a ∧ Valid w := List.forall_mem_cons

@[simp] theorem num_nil : num [] = 0 := rfl

theorem num_cons (a : ℕ) (w : List ℕ) :
    num (a :: w) = 2 ^ a * num w + 3 ^ w.length := rfl

/-- The integer identity behind (14), before reduction. -/
theorem num_append (u v : List ℕ) :
    num (u ++ v) = 2 ^ u.sum * num v + 3 ^ v.length * num u := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, num_cons, ih, List.length_append, List.sum_cons, pow_add]
    ring

theorem odd_num_cons {a : ℕ} (ha : 0 < a) (w : List ℕ) :
    Odd (num (a :: w)) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨k, hk⟩ := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow (n := w.length)
  refine ⟨2 ^ b * num w + k, ?_⟩
  rw [num_cons, pow_succ, hk]
  ring

private theorem exp_eq {a b x y : ℕ} (hx : Odd x) (hy : Odd y)
    (h : 2 ^ a * x = 2 ^ b * y) : a = b := by
  have h₁ : 2 ^ a ∣ 2 ^ b * y := h ▸ dvd_mul_right _ _
  have h₂ : 2 ^ b ∣ 2 ^ a * x := h.symm ▸ dvd_mul_right _ _
  have p := ((Nat.coprime_two_left.mpr hy).pow_left a).dvd_of_dvd_mul_right h₁
  have q := ((Nat.coprime_two_left.mpr hx).pow_left b).dvd_of_dvd_mul_right h₂
  exact le_antisymm ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp p)
    ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp q)

/-- At a fixed length and total, a cleared numerator recovers every letter. -/
theorem num_injective {u v : List ℕ} (hu : Valid u) (hv : Valid v)
    (hl : u.length = v.length) (hs : u.sum = v.sum) (he : num u = num v) :
    u = v := by
  induction u generalizing v with
  | nil => simpa using hl.symm
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      have huv := Nat.succ.inj hl
      rw [num_cons, num_cons, huv] at he
      have hh := Nat.add_right_cancel he
      rw [valid_cons] at hu hv
      simp only [List.sum_cons] at hs
      have hab : a = b := by
        cases u <;> cases v <;> simp only [List.length_nil, List.length_cons] at huv
        · simpa using hs
        · omega
        · omega
        · exact exp_eq (odd_num_cons (valid_cons.mp hu.2).1 _)
            (odd_num_cons (valid_cons.mp hv.2).1 _) hh
      subst b
      have huv' := ih hu.2 hv.2 huv (Nat.add_left_cancel hs)
        (Nat.mul_left_cancel (by positivity) hh)
      rw [huv']

/-- A convenient bound with no real logarithms. -/
theorem num_lt (w : List ℕ) : num w < 2 ^ w.sum * 3 ^ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [num_cons, List.sum_cons, List.length_cons, pow_add, pow_succ]
    have h₁ := Nat.mul_lt_mul_of_pos_left ih (by positivity : 0 < 2 ^ a)
    have h₂ : 3 ^ w.length ≤ 2 ^ a * 2 ^ w.sum * 3 ^ w.length :=
      Nat.le_mul_of_pos_left _ (by positivity)
    linarith only [h₁, h₂, Nat.zero_le (3 ^ w.length)]

theorem num_lt_mod {w : List ℕ} {K m : ℕ} (hs : w.sum ≤ K * w.length)
    (hm : (K + 1) * w.length ≤ m) : num w < 3 ^ m := by
  apply (num_lt w).trans_le
  calc
    _ ≤ 3 ^ w.sum * 3 ^ w.length :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = 3 ^ (w.sum + w.length) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul, one_mul] at hm; omega)

/-- Reduction of the actual dyadic rational offset, at any ternary precision. -/
def residue (m : ℕ) (w : List ℕ) : ZMod (3 ^ m) :=
  (num w : ZMod (3 ^ m)) * ((↑(2 ^ w.sum : ℕ) : ZMod (3 ^ m)))⁻¹

theorem unit_two (m d : ℕ) : IsUnit (↑(2 ^ d : ℕ) : ZMod (3 ^ m)) := by
  exact ⟨ZMod.unitOfCoprime _ ((by decide : Nat.Coprime 2 3).pow d m),
    ZMod.coe_unitOfCoprime _ _⟩

theorem residue_clear (m : ℕ) (w : List ℕ) :
    residue m w * (↑(2 ^ w.sum : ℕ) : ZMod (3 ^ m)) = num w := by
  rw [residue, mul_assoc, ZMod.inv_mul_of_unit _ (unit_two _ _), mul_one]

/-- Lemma 4 with the explicit extra precision `K * n`. -/
theorem separation {u v : List ℕ} {K m : ℕ} (hu : Valid u) (hv : Valid v)
    (hl : u.length = v.length) (hs : u.sum = v.sum) (hK : u.sum ≤ K * u.length)
    (hm : (K + 1) * u.length ≤ m) (hr : residue m u = residue m v) : u = v := by
  apply num_injective hu hv hl hs
  have h : (num u : ZMod (3 ^ m)) = num v := by
    rw [← residue_clear m u, ← residue_clear m v, hr, hs]
  rw [ZMod.natCast_eq_natCast_iff] at h
  exact h.eq_of_lt_of_lt (num_lt_mod hK hm)
    (num_lt_mod (K := K) (by rw [← hs, ← hl]; exact hK) (by rw [← hl]; exact hm))

end Ternary.Words
