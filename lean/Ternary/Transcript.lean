module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Causal schedules and transcript counts

A state can store both observed prefixes, both carries and the decisions so far.
All factors depend on that state. In particular the factors in the product for
one stream can depend on the other stream's past. This file gives a finite
form of the counting argument of `Clock.tex`, Section 7.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Transcript

open Finset

variable {S A : Type*} (step : S → A → S)

/-- Multiply factors along a path, updating the state after every observation. -/
def weight (f : S → A → ℝ) : (n : ℕ) → S → (Fin n → A) → ℝ
  | 0, _, _ => 1
  | n+1, s, w => f s (w 0) * weight f n (step s (w 0)) (Fin.tail w)

/-- A state potential giving the mass of the nested prefix sets. -/
def lastState : (n : ℕ) → S → (Fin n → A) → S
  | 0, s, _ => s
  | n+1, s, w => lastState n (step s (w 0)) (Fin.tail w)

/-- Telescoping rule for prefixes with a prescribed terminal schedule.
Only updates along this particular transcript are required. -/
def Consistent (p : S → A → ℝ) (F : S → ℝ) : (n : ℕ) → S → (Fin n → A) → Prop
  | 0, _, _ => True
  | n+1, s, w => F s * p s (w 0) = F (step s (w 0)) ∧
      Consistent p F n (step s (w 0)) (Fin.tail w)

variable {p q : S → A → ℝ} {n : ℕ} {s : S} {w : Fin n → A}

theorem frozen {F : S → ℝ} (h : Consistent step p F n s w) :
    F s * weight step p n s w = F (lastState step n s w) := by
  induction n generalizing s with
  | zero => simp [weight,lastState]
  | succ n ih =>
    rw [Consistent] at h
    rw [weight,lastState,← mul_assoc,h.1]
    exact ih h.2

theorem nonneg (hp : ∀ s a, 0 ≤ p s a) (n : ℕ) (s : S) (w : Fin n → A) :
    0 ≤ weight step p n s w := by
  induction n generalizing s with
  | zero => simp [weight]
  | succ n ih => rw [weight]; exact mul_nonneg (hp ..) (ih ..)

theorem monotone (hp : ∀ s a, 0 ≤ p s a) (hle : ∀ s a, p s a ≤ q s a)
    (n : ℕ) (s : S) (w : Fin n → A) :
    weight step p n s w ≤ weight step q n s w := by
  induction n generalizing s with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight,weight]
    exact mul_le_mul (hle ..) (ih ..) (nonneg step hp ..) ((hp ..).trans (hle ..))

theorem weight_div (n : ℕ) (s : S) (w : Fin n → A) :
    weight step p n s w / weight step q n s w =
      weight step (fun s a => p s a / q s a) n s w := by
  induction n generalizing s with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight,weight,weight, mul_div_mul_comm,ih]

theorem mass_le [Fintype A] {M : ℝ} (hp : ∀ s a, 0 ≤ p s a) (hM : 0 ≤ M)
    (hb : ∀ s, ∑ a, p s a ≤ M) (n : ℕ) (s : S) :
    ∑ w, weight step p n s w ≤ M ^ n := by
  induction n generalizing s with
  | zero => simp [weight]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, weight, Fin.cons_zero, Fin.tail_cons,
      ← mul_sum]
    calc
      _ ≤ ∑ a, p s a * M ^ n :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih _) (hp _ a)
      _ ≤ _ := by
        rw [← sum_mul, pow_succ']
        exact mul_le_mul_of_nonneg_right (hb _) (pow_nonneg hM n)

section Joint

variable {I J : Type*} [Fintype I] [Fintype J]
    (next : S → I × J → S) (g : S → I × J → ℝ)

/-- Left marginal, still indexed by a pair so the same history is used. -/
def px (s : S) (a : I × J) : ℝ := ∑ y, g s (a.1,y)

/-- Right marginal. -/
def py (s : S) (a : I × J) : ℝ := ∑ x, g s (x,a.2)

omit [Fintype I] in
theorem le_first (hg : ∀ s a, 0 ≤ g s a) (s : S) (a : I × J) : g s a ≤ px g s a :=
  single_le_sum (f := fun y => g s (a.1,y)) (fun _ _ => hg ..) (mem_univ a.2)

omit [Fintype J] in
theorem le_second (hg : ∀ s a, 0 ≤ g s a) (s : S) (a : I × J) : g s a ≤ py g s a :=
  single_le_sum (f := fun x => g s (x,a.2)) (fun _ _ => hg ..) (mem_univ a.1)

/-- No independence between the two coordinates, or between steps, is used. -/
theorem reciprocal (hg : ∀ s a, 0 ≤ g s a) (n : ℕ) (s : S) :
    ∑ w, weight next g n s w / weight next (px g) n s w ≤ (Fintype.card I : ℝ)^n := by
  simp only [weight_div]
  apply mass_le next (fun s a => div_nonneg (hg s a) ((hg s a).trans (le_first g hg s a)))
    (Nat.cast_nonneg _)
  intro s
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : I, (1 : ℝ) := by
      apply sum_le_sum
      intro x _
      simp only [px, div_eq_mul_inv, ← sum_mul]
      rw [← div_eq_mul_inv]
      exact div_self_le_one _
    _ = _ := by simp

theorem count_pointwise (hg : ∀ s a, 0 ≤ g s a) (n : ℕ) (s : S) (w : Fin n → I × J)
    {d : ℝ} (hd : 0 < d) :
    weight next g n s w ≤
      d * (weight next (px g) n s w * weight next (py g) n s w) +
        (weight next g n s w / weight next (px g) n s w) / d := by
  have hn := nonneg next hg n s w
  have hx := monotone next hg (le_first g hg) n s w
  have hy := monotone next hg (le_second g hg) n s w
  generalize weight next g n s w = Q at *
  generalize weight next (px g) n s w = X at *
  generalize weight next (py g) n s w = Y at *
  have hX := hn.trans hx
  have hY := hn.trans hy
  rcases le_total 1 (d * X) with h | h
  · apply le_add_of_le_of_nonneg _ (div_nonneg (div_nonneg hn hX) hd.le)
    rw [← mul_assoc]
    exact hy.trans (le_mul_of_one_le_left hY h)
  · apply le_add_of_nonneg_of_le (mul_nonneg hd.le (mul_nonneg hX hY))
    rcases hX.eq_or_lt with he | he
    · rw [← he, div_zero, zero_div]
      exact hx.trans_eq he.symm
    · rw [div_div, le_div_iff₀ (mul_pos he hd)]
      rw [mul_comm X d]
      exact mul_le_of_le_one_right hn h

/-- If a set of affordable transcripts has at least three quarters of the
coupling mass, the product of its two marginal prefix probabilities sums
to at least `1/(8 M^n)`. Multiplying by the frozen input space size yields
the bound in (21). -/
theorem count_fraction [Nonempty I] (hg : ∀ s a, 0 ≤ g s a) (n : ℕ) (s : S)
    (good : Finset (Fin n → I × J)) (hm : 3/4 ≤ ∑ w ∈ good, weight next g n s w) :
    1 / (8 * (Fintype.card I : ℝ)^n) ≤
      ∑ w ∈ good, weight next (px g) n s w * weight next (py g) n s w := by
  let K := (Fintype.card I : ℝ)^n
  have hK : 0 < K := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) n
  have hratio : ∑ w ∈ good, weight next g n s w / weight next (px g) n s w ≤ K := by
    apply le_trans _ (reciprocal next g hg n s)
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro w _ _
    exact div_nonneg (nonneg next hg ..)
      (nonneg next (fun s a => (hg ..).trans (le_first g hg s a)) ..)
  have hpos : 0 < 4 * K := by positivity
  have hs := hm.trans (sum_le_sum (s := good)
    (fun w _ => count_pointwise next g hg n s w hpos))
  have divSum (f : (Fin n → I × J) → ℝ) (a : ℝ) :
      (∑ w ∈ good, f w) / a = ∑ w ∈ good, f w / a := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [sum_add_distrib, ← mul_sum, ← divSum] at hs
  have hb : (∑ w ∈ good, weight next g n s w / weight next (px g) n s w) / (4*K) ≤ 1/4 :=
    (div_le_iff₀ hpos).mpr (by linarith only [hratio])
  rw [div_le_iff₀ (show 0 < 8 * K by positivity)]
  linarith only [hs,hb]

end Joint

end Ternary.Transcript
