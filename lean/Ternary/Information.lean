module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Finite information with support checks

All logarithms in this module are natural. Relative entropy is represented by
a real sum, used with the explicit support condition `Dominated`. A zero mass
contributes zero even when the reference mass is also zero.
-/

@[expose] public section

noncomputable section

namespace Ternary

open Finset Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Probability vectors on a finite type, with atoms of mass zero allowed. -/
structure Law (a : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ a i
  total : ∑ i, a i = 1

/-- The positive support of `a` is contained in that of `b`. -/
def Dominated (a b : ι → ℝ) : Prop := ∀ i, 0 < a i → 0 < b i

/-- Shannon entropy in nats. -/
def ent (a : ι → ℝ) : ℝ := -(∑ i, a i * log (a i))

/-- Real relative entropy on supported pairs. -/
def kl (a b : ι → ℝ) : ℝ := ∑ i, a i * (log (a i) - log (b i))

/-- First marginal of a joint mass. -/
def left (Q : ι × κ → ℝ) (x : ι) : ℝ := ∑ y, Q (x, y)

/-- Second marginal of a joint mass. -/
def right (Q : ι × κ → ℝ) (y : κ) : ℝ := ∑ x, Q (x, y)

/-- Independent product of two mass functions. -/
def independent (a : ι → ℝ) (b : κ → ℝ) (z : ι × κ) : ℝ := a z.1 * b z.2

/-- Mutual information via the joint law and the product of its marginals. -/
def mi (Q : ι × κ → ℝ) : ℝ := kl Q (independent (left Q) (right Q))

variable {a b : ι → ℝ} {d : κ → ℝ} {Q : ι × κ → ℝ}

theorem Law.exists_pos (ha : Law a) : ∃ i, 0 < a i := by
  obtain ⟨i, _, h⟩ := exists_ne_zero_of_sum_ne_zero (ha.total ▸ one_ne_zero : ∑ i, a i ≠ 0)
  exact ⟨i, lt_of_le_of_ne (ha.nonneg i) (Ne.symm h)⟩

theorem Law.le_one (ha : Law a) (i : ι) : a i ≤ 1 := by
  rw [← ha.total]
  exact single_le_sum (fun j _ => ha.nonneg j) (mem_univ i)

theorem Law.left (hQ : Law Q) : Law (Ternary.left Q) where
  nonneg x := sum_nonneg fun y _ => hQ.nonneg (x, y)
  total := (Fintype.sum_prod_type Q).symm.trans hQ.total

theorem Law.right (hQ : Law Q) : Law (Ternary.right Q) where
  nonneg y := sum_nonneg fun x _ => hQ.nonneg (x, y)
  total := by
    unfold Ternary.right
    rw [sum_comm]
    exact hQ.left.total

theorem Law.independent (ha : Law a) (hd : Law d) : Law (Ternary.independent a d) where
  nonneg z := mul_nonneg (ha.nonneg z.1) (hd.nonneg z.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [Ternary.independent, ← mul_sum, hd.total, mul_one, ha.total]

theorem left_pos (hQ : Law Q) {x : ι} {y : κ} (h : 0 < Q (x, y)) :
    0 < left Q x :=
  h.trans_le (single_le_sum (f := fun j => Q (x, j)) (fun _ _ => hQ.nonneg _) (mem_univ y))

theorem right_pos (hQ : Law Q) {x : ι} {y : κ} (h : 0 < Q (x, y)) :
    0 < right Q y :=
  h.trans_le (single_le_sum (f := fun i => Q (i, y)) (fun _ _ => hQ.nonneg _) (mem_univ x))

theorem joint_dominated (hQ : Law Q) : Dominated Q (independent (left Q) (right Q)) := by
  rintro ⟨x,y⟩ h
  exact mul_pos (left_pos hQ h) (right_pos hQ h)

theorem sum_left (Q : ι × κ → ℝ) (g : ι → ℝ) :
    ∑ z, Q z * g z.1 = ∑ x, left Q x * g x := by
  rw [Fintype.sum_prod_type]
  simp only [left, sum_mul]

theorem sum_right (Q : ι × κ → ℝ) (g : κ → ℝ) :
    ∑ z, Q z * g z.2 = ∑ y, right Q y * g y := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [right, sum_mul]

private theorem kl_gap_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) (hne : x ≠ y) : 0 < x * (log x - log y) - (x - y) := by
  rcases hx.eq_or_lt with hx | hx
  · subst x
    simpa using lt_of_le_of_ne hy hne
  have h := Real.log_lt_sub_one_of_pos (div_pos (hs hx) hx)
    (mt (div_eq_one_iff_eq hx.ne').mp hne.symm)
  rw [Real.log_div (hs hx).ne' hx.ne'] at h
  have hh := mul_lt_mul_of_pos_left h hx
  rw [mul_sub x (y / x), mul_div_cancel₀ _ hx.ne'] at hh
  linarith only [hh]

/-- The two usual finite Gibbs inequalities, with their common equality case. -/
theorem kl_bounds (ha : Law a) (hb : Law b) (hs : Dominated a b) :
    0 ≤ kl a b ∧ (kl a b = 0 ↔ a = b) := by
  let g (i : ι) := a i * (log (a i) - log (b i)) - (a i - b i)
  have gp : ∀ i, a i ≠ b i → 0 < g i :=
    fun i h => kl_gap_pos (ha.nonneg i) (hb.nonneg i) (hs i) h
  have gn : ∀ i ∈ univ, 0 ≤ g i := by
    intro i _
    by_cases h : a i = b i
    · simp [g, h]
    exact (gp i h).le
  have eq : kl a b = ∑ i, g i := by
    simp only [g, sum_sub_distrib, ha.total, hb.total, sub_self, sub_zero, kl]
  refine ⟨eq.symm ▸ sum_nonneg gn, ?_, ?_⟩
  · rw [eq, sum_eq_zero_iff_of_nonneg gn]
    intro h
    funext i
    by_contra hn
    exact (gp i hn).ne' (h i (mem_univ i))
  · rintro rfl
    simp [kl]

theorem mi_nonneg (hQ : Law Q) : 0 ≤ mi Q :=
  (kl_bounds hQ (hQ.left.independent hQ.right) (joint_dominated hQ)).1

theorem mi_zero_iff (hQ : Law Q) :
    mi Q = 0 ↔ Q = independent (left Q) (right Q) :=
  (kl_bounds hQ (hQ.left.independent hQ.right) (joint_dominated hQ)).2

theorem mi_ent (hQ : Law Q) : mi Q = ent (left Q) + ent (right Q) - ent Q := by
  have decomp : mi Q = ∑ z, (Q z * log (Q z) - Q z * log (left Q z.1)
      - Q z * log (right Q z.2)) := by
    apply sum_congr rfl
    rintro ⟨x,y⟩ _
    rcases (hQ.nonneg (x,y)).eq_or_lt with h | h
    · simp [← h]
    simp only [independent, Real.log_mul (left_pos hQ h).ne' (right_pos hQ h).ne']
    ring
  rw [decomp, sum_sub_distrib, sum_sub_distrib, sum_left Q (fun x => log (left Q x)),
      sum_right Q (fun y => log (right Q y))]
  unfold ent
  ring

end Ternary
