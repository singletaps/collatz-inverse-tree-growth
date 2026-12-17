module

public import Ternary.Statement

/-!
# Direct comparison with the two branches of the pruned tree

This module also states Conjecture C by the inverse recurrence and by a
single finite complete period, so the result does not depend on choosing
between counting leaf labels and counting inverse branch histories.
-/

@[expose] public section

set_option autoImplicit false

namespace ApplegateLagarias

open Finset Filter
open scoped Topology

/-- The branch count from the pruned inverse rule, used only at unit targets. -/
def leaves : ℕ → ℤ → ℕ
  | 0, _ => 1
  | k+1, a => leaves k (2*a) +
      if a % 9 = 2 ∨ a % 9 = 8 then leaves k ((2*a-1)/3) else 0

open Ternary.IntegerTree in
private theorem unit_forward (k : ℕ) (x : ℤ) (hx : ¬3 ∣ x) :
    ¬3 ∣ Ternary.IntegerTree.T^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize Ternary.IntegerTree.T^[k] x = y at ih ⊢
    unfold Ternary.IntegerTree.T
    intro h
    split at h <;> obtain ⟨t,ht⟩ := h <;> omega

open Ternary.IntegerTree in
theorem leaves_eq (k : ℕ) (a : ℤ) (ha : ¬3 ∣ a) : leaves k a = countStar k a := by
  simp only [countStar,step_eq,Ternary.IntegerTree.pruned_set,Set.ncard_coe_finset]
  induction k generalizing a with
  | zero =>
    have he : pruned 0 a = {a} := by
      ext x
      rw [mem_pruned,mem_singleton,Function.iterate_zero_apply]
      exact and_iff_left_of_imp (fun h => h ▸ ha)
    rw [he,card_singleton,leaves]
  | succ k ih =>
    rw [leaves,ih (2*a) (by omega)]
    by_cases h : a % 9 = 2 ∨ a % 9 = 8
    · have ho : ¬(3:ℤ) ∣ (2*a-1)/3 := by omega
      have he : pruned (k+1) a = pruned k (2*a) ∪ pruned k ((2*a-1)/3) := by
        ext x
        rw [mem_union,mem_pruned,mem_pruned,mem_pruned,Function.iterate_succ_apply']
        unfold Ternary.IntegerTree.T
        split <;> omega
      have hd : Disjoint (pruned k (2*a)) (pruned k ((2*a-1)/3)) := by
        apply disjoint_left.mpr
        intro x hx hy
        have h₁ := (mem_pruned.mp hx).1
        have h₂ := (mem_pruned.mp hy).1
        omega
      simp only [h,↓reduceIte,ih _ ho,he,card_union_of_disjoint hd]
    · have he : pruned (k+1) a = pruned k (2*a) := by
        ext x
        rw [mem_pruned,mem_pruned,Function.iterate_succ_apply']
        by_cases hx : 3 ∣ x
        · simp [hx]
        have hf := unit_forward k x hx
        generalize Ternary.IntegerTree.T^[k] x = z at hf ⊢
        unfold Ternary.IntegerTree.T
        split <;> omega
      simp only [h,↓reduceIte,add_zero,he]

/-- Total leaf counts with a representative in one period, as in the
definition immediately following equation (2.8) of Applegate--Lagarias. -/
def periodTotals (k : ℕ) : Set ℕ :=
  {m | ∃ a : ℕ, a < 3^(k+1) ∧ ¬3 ∣ a ∧ leaves k a = m}

theorem periodTotals_eq (k : ℕ) : periodTotals k = totals k := by
  rw [totals_eq]
  ext m
  constructor
  · rintro ⟨a,_,ha,rfl⟩
    have h : ¬ (3:ℤ) ∣ (a:ℤ) := by omega
    refine ⟨a,h,?_⟩
    rw [leaves_eq k a h,countStar,step_eq,Ternary.IntegerTree.pruned_set,Set.ncard_coe_finset]
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨n,hn,hu,_,he⟩ := Ternary.IntegerTree.representative k a
    have nh := mt hu.mp ha
    refine ⟨n,hn,nh,?_⟩
    rw [leaves_eq k n (by omega),countStar,step_eq,Ternary.IntegerTree.pruned_set,
      Set.ncard_coe_finset,← (Ternary.IntegerTree.cast_count k n).2,he]

theorem conjecture_C_by_leaves :
    Tendsto (fun k : ℕ => (↑(sInf (periodTotals k)) : ℝ)^(k : ℝ)⁻¹) atTop (𝓝 (4/3 : ℝ)) ∧
    Tendsto (fun k : ℕ => (↑(sSup (periodTotals k)) : ℝ)^(k : ℝ)⁻¹) atTop (𝓝 (4/3 : ℝ)) := by
  simp only [periodTotals_eq]
  exact conjecture_C

end ApplegateLagarias
