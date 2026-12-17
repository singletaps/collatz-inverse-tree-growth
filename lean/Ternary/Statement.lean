module

public import Ternary.Results

/-!
# Standalone statements for semantic review

Only the definitions in this file and ordinary mathlib notions appear
in the statements below. The equality with the internal implementation
is proved before using the growth results.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ApplegateLagarias

open Filter
open scoped Topology

/-- One shortcut step, on every signed integer. -/
def T (x : ℤ) : ℤ := if Even x then x/2 else (3*x+1)/2

/-- All distinct depth-k leaves at a fixed target. -/
def count (k : ℕ) (a : ℤ) : ℕ := {x : ℤ | T^[k] x = a}.ncard

/-- Prune multiples of three from the leaves. -/
def countStar (k : ℕ) (a : ℤ) : ℕ := {x : ℤ | T^[k] x = a ∧ ¬3 ∣ x}.ncard

/-- Exactly the possible total leaf counts among the pruned trees. -/
def totals (k : ℕ) : Set ℕ := {m | ∃ a : ℤ, ¬3 ∣ a ∧ countStar k a = m}

theorem step_eq : T = Ternary.IntegerTree.T := by
  funext x
  simp only [T,Int.even_iff,Ternary.IntegerTree.T]

theorem finite (k : ℕ) (a : ℤ) :
    {x : ℤ | T^[k] x = a}.Finite ∧ {x : ℤ | T^[k] x = a ∧ ¬3 ∣ x}.Finite := by
  rw [step_eq]
  exact Ternary.IntegerTree.finite_fibres k a

theorem totals_eq (k : ℕ) : totals k = Ternary.IntegerTree.sizes k := by
  simp only [totals,countStar,step_eq,Ternary.IntegerTree.pruned_set,Set.ncard_coe_finset,
    Ternary.IntegerTree.sizes]

theorem extrema_attained (k : ℕ) :
    IsLeast (totals k) (sInf (totals k)) ∧ IsGreatest (totals k) (sSup (totals k)) := by
  rw [totals_eq, (Ternary.IntegerTree.least k).csInf_eq,
    (Ternary.IntegerTree.greatest k).csSup_eq]
  exact ⟨Ternary.IntegerTree.least _,Ternary.IntegerTree.greatest _⟩

/-- Uniformity even when the target changes at every depth. -/
theorem uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ a : ℤ, ¬3 ∣ a →
      |(countStar k a : ℝ)^(k : ℝ)⁻¹ - 4/3| < ε ∧
      |(count k a : ℝ)^(k : ℝ)⁻¹ - 4/3| < ε := by
  simp only [countStar,count,step_eq]
  exact eventually_atTop.1 (Ternary.IntegerTree.uniform_roots hε)

/-- Conjecture B, in k-th root notation. -/
theorem conjecture_B (a : ℤ) (ha : ¬3 ∣ a) :
    Tendsto (fun k : ℕ => (count k a : ℝ)^(k : ℝ)⁻¹) atTop (𝓝 (4/3 : ℝ)) := by
  simp only [count,step_eq]
  exact Ternary.IntegerTree.conjecture_B a ha

/-- Conjecture C, for the minimum and maximum pruned leaf counts. -/
theorem conjecture_C :
    Tendsto (fun k : ℕ => (↑(sInf (totals k)) : ℝ)^(k : ℝ)⁻¹) atTop (𝓝 (4/3 : ℝ)) ∧
    Tendsto (fun k : ℕ => (↑(sSup (totals k)) : ℝ)^(k : ℝ)⁻¹) atTop (𝓝 (4/3 : ℝ)) := by
  simp only [totals_eq,(Ternary.IntegerTree.least _).csInf_eq,
    (Ternary.IntegerTree.greatest _).csSup_eq]
  exact Ternary.IntegerTree.conjecture_C

end ApplegateLagarias
