module

public import Ternary.Extrema
public import Ternary.Uniform

/-!
# Exponential growth at every unit target of the shortcut Collatz map

All inverse paths are counted at exactly k steps. A visit at an earlier
time has no bearing on membership. The uniform estimates hold simultaneously
for all signed integers prime to three. No forward convergence assertion is
used in the proof or obtained here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary

open Filter
open scoped Topology

theorem Shortcut.finite_block_lower : Shortcut.FiniteBlockLower := Clock.block_bound

namespace IntegerTree

theorem full_set (k : ℕ) (t : ℤ) :
    {x : ℤ | T^[k] x = t} = (pre k t : Set ℤ) := by
  ext x
  exact mem_pre.symm

theorem pruned_set (k : ℕ) (t : ℤ) :
    {x : ℤ | T^[k] x = t ∧ ¬3 ∣ x} = (pruned k t : Set ℤ) := by
  ext x
  exact mem_pruned.symm

theorem finite_fibres (k : ℕ) (t : ℤ) :
    {x : ℤ | T^[k] x = t}.Finite ∧ {x : ℤ | T^[k] x = t ∧ ¬3 ∣ x}.Finite := by
  rw [full_set,pruned_set]
  exact ⟨Finset.finite_toSet _,Finset.finite_toSet _⟩

/-- Uniform exponential inequalities including a different root at every time. -/
theorem uniform_growth {b c : ℝ} (hb : 0 < b) (hb' : b < 4/3) (hc : 4/3 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℤ, ¬3 ∣ t →
      b^k ≤ ((pruned k t).card : ℝ) ∧
      ((pruned k t).card : ℝ) ≤ ((pre k t).card : ℝ) ∧
      ((pre k t).card : ℝ) ≤ c^k := by
  filter_upwards [Shortcut.uniform_growth_of_blocks Shortcut.finite_block_lower hb hb' hc]
    with k hk
  intro t ht
  obtain ⟨u,_,hu,ha,hp⟩ := representative k t
  rw [← ha,← hp]
  exact hk u (mt hu.mp ht)

/-- Both k-th roots converge uniformly over all signed unit targets.
The statement uses the cardinality of the entire inverse set in the integers. -/
theorem uniform_roots {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℤ, ¬3 ∣ t →
      |({x : ℤ | T^[k] x = t ∧ ¬3 ∣ x}.ncard : ℝ)^(k : ℝ)⁻¹ - 4/3| < ε ∧
      |({x : ℤ | T^[k] x = t}.ncard : ℝ)^(k : ℝ)⁻¹ - 4/3| < ε := by
  filter_upwards [Shortcut.uniform_roots_of_blocks Shortcut.finite_block_lower hε] with k hk
  intro t ht
  obtain ⟨u,_,hu,ha,hp⟩ := representative k t
  rw [full_set,pruned_set,Set.ncard_coe_finset,Set.ncard_coe_finset,← ha,← hp]
  exact hk u (mt hu.mp ht)

/-- Applegate--Lagarias, Conjecture B. -/
theorem conjecture_B (t : ℤ) (ht : ¬3 ∣ t) :
    Tendsto (fun k : ℕ => ({x : ℤ | T^[k] x = t}.ncard : ℝ) ^ (k : ℝ)⁻¹)
      atTop (𝓝 (4/3 : ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [uniform_roots hε] with k hk
  rw [Real.dist_eq]
  exact (hk t ht).2

/-- Applegate--Lagarias, Conjecture C. The extrema are attained over
the full set of unit targets by `least` and `greatest`. -/
theorem conjecture_C :
    Tendsto (fun k : ℕ => (Nminus k : ℝ) ^ (k : ℝ)⁻¹) atTop (𝓝 (4/3 : ℝ)) ∧
    Tendsto (fun k : ℕ => (Nplus k : ℝ) ^ (k : ℝ)⁻¹) atTop (𝓝 (4/3 : ℝ)) := by
  have hu : Upper := Shortcut.uniform_upper
  have hs (k n : ℕ) (h : n ∈ sizes k) : ∃ t : ℤ, n ≤ (pre k t).card := by
    obtain ⟨t,_,rfl⟩ := h
    exact ⟨t,pruned_le k t⟩
  exact ⟨hu.squeeze Nminus (fun _ => le_rfl) (fun k => hs _ _ (least k).1),
    hu.squeeze Nplus (fun k => (least k).2 (greatest k).1) (fun k => hs _ _ (greatest k).1)⟩

end IntegerTree

end Ternary
