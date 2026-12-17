module

public import Ternary.IntegerRates

/-!
# Root limits and extrema over unit targets

The extrema below are taken over all signed integers prime to three.
The reduction to a finite set proves both existence and attainment.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.IntegerTree

open Finset Filter
open scoped Topology

/-- Leaf counts of depth-k pruned trees at all signed unit roots. -/
def sizes (k : ℕ) : Set ℕ := {n | ∃ t : ℤ, ¬3 ∣ t ∧ (pruned k t).card = n}

private def roots (k : ℕ) : Finset ℕ :=
  (range (3^(k+1))).filter fun t => ¬3 ∣ t

private theorem roots_nonempty (k : ℕ) : (roots k).Nonempty :=
  ⟨1,mem_filter.mpr ⟨mem_range.mpr (one_lt_pow₀ (by decide : 1 < (3:ℕ))
    (Nat.succ_ne_zero k)),by decide⟩⟩

private theorem sizes_eq (k : ℕ) (n : ℕ) :
    n ∈ sizes k ↔ ∃ t ∈ roots k, (Shortcut.pruned k t).card = n := by
  constructor
  · rintro ⟨t,hu,rfl⟩
    obtain ⟨a,ha,he,_,hh⟩ := representative k t
    exact ⟨a,mem_filter.mpr ⟨mem_range.mpr ha,mt he.mp hu⟩,hh⟩
  · rintro ⟨t,ht,rfl⟩
    have hu := (mem_filter.mp ht).2
    exact ⟨t,by omega,(cast_count k t).2.symm⟩

theorem attained (k : ℕ) :
    (∃ n, IsLeast (sizes k) n) ∧ (∃ n, IsGreatest (sizes k) n) := by
  let f := fun t => (Shortcut.pruned k t).card
  obtain ⟨u,hu,hmin⟩ := exists_min_image (roots k) f (roots_nonempty k)
  obtain ⟨v,hv,hmax⟩ := exists_max_image (roots k) f (roots_nonempty k)
  constructor
  · refine ⟨f u,(sizes_eq _ _).mpr ⟨u,hu,rfl⟩,?_⟩
    intro m hm
    obtain ⟨a,ha,rfl⟩ := (sizes_eq _ _).mp hm
    exact hmin a ha
  · refine ⟨f v,(sizes_eq _ _).mpr ⟨v,hv,rfl⟩,?_⟩
    intro m hm
    obtain ⟨a,ha,rfl⟩ := (sizes_eq _ _).mp hm
    exact hmax a ha

def Nminus (k : ℕ) : ℕ := (attained k).1.choose

def Nplus (k : ℕ) : ℕ := (attained k).2.choose

theorem least (k : ℕ) : IsLeast (sizes k) (Nminus k) := (attained k).1.choose_spec

theorem greatest (k : ℕ) : IsGreatest (sizes k) (Nplus k) := (attained k).2.choose_spec

/-- From uniform exponential inequalities to the ordinary k-th root limit. -/
theorem root_limit {f : ℕ → ℕ}
    (lo : ∀ b : ℝ, 0 < b → b < 4/3 → ∀ᶠ k : ℕ in atTop, b^k ≤ (f k : ℝ))
    (hi : ∀ b : ℝ, 4/3 < b → ∀ᶠ k : ℕ in atTop, (f k : ℝ) ≤ b^k) :
    Tendsto (fun k : ℕ => (f k : ℝ)^((k:ℝ)⁻¹)) atTop (𝓝 (4/3 : ℝ)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ha (show (0:ℝ) < 4/3 by norm_num))
    obtain ⟨hab,hb⟩ := max_lt_iff.mp hb
    filter_upwards [lo b hb hb',eventually_gt_atTop 0] with k hk h0
    have h := Real.rpow_le_rpow (pow_nonneg hb.le k) hk
      (inv_nonneg.mpr (Nat.cast_nonneg k : 0 ≤ (k:ℝ)))
    rw [Real.pow_rpow_inv_natCast hb.le h0.ne'] at h
    exact hab.trans_le h
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between ha
    have hp : 0 < b := by linarith
    filter_upwards [hi b hb,eventually_gt_atTop 0] with k hk h0
    have h := Real.rpow_le_rpow (Nat.cast_nonneg _) hk
      (inv_nonneg.mpr (Nat.cast_nonneg k : 0 ≤ (k:ℝ)))
    rw [Real.pow_rpow_inv_natCast hp.le h0.ne'] at h
    exact h.trans_lt hb'

/-- Only the natural-number upper estimate is needed for this transfer. -/
def Upper : Prop := ∀ b : ℝ, 4/3 < b → ∀ᶠ k : ℕ in atTop,
  ∀ t : ℕ, (Shortcut.pre k t).card ≤ b^k

theorem Upper.signed (H : Upper) (b : ℝ) (hb : 4/3 < b) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℤ, (pre k t).card ≤ b^k := by
  filter_upwards [H b hb] with k hk
  intro t
  obtain ⟨a,_,_,he,_⟩ := representative k t
  rw [← he]
  exact hk a

theorem Upper.squeeze (H : Upper) (f : ℕ → ℕ)
    (hlo : ∀ k, Nminus k ≤ f k)
    (hhi : ∀ k, ∃ t : ℤ, f k ≤ (pre k t).card) :
    Tendsto (fun k : ℕ => (f k : ℝ)^((k:ℝ)⁻¹)) atTop (𝓝 (4/3 : ℝ)) := by
  apply root_limit
  · intro b hb hb'
    filter_upwards [uniform_lower b hb hb'] with k hk
    obtain ⟨t,ht,he⟩ := (least k).1
    exact (hk t ht).trans (Nat.cast_le.mpr (he.trans_le (hlo k)))
  · intro b hb
    filter_upwards [H.signed b hb] with k hk
    obtain ⟨t,ht⟩ := hhi k
    exact (Nat.cast_le.mpr ht).trans (hk t)

end Ternary.IntegerTree
