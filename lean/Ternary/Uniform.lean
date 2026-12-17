module

public import Ternary.GeometricCount
public import Ternary.Mean

/-!
# Uniform growth in the full and pruned shortcut inverse trees
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Shortcut
open Finset Filter Real
open scoped Topology

/-- The finite lower-bound input, kept separate from the unconditional
upper bound. The same starting index must work for every unit target. -/
def FiniteBlockLower : Prop :=
  ∀ a : ℕ, 0 < a → 3^(a+a+2) < Nat.choose (4*a-1) (a-1) →
    ∀ᶠ r : ℕ in atTop, ∀ t : ℕ, ¬3 ∣ t →
      (Nat.choose (4*a-1) (a-1) : ℝ)^(2*r) ≤
        2 * (4 * (3 : ℝ)^(a+a+2))^r *
          ((pruned ((4*(a+a+2)+1)*r+1) t).card : ℝ)

/-- Combining the two bounds, with the sole remaining finite input explicit. -/
theorem uniform_growth_of_blocks (hf : FiniteBlockLower) {b c : ℝ}
    (hb : 0 < b) (hb' : b < 4/3) (hc : 4/3 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℕ, ¬3 ∣ t →
      b^k ≤ ((pruned k t).card : ℝ) ∧
      ((pruned k t).card : ℝ) ≤ ((pre k t).card : ℝ) ∧
      ((pre k t).card : ℝ) ≤ c^k := by
  filter_upwards [uniform_lower_of_blocks hf b hb hb',uniform_upper c hc] with k h₁ h₂
  exact fun t ht => ⟨h₁ t ht, Nat.cast_le.mpr (pruned_le_full _ _), h₂ t⟩

/-- Uniform convergence of both kth roots on all unit targets. -/
theorem uniform_roots_of_blocks (hf : FiniteBlockLower) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℕ, ¬3 ∣ t →
      |((pruned k t).card : ℝ)^(k : ℝ)⁻¹ - 4/3| < ε ∧
      |((pre k t).card : ℝ)^(k : ℝ)⁻¹ - 4/3| < ε := by
  let b := max (1:ℝ) (4/3 - ε/2)
  let c := 4/3 + ε/2
  have hb : 0 < b := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hb' : b < 4/3 := max_lt (by norm_num) (sub_lt_self _ (half_pos hε))
  have hc : 4/3 < c := lt_add_of_pos_right _ (half_pos hε)
  filter_upwards [uniform_growth_of_blocks hf hb hb' hc, eventually_gt_atTop 0] with k h hk
  intro t ht
  obtain ⟨h1,h2,h3⟩ := h t ht
  have he (x : ℝ) (hx : 0 ≤ x) (hl : b^k ≤ x) (hu : x ≤ c^k) :
      |x^(k : ℝ)⁻¹ - 4/3| < ε := by
    have h0 : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have he₁ := rpow_le_rpow (pow_nonneg hb.le k) hl h0
    have he₂ := rpow_le_rpow hx hu h0
    rw [Real.pow_rpow_inv_natCast hb.le hk.ne'] at he₁
    rw [Real.pow_rpow_inv_natCast (hb.le.trans (hb'.trans hc).le) hk.ne'] at he₂
    have hb'' : 4/3 - ε/2 ≤ b := le_max_right _ _
    unfold c at he₂
    exact abs_lt.mpr ⟨by linarith only [he₁,hb'',hε], by linarith only [he₂,hε]⟩
  exact ⟨he _ (Nat.cast_nonneg _) h1 (h2.trans h3), he _ (Nat.cast_nonneg _) (h1.trans h2) h3⟩

/-- Multiples of three have no odd predecessor. -/
theorem pre_of_three_dvd (k : ℕ) {t : ℕ} (ht : 3 ∣ t) : pre k t = {2^k*t} := by
  induction k with
  | zero =>
    ext x
    rw [mem_pre,mem_singleton]
    simp
  | succ k ih =>
    ext x
    have he : T x ∈ pre k t ↔ T x = 2^k*t := by rw [ih,mem_singleton]
    rw [mem_pre] at he
    rw [mem_pre, Function.iterate_succ_apply, he, mem_singleton, pow_succ', mul_assoc]
    have hd : 3 ∣ 2^k*t := dvd_mul_of_dvd_right ht _
    unfold T
    split <;> omega

theorem pruned_of_three_dvd (k : ℕ) {t : ℕ} (ht : 3 ∣ t) : pruned k t = ∅ := by
  have hd : 3 ∣ 2^k*t := dvd_mul_of_dvd_right ht _
  simp [pruned,pre_of_three_dvd k ht,hd]

/-- Maximum over one complete period of targets. -/
def maxCount (k : ℕ) : ℕ := (range (3^k)).sup (fun t => (pre k t).card)

theorem pre_le_maxCount (k t : ℕ) : (pre k t).card ≤ maxCount k := by
  have h : (pre k t).card = (pre k (t % 3^k)).card := by
    rw [← count_eq, ← count_eq]
    exact periodic _ (by simp [Nat.ModEq])
  rw [h]
  exact le_sup (f := fun t => (pre k t).card) (mem_range.mpr (Nat.mod_lt _ (by positivity)))

theorem mean_le_maxCount (k : ℕ) : (4/3:ℝ)^k ≤ (maxCount k : ℝ) := by
  obtain ⟨t,_,ht⟩ := exists_large k
  have h : 4^k ≤ 3^k * maxCount k :=
    ht.trans (Nat.mul_le_mul_left _ (pre_le_maxCount k t))
  rw [div_pow, div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast h

/-- The maximum exponential rate is unconditional, using the exact mean
for the lower bound. This alone gives no lower bound for a specified unit. -/
theorem maxCount_root_limit :
    Tendsto (fun k : ℕ => (maxCount k : ℝ)^(k : ℝ)⁻¹) atTop (𝓝 (4/3:ℝ)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [eventually_gt_atTop 0] with k hk
    have h := rpow_le_rpow (by positivity) (mean_le_maxCount k)
      (inv_nonneg.mpr (Nat.cast_nonneg k : (0:ℝ) ≤ k))
    rw [Real.pow_rpow_inv_natCast (by norm_num) hk.ne'] at h
    exact hx.trans_le h
  · intro x hx
    obtain ⟨b,hb,hb'⟩ := exists_between hx
    have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb.le
    filter_upwards [uniform_upper b hb,eventually_gt_atTop 0] with k he hk
    obtain ⟨t,_,ht⟩ := exists_max_image (range (3^k)) (fun t => (pre k t).card)
      ⟨0,mem_range.mpr (by positivity)⟩
    have h1 : maxCount k ≤ (pre k t).card := Finset.sup_le ht
    have h2 := (Nat.cast_le.mpr h1).trans (he t)
    have h := rpow_le_rpow (Nat.cast_nonneg _) h2
      (inv_nonneg.mpr (Nat.cast_nonneg k : (0:ℝ) ≤ k))
    rw [Real.pow_rpow_inv_natCast hb0.le hk.ne'] at h
    exact h.trans_lt hb'

end Ternary.Shortcut
