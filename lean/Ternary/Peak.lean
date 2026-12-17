module

public import Ternary.GroupedRate

/-!
# Peak mass from fixed-order moment limits

The limit in depth is always taken first. No uniformity in q is used.
-/

@[expose] public section

noncomputable section

namespace Ternary
open Finset Real Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} {q : ℝ}

/-- Largest atom on a nonempty finite alphabet. -/
def peak (a : ι → ℝ) : ℝ := univ.sup' univ_nonempty a

theorem peak_pos (ha : Law a) : 0 < peak a := by
  obtain ⟨i,hi⟩ := ha.exists_pos
  exact hi.trans_le (le_sup' a (mem_univ i))

theorem peak_sandwich (ha : Law a) (hq : 1 < q) :
    peak a ^ q ≤ moment q a ∧ moment q a ≤ peak a ^ (q-1) := by
  constructor
  · obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' univ_nonempty a
    unfold peak
    rw [he]
    exact single_le_sum (fun j _ => rpow_nonneg (ha.nonneg j) _) hi
  · have hpt (i : ι) : a i ^ q ≤ a i * peak a ^ (q-1) := by
      rcases (ha.nonneg i).eq_or_lt with h | h
      · simp [← h, Real.zero_rpow (by linarith : q ≠ 0)]
      have ht : a i ^ (q-1) ≤ peak a ^ (q-1) :=
        rpow_le_rpow h.le (le_sup' a (mem_univ i)) (sub_nonneg.mpr hq.le)
      have hh := mul_le_mul_of_nonneg_left ht h.le
      rwa [Real.rpow_sub_one h.ne', mul_div_cancel₀ _ h.ne'] at hh
    refine (sum_le_sum (s := univ) (fun i _ => hpt i)).trans_eq ?_
    rw [← sum_mul, ha.total, one_mul]

private theorem root_peak_bounds (ha : Law a) (hq : 1 < q) (n : ℕ) :
    (moment q a ^ (n : ℝ)⁻¹) ^ (q-1)⁻¹ ≤ peak a ^ (n : ℝ)⁻¹ ∧
    peak a ^ (n : ℝ)⁻¹ ≤ (moment q a ^ (n : ℝ)⁻¹) ^ q⁻¹ := by
  obtain ⟨h1,h2⟩ := peak_sandwich ha hq
  have hp := (peak_pos ha).le
  have hm := (moment_pos ha q).le
  have hq' := zero_lt_one.trans hq
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  constructor
  · have he := rpow_le_rpow (rpow_nonneg hm _) (rpow_le_rpow hm h2 hn)
      (inv_pos.mpr (sub_pos.mpr hq)).le
    rw [← Real.rpow_mul hp, mul_comm (q-1), Real.rpow_mul hp,
      Real.rpow_rpow_inv (rpow_nonneg hp _) (sub_pos.mpr hq).ne'] at he
    exact he
  · have he := rpow_le_rpow (rpow_nonneg (rpow_nonneg hp _) _) (rpow_le_rpow
      (rpow_nonneg hp q) h1 hn) (inv_pos.mpr hq').le
    rw [← Real.rpow_mul hp, mul_comm q, Real.rpow_mul hp,
      Real.rpow_rpow_inv (rpow_nonneg hp _) hq'.ne'] at he
    exact he

/-- Abstract transfer from all fixed-order moment limits to the peak.
The alphabet may change with depth. -/
theorem peak_limit_of_moments {A : ℕ → Type*} [∀ n, Fintype (A n)]
    [∀ n, Nonempty (A n)] (ν : (n : ℕ) → A n → ℝ) (hν : ∀ n, Law (ν n))
    {z : ℝ} (hz : 0 < z)
    (hlim : ∀ q : ℝ, 1 < q → ∃ W : ℝ, z^q ≤ W ∧ W ≤ z^(q-1) ∧
      Tendsto (fun n : ℕ => moment q (ν n) ^ (n : ℝ)⁻¹) atTop (𝓝 W)) :
    Tendsto (fun n : ℕ => peak (ν n) ^ (n : ℝ)⁻¹) atTop (𝓝 z) := by
  have hconst : Tendsto (fun _ : ℝ => z) atTop (𝓝 z) := tendsto_const_nhds
  have hinv : Tendsto (fun q : ℝ => q⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have ht := hconst.rpow (hone.add hinv) (Or.inl hz.ne')
    rw [add_zero, Real.rpow_one] at ht
    obtain ⟨s,hs,h⟩ := ((eventually_gt_atTop 0).and
      (ht.eventually (lt_mem_nhds ha))).exists
    have hs' : 1 < s+1 := by linarith
    obtain ⟨W,hl,_,hw⟩ := hlim _ hs'
    have hu : a < W ^ s⁻¹ := by
      have h1 := rpow_le_rpow (rpow_nonneg hz.le _) hl (inv_pos.mpr hs).le
      rw [← Real.rpow_mul hz.le, add_mul, mul_inv_cancel₀ hs.ne', one_mul] at h1
      exact h.trans_le h1
    have h2 := hw.rpow_const (Or.inr (inv_pos.mpr hs).le)
    filter_upwards [h2.eventually (lt_mem_nhds hu)] with n hn
    have he := (root_peak_bounds (hν n) hs' n).1
    rw [add_sub_cancel_right] at he
    exact hn.trans_le he
  · intro b hb
    have ht := hconst.rpow (hone.sub hinv) (Or.inl hz.ne')
    rw [sub_zero, Real.rpow_one] at ht
    obtain ⟨s,hs,h⟩ := ((eventually_gt_atTop 1).and
      (ht.eventually (gt_mem_nhds hb))).exists
    obtain ⟨W,hl,hu,hw⟩ := hlim s hs
    have hs' := zero_lt_one.trans hs
    have h1 := rpow_le_rpow ((rpow_nonneg hz.le _).trans hl) hu (inv_pos.mpr hs').le
    rw [← Real.rpow_mul hz.le, sub_mul, mul_inv_cancel₀ hs'.ne', one_mul] at h1
    have h2 := hw.rpow_const (Or.inr (inv_pos.mpr hs').le)
    filter_upwards [h2.eventually (gt_mem_nhds (h1.trans_lt h))] with n hn
    exact (root_peak_bounds (hν n) hs n).2.trans_lt hn

/-- The elementary power-sum bounds for a discrete letter law, including
a countable alphabet. -/
theorem letter_moment_bounds {I : Type*} {weights : I → ℝ} {z : ℝ}
    (hn : ∀ i, 0 ≤ weights i) (ht : HasSum weights 1) (hz : IsGreatest (Set.range weights) z)
    (hq : 1 < q) : z^q ≤ ∑' i, weights i ^ q ∧ (∑' i, weights i ^ q) ≤ z^(q-1) := by
  have hu (i : I) : weights i ^ q ≤ weights i * z^(q-1) := by
    rcases (hn i).eq_or_lt with hi | hi
    · simp [← hi, Real.zero_rpow (by linarith : q ≠ 0)]
    have hle : weights i ≤ z := hz.2 ⟨i,rfl⟩
    have he := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hi.le hle (sub_nonneg.mpr hq.le)) hi.le
    rwa [Real.rpow_sub_one hi.ne', mul_div_cancel₀ _ hi.ne'] at he
  have ht' := ht.mul_right (z^(q-1))
  have hs := Summable.of_nonneg_of_le (fun i => rpow_nonneg (hn i) q) hu ht'.summable
  constructor
  · obtain ⟨i,hi⟩ := hz.1
    rw [← hi]
    exact hs.le_tsum i (fun j _ => rpow_nonneg (hn j) _)
  · exact (hs.tsum_le_tsum hu ht'.summable).trans_eq (ht'.tsum_eq.trans (one_mul _))

namespace ModBlock

variable {p : ℕ} [Fact p.Prime] {ν : Family p}

/-- Concrete hypotheses still to be verified for a given word process.
In particular the decomposition has to be constructed at the actual depths
n and L*n for each sufficiently large n. -/
structure GroupedModel {I : Type*} (weights : I → ℝ) (ν : Family p) : Prop where
  nonneg : ∀ i, 0 ≤ weights i
  total : HasSum weights 1
  tower : ∀ q : ℝ, 1 < q → Tower ν q
  merging : ∀ q : ℝ, 1 < q → ∀ n : ℕ, (∑' i, weights i ^ q)^n ≤ moment q (ν n)
  groups : ∀ q : ℝ, 1 < q → ∃ K L : ℕ, 0 < L ∧
    ∀ᶠ n : ℕ in atTop, Grouped ν q n (L*n) (K*n+2) (2*(∑' i, weights i ^ q)^n)

/-- Both root formulas (4) for a family satisfying the explicit grouped
decomposition. No construction of a particular Collatz word model is assumed
to be automatic. -/
theorem GroupedModel.limits {I : Type*} {weights : I → ℝ} {z : ℝ}
    (M : GroupedModel weights ν) (hz : IsGreatest (Set.range weights) z) :
    (∀ q : ℝ, 1 < q →
      Tendsto (fun n : ℕ => moment q (ν n) ^ (n : ℝ)⁻¹) atTop
        (𝓝 (max ((p : ℝ)^(1-q)) (∑' i, weights i ^ q)))) ∧
    Tendsto (fun n : ℕ => peak (ν n) ^ (n : ℝ)⁻¹) atTop
      (𝓝 (max (p : ℝ)⁻¹ z)) := by
  have hz' : 0 < z := by
    by_contra! hn
    have he : weights = 0 := funext fun i =>
      le_antisymm ((hz.2 (show weights i ∈ Set.range weights from ⟨i,rfl⟩)).trans hn) (M.nonneg i)
    have ht := M.total.tsum_eq
    simp [he] at ht
  have hlim (q : ℝ) (hq : 1 < q) :
      Tendsto (fun n : ℕ => moment q (ν n) ^ (n : ℝ)⁻¹) atTop
        (𝓝 (max ((p : ℝ)^(1-q)) (∑' i, weights i ^ q))) := by
    obtain ⟨K,L,hL,hg⟩ := M.groups q hq
    have hw := (rpow_pos_of_pos hz' q).trans_le
      (letter_moment_bounds M.nonneg M.total hz hq).1
    exact (M.tower q hq).grouped_root_limit hq hL hw hg (M.merging q hq)
  refine ⟨hlim, ?_⟩
  have hp := prime_real_pos p
  have hp' := inv_pos.mpr hp
  have hp1 : (p : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  apply peak_limit_of_moments ν (M.tower 2 (by norm_num)).law (lt_max_of_lt_right hz')
  intro q hq
  obtain ⟨hl,hu⟩ := letter_moment_bounds M.nonneg M.total hz hq
  have he : (p : ℝ)⁻¹ ^ (q-1) = (p : ℝ)^(1-q) := by
    rw [Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, neg_sub]
  refine ⟨_, ?_, ?_, hlim q hq⟩
  · rw [Real.rpow_max hp'.le hz'.le (zero_lt_one.trans hq).le]
    exact max_le_max ((Real.rpow_le_rpow_of_exponent_ge hp' hp1
      (show q-1 ≤ q by linarith)).trans_eq he) hl
  · rw [Real.rpow_max hp'.le hz'.le (sub_nonneg.mpr hq.le), he]
    exact max_le_max le_rfl hu

end ModBlock

end Ternary
