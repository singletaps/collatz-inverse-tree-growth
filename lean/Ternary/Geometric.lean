module

public import Ternary.Syracuse

/-!
# Uniform estimates for finite truncations of the geometric letter law
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Syracuse.Geometric

open Finset Filter Real
open scoped Topology

variable {K n m : ℕ} {q : ℝ}

open Ternary.ModBlock

/-- Normalizing factor on letters 1 through K. At all K ≥ 5 it lies
between 3 and 4. -/
def normalizer (K : ℕ) : ℝ := ∑ i : Fin K, (3/4 : ℝ)^i.val

def weights (K : ℕ) (i : Fin K) : ℝ := (3/4 : ℝ)^i.val / normalizer K

/-- Word probabilities for the finite product distribution. -/
def mass (K n : ℕ) : (Fin n → Fin K) → ℝ := iid (weights K) n

/-- Syracuse offsets for a truncated alphabet. All estimates below are
uniform in K. -/
def mu (K : ℕ) : Family 3 := (model K).dist (weights K)

theorem normalizer_bounds (hK : 5 ≤ K) : 3 ≤ normalizer K ∧ normalizer K ≤ 4 := by
  have he : normalizer K = ∑ j ∈ range K, (3/4 : ℝ)^j :=
    Fin.sum_univ_eq_sum_range _ _
  rw [he]
  constructor
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hK)
      (fun j _ _ => by positivity))
    norm_num [sum_range_succ]
  · have h := geom_sum_mul_neg (3/4 : ℝ) K
    linarith only [h,show (0:ℝ) ≤ (3/4:ℝ)^K by positivity]

theorem weights_law (hK : 5 ≤ K) : Law (weights K) := by
  have h0 : 0 < normalizer K := lt_of_lt_of_le (by norm_num) (normalizer_bounds hK).1
  refine ⟨fun i => div_nonneg (by positivity) h0.le, ?_⟩
  simp only [weights, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ h0.ne'

theorem mass_law (hK : 5 ≤ K) (n : ℕ) : Law (mass K n) := iid_law (weights_law hK) _

theorem tower (hK : 5 ≤ K) (hq : 1 < q) : Tower (mu K) q :=
  (model K).tower (weights_law hK) hq

theorem mu_law (hK : 5 ≤ K) (n : ℕ) : Law (mu K n) := (model K).dist_law (weights_law hK) n

theorem weights_le (hK : 5 ≤ K) (i : Fin K) : weights K i ≤ (3:ℝ)⁻¹ := by
  have h := (normalizer_bounds hK).1
  have he := pow_le_one₀ (n := i.val) (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num)
  rw [weights, div_le_iff₀ (lt_of_lt_of_le (by norm_num) h)]
  linarith only [h,he]

theorem weights_ge (hK : 5 ≤ K) (i : Fin K) :
    (3:ℝ)⁻¹ * (3/4 : ℝ)^(i.val+1) ≤ weights K i := by
  obtain ⟨hl,hu⟩ := normalizer_bounds hK
  rw [weights, pow_succ, le_div_iff₀ (lt_of_lt_of_le (by norm_num) hl)]
  have hp : 0 ≤ (3/4:ℝ)^i.val := by positivity
  linarith only [mul_le_mul_of_nonneg_left hu hp]

theorem mass_ge (hK : 5 ≤ K) (v : Fin n → Fin K) :
    (3:ℝ)⁻¹ ^ n * (3/4:ℝ)^(letters v).sum ≤ mass K n v := by
  have h := Finset.prod_le_prod₀ (s := univ)
    (fun i _ => by positivity) (fun i _ => weights_ge hK (v i))
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_pow_eq_pow_sum] at h
  simpa only [letters,List.sum_reverse,List.sum_ofFn,mass,iid] using h

theorem input_moment (hK : 5 ≤ K) (hq : 1 < q) (n : ℕ) :
    moment q (mass K n) ≤ (3:ℝ)^(-((q-1)*n)) := by
  let _ : Nonempty (Fin K) := ⟨⟨0,by omega⟩⟩
  have hw := weights_law hK
  have hpeak : peak (weights K) ≤ (3:ℝ)⁻¹ := by
    obtain ⟨i,_,h⟩ := exists_mem_eq_sup' univ_nonempty (weights K)
    exact h.le.trans (weights_le hK i)
  have hm := (peak_sandwich hw hq).2.trans
    (Real.rpow_le_rpow (peak_pos hw).le hpeak (sub_nonneg.mpr hq.le))
  rw [mass, iid_moment hw, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3), ← inv_pow]
  rw [Real.inv_rpow (by norm_num : (0:ℝ) ≤ 3)] at hm
  exact pow_le_pow_left₀ (moment_pos hw q).le hm n

theorem letter_exp (hK : 5 ≤ K) :
    ∑ i : Fin K, weights K i * (9/8:ℝ)^(i.val+1) ≤ 3 := by
  have he (i : Fin K) : weights K i * (9/8:ℝ)^(i.val+1) =
      ((9/8)/normalizer K) * (27/32:ℝ)^i.val := by
    rw [weights, pow_succ, show (27/32:ℝ) = (3/4)*(9/8) by norm_num, mul_pow]
    ring
  simp only [he, ← mul_sum, Fin.sum_univ_eq_sum_range (fun i => (27/32:ℝ)^i) K]
  have ht := geom_sum_mul_neg (27/32:ℝ) K
  have hn := (normalizer_bounds hK).1
  rw [div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hn)]
  linarith only [ht,hn,show 0 ≤ (27/32:ℝ)^K by positivity]

theorem product_exp (hK : 5 ≤ K) (n : ℕ) :
    (∑ v, mass K n v * (9/8:ℝ)^(letters v).sum) ≤ 3^n := by
  let f := fun i : Fin K => weights K i * (9/8:ℝ)^(i.val+1)
  have he (v : Fin n → Fin K) :
      mass K n v * (9/8:ℝ)^(letters v).sum = ∏ j, f (v j) := by
    simp only [mass, iid, letters, List.sum_reverse, List.sum_ofFn, f,
      prod_mul_distrib, prod_pow_eq_pow_sum]
  simp only [he]
  rw [← Fintype.prod_sum (fun _ : Fin n => f), prod_const, card_univ, Fintype.card_fin]
  have h0 : 0 ≤ ∑ i, f i :=
    sum_nonneg fun i _ => mul_nonneg ((weights_law hK).nonneg _) (by positivity)
  exact pow_le_pow_left₀ h0 (letter_exp hK) n

/-- The total mass beyond 20n is at most 3^(-n), uniformly in K. -/
theorem tail_mass (hK : 5 ≤ K) (n : ℕ) :
    (∑ v, if 20*n < (letters v).sum then mass K n v else 0) ≤ ((3:ℝ)⁻¹)^n := by
  apply le_of_mul_le_mul_left _ (show 0 < (9/8:ℝ)^(20*n) by positivity)
  rw [mul_sum]
  refine le_trans ?_ ((product_exp hK n).trans ?_)
  · apply sum_le_sum
    intro v _
    have h0 := (mass_law hK n).nonneg v
    split
    next hs =>
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 9/8) hs.le) h0
    next => exact (mul_zero _).le.trans (mul_nonneg h0 (by positivity))
  · rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end Ternary.Syracuse.Geometric
