module

public import Ternary.GeometricPeak

/-!
# The untruncated geometric law by finite exhaustion
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Syracuse.Geometric

open Finset Filter Real
open scoped Topology

variable {K n m : ℕ} {q : ℝ}

open Ternary.ModBlock Ternary.Words

/-- The positive letter represented by j is j+1. -/
def letter (j : ℕ) : ℝ := (1/4) * (3/4:ℝ)^j

theorem letter_total : HasSum letter 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (3/4:ℝ))
    (by norm_num)).mul_left (1/4:ℝ)
  norm_num at h
  exact h

/-- Product probability of a word in a genuinely infinite alphabet. -/
def wordMass (n : ℕ) (v : Fin n → ℕ) : ℝ := ∏ i, letter (v i)

/-- The same Syracuse word map, without an alphabet cutoff. -/
def wordCode (n : ℕ) (v : Fin n → ℕ) : ZMod (3^n) :=
  residue n (List.ofFn (fun i => v i + 1)).reverse

/-- A residue probability summed over all positive words of length n. -/
def fullLaw (n : ℕ) (t : ZMod (3^n)) : ℝ :=
  ∑' v : Fin n → ℕ, if wordCode n v = t then wordMass n v else 0

def forget (v : Fin n → Fin K) (i : Fin n) : ℕ := (v i).val

theorem forget_injective : Function.Injective (forget (K := K) (n := n)) :=
  fun _ _ h => funext (fun i => Fin.ext (congrFun h i))

theorem wordMass_nonneg (v : Fin n → ℕ) : 0 ≤ wordMass n v :=
  prod_nonneg fun _ _ => by unfold letter; positivity

theorem wordMass_le (hK : 5 ≤ K) (v : Fin n → Fin K) :
    wordMass n (forget v) ≤ mass K n v := by
  apply Finset.prod_le_prod₀
  · intro i _
    unfold letter
    positivity
  intro i _
  have h := weights_ge hK (v i)
  rw [pow_succ] at h
  change (1/4:ℝ)*(3/4:ℝ)^(v i).val ≤ weights K (v i)
  linarith only [h]

/-- Every finite set of infinite-alphabet words lies in one box. -/
theorem box_exists (A : Finset (Fin n → ℕ)) :
    ∃ K ≥ 5, A ⊆ univ.image (forget (K := K) (n := n)) := by
  let M := A.sup (fun v => univ.sup v)
  refine ⟨M+5,by omega,?_⟩
  intro v hv
  have he (i : Fin n) : v i ≤ M :=
    (le_sup (f := v) (mem_univ i)).trans (le_sup (f := fun u => univ.sup u) hv)
  let x := fun i => (⟨v i, by have := he i; omega⟩ : Fin (M+5))
  exact mem_image.mpr ⟨x,mem_univ _,rfl⟩

theorem partial_mass_le (A : Finset (Fin n → ℕ)) :
    ∑ v ∈ A, wordMass n v ≤ 1 := by
  obtain ⟨K,hK,hA⟩ := box_exists A
  refine (sum_le_sum_of_subset_of_nonneg hA (fun v _ _ => wordMass_nonneg v)).trans ?_
  rw [sum_image forget_injective.injOn]
  exact (sum_le_sum (fun v _ => wordMass_le hK v)).trans_eq (mass_law hK n).total

theorem wordMass_summable (n : ℕ) : Summable (wordMass n) :=
  summable_of_sum_le (fun v => wordMass_nonneg v) partial_mass_le

theorem wordMass_total (n : ℕ) : HasSum (wordMass n) 1 := by
  have hs := wordMass_summable n
  have h1 : ∑' v, wordMass n v ≤ 1 := hs.tsum_le_of_sum_le partial_mass_le
  have h2 : 1 ≤ ∑' v, wordMass n v := by
    have ht := letter_total.tendsto_sum_nat.pow n
    rw [one_pow] at ht
    apply le_of_tendsto ht
    exact Eventually.of_forall fun K => by
      have h := hs.sum_le_tsum (univ.image (forget (n := n) (K := K)))
        (fun v _ => wordMass_nonneg v)
      rw [sum_image forget_injective.injOn] at h
      have he := Fintype.prod_sum (fun _ : Fin n => fun i : Fin K => letter i.val)
      rw [prod_const,card_univ,Fintype.card_fin,Fin.sum_univ_eq_sum_range letter] at he
      rw [he]
      exact h
  exact (le_antisymm h1 h2) ▸ hs.hasSum

theorem atom_summable (t : ZMod (3^n)) :
    Summable (fun v => if wordCode n v = t then wordMass n v else 0) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (wordMass_summable n)
  · intro v
    split
    · exact wordMass_nonneg _
    · exact le_rfl
  · intro v
    split
    · exact le_rfl
    · exact wordMass_nonneg _

/-- Normalization of the full countable product pushforward. -/
theorem fullLaw_law (n : ℕ) : Law (fullLaw n) where
  nonneg t := by
    apply tsum_nonneg
    intro v
    split
    · exact wordMass_nonneg _
    · exact le_rfl
  total := by
    have he := Summable.tsum_finsetSum (s := univ)
      (f := fun t v => if wordCode n v = t then wordMass n v else 0)
      (fun t _ => atom_summable t)
    unfold fullLaw
    rw [← he]
    simpa using (wordMass_total n).tsum_eq

/-- The full atom is bounded by any bound that holds across all sufficiently
large finite alphabets. -/
theorem fullLaw_le (t : ZMod (3^n)) {A : ℝ} (h : ∀ K ≥ 5, mu K n t ≤ A) :
    fullLaw n t ≤ A := by
  apply (atom_summable t).tsum_le_of_sum_le
  intro B
  obtain ⟨K,hK,hB⟩ := box_exists B
  refine le_trans (sum_le_sum_of_subset_of_nonneg hB ?_) ?_
  · intro v _ _
    split
    · exact wordMass_nonneg _
    · exact le_rfl
  rw [sum_image forget_injective.injOn]
  refine le_trans ?_ (h K hK)
  change _ ≤ push ((model K).code n) (mass K n) t
  apply sum_le_sum
  intro v _
  change (if (model K).code n v = t then wordMass n (forget v) else 0) ≤ _
  split
  · exact wordMass_le hK v
  · exact le_rfl

/-- Equation (9) for the exact, untruncated geometric distribution. -/
theorem full_peak_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ZMod (3^n), fullLaw n t ≤ (3:ℝ)^(-((1-ε)*n)) := by
  obtain ⟨N,h⟩ := peak_bound hε
  filter_upwards [eventually_ge_atTop N] with n hn
  exact fun t => fullLaw_le t (fun K hK => h n hn K hK t)

/-- The maximum mass has exact nth-root limit 1/3. -/
theorem full_peak_limit :
    Tendsto (fun n : ℕ => peak (fullLaw n) ^ (n : ℝ)⁻¹) atTop (𝓝 (3:ℝ)⁻¹) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h : 1 ≤ (3:ℝ)^n * peak (fullLaw n) := by
      have hu := sum_le_sum (s := univ) (fun z _ =>
        show fullLaw n z ≤ peak (fullLaw n) from le_sup' _ (mem_univ z))
      rwa [(fullLaw_law n).total, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat] at hu
    have he : (3:ℝ)⁻¹^n ≤ peak (fullLaw n) := by
      rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
      exact h
    have hv := rpow_le_rpow (by positivity) he
      (inv_nonneg.mpr (Nat.cast_nonneg n : (0:ℝ) ≤ n))
    rw [Real.pow_rpow_inv_natCast (by norm_num) hn.ne'] at hv
    exact hb.trans_le hv
  · intro b hb
    obtain ⟨c,hc,hc'⟩ := exists_between hb
    have hc1 : 1 < 3*c := by linarith only [hc]
    let ε := log (3*c) / log 3
    have hε : 0 < ε := div_pos (Real.log_pos hc1) (Real.log_pos (by norm_num))
    have he : (3:ℝ)^(-(1-ε)) = c := by
      rw [neg_sub, Real.rpow_sub (by norm_num : (0:ℝ) < 3), Real.rpow_one,
        Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3)]
      unfold ε
      rw [mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 3)).ne',
        Real.exp_log (zero_lt_one.trans hc1)]
      ring
    filter_upwards [full_peak_bound hε,eventually_gt_atTop 0] with n hn hn'
    have h : peak (fullLaw n) ≤ c^n := by
      obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fullLaw n)
      have h1 := hn i
      rw [← neg_mul, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3), he] at h1
      exact hi.le.trans h1
    have hv := rpow_le_rpow (peak_pos (fullLaw_law n)).le h
      (inv_nonneg.mpr (Nat.cast_nonneg n : (0:ℝ) ≤ n))
    rw [Real.pow_rpow_inv_natCast (by linarith only [hc]) hn'.ne'] at hv
    exact hv.trans_lt hc'

/-- Every real order q>1 has the uniform-distribution exponential rate
for the untruncated geometric letter law. -/
theorem full_moment_limit (hq : 1 < q) :
    Tendsto (fun n : ℕ => moment q (fullLaw n) ^ (n : ℝ)⁻¹) atTop (𝓝 ((3:ℝ)^(1-q))) := by
  have hp : (0:ℝ) < 3 := by norm_num
  have ht := full_peak_limit.rpow_const (Or.inr (sub_nonneg.mpr hq.le))
  rw [Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, neg_sub] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h := fullLaw_law n
    have h1 := score_le h h (fun _ h => h) q
    have h2 := ent_le_card h
    rw [ZMod.card, Nat.cast_pow, Nat.cast_ofNat, log_pow] at h2
    have hlow : ((3:ℝ)^(1-q))^n ≤ moment q (fullLaw n) := by
      rw [← Real.log_le_log_iff (pow_pos (rpow_pos_of_pos hp _) n) (moment_pos h q),
        Real.log_pow, Real.log_rpow hp]
      unfold ent at h1 h2
      linarith only [h1,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hq.le)]
    have he := rpow_le_rpow (pow_nonneg (rpow_nonneg hp.le _) n) hlow
      (inv_nonneg.mpr (Nat.cast_nonneg n : (0:ℝ) ≤ n))
    rwa [Real.pow_rpow_inv_natCast (rpow_nonneg hp.le _) hn.ne'] at he
  · filter_upwards with n
    have h := fullLaw_law n
    have hu := rpow_le_rpow (moment_pos h q).le (peak_sandwich h hq).2
      (inv_nonneg.mpr (Nat.cast_nonneg n : (0:ℝ) ≤ n))
    rw [← Real.rpow_mul (peak_pos h).le, mul_comm (q-1),
      Real.rpow_mul (peak_pos h).le] at hu
    exact hu

end Ternary.Syracuse.Geometric
