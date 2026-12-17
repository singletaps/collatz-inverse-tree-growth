module

public import Ternary.Pruned
public import Ternary.Information

/-!
# Uniform lower growth from block counts

A weighted binomial maximum gives the needed alphabet size without
asymptotic factorial estimates. An extra even step preserves the pruned
inverse tree, so bounds on one arithmetic progression extend to all times.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Shortcut

open Finset Filter
open scoped Topology

/-- An extra initial doubling in the inverse tree preserves the unit
condition and gives an injection into the next level. -/
theorem pruned_card_mono (t : ℕ) : Monotone (fun k => (pruned k t).card) := by
  apply monotone_nat_of_le_succ
  intro k
  apply card_le_card_of_injOn (fun x => 2*x)
  · intro x hx
    obtain ⟨hx,hu⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_pre.mpr ?_, ?_⟩
    · have he : T (2*x) = x := by simp [T]
      rw [Function.iterate_succ_apply, he]
      exact mem_pre.mp hx
    · intro h
      exact (Nat.prime_three.dvd_mul.mp h).elim (by decide : ¬ 3 ∣ 2) hu
  · intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h

namespace Growth

/-- The number of choices of a positive word of length a and sum 4a. -/
def alphabet (a : ℕ) : ℕ := Nat.choose (4*a-1) (a-1)

/-- The term with j factors of 1 in the expansion of (1+3)^(4a). -/
def term (a j : ℕ) : ℕ := Nat.choose (4*a) j * 3^(4*a-j)

theorem neighbor {a j : ℕ} (h : j < 4*a) :
    3*(j+1) * term a (j+1) = (4*a-j) * term a j := by
  have he : 3^(4*a-j) = 3^(4*a-(j+1)) * 3 := by
    rw [← pow_succ]
    congr 1
    omega
  unfold term
  rw [he]
  calc
    _ = ((4*a).choose (j+1) * (j+1)) * 3^(4*a-(j+1)) * 3 := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq]; ring

/-- The weighted binomial coefficients attain their maximum at exactly
the index needed for the block alphabet. -/
theorem modal {a j : ℕ} (h : j ≤ 4*a) : term a j ≤ term a a := by
  rcases le_total j a with hj | hj
  · refine Nat.decreasingInduction (motive := fun i _ => term a i ≤ term a a) ?_
      le_rfl hj
    intro i hi ih
    have hs : 3*(i+1) ≤ 4*a-i := by omega
    refine le_trans (Nat.le_of_mul_le_mul_left ?_ (show 0 < 3*(i+1) by omega)) ih
    rw [neighbor (by omega : i < 4*a)]
    exact Nat.mul_le_mul_right _ hs
  · revert h
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih =>
      intro h
      have hs : 4*a-j ≤ 3*(j+1) := by omega
      refine le_trans (Nat.le_of_mul_le_mul_left ?_ (show 0 < 3*(j+1) by omega))
        (ih (by omega))
      rw [neighbor (by omega : j < 4*a)]
      exact Nat.mul_le_mul_right _ hs

theorem central (a : ℕ) (ha : 0 < a) :
    Nat.choose (4*a) a = 4 * alphabet a := by
  have h := Nat.add_one_mul_choose_eq (4*a-1) (a-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 4*a), Nat.sub_add_cancel ha] at h
  apply Nat.eq_of_mul_eq_mul_left ha
  unfold alphabet
  rw [mul_comm a ((4*a).choose a), ← h]
  ring

/-- Exact integer inequality underlying the alphabet growth estimate. -/
theorem weighted_lower (a : ℕ) (ha : 0 < a) :
    4^(4*a) ≤ (4*a+1) * (4*alphabet a*3^(3*a)) := by
  have he : 4^(4*a) = ∑ j ∈ range (4*a+1), term a j := by
    change (1+3)^(4*a) = _
    rw [add_pow]
    apply sum_congr rfl
    intro j _
    simp [term, mul_comm]
  rw [he]
  have hm := sum_le_sum (s := range (4*a+1))
    (fun j hj => modal (a := a) (Nat.le_of_lt_succ (mem_range.mp hj)))
  simpa only [sum_const, card_range, smul_eq_mul, term, central a ha,
    show 4*a-a = 3*a by omega] using hm

theorem alphabet_lower (a : ℕ) (ha : 0 < a) :
    (256/27 : ℝ)^a ≤ 20*a*alphabet a := by
  have h : (4 : ℝ)^(4*a) ≤ (4*a+1) * (4*alphabet a*3^(3*a)) := by
    exact_mod_cast weighted_lower a ha
  rw [pow_mul, pow_mul] at h
  norm_num at h
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  rw [div_pow, div_le_iff₀ (by positivity)]
  have he : 0 ≤ (alphabet a : ℝ) * 27^a := by positivity
  linarith only [h, mul_le_mul_of_nonneg_right h1 he]

/-- Any strict gap in the base absorbs the fixed polynomial cost. -/
theorem absorb_polynomial (k : ℕ) (C : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ)^k * x^n < y^n := by
  have hy := hx.trans_lt hxy
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (div_nonneg hx hy.le) ((div_lt_one hy).mpr hxy)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change C * ((n : ℝ)^k * (x/y)^n) < 1 at hn
  rwa [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (pow_pos hy n), ← mul_assoc] at hn

/-- The strict inequality 256 > 243 makes the alphabet larger than the
depth-d residue ring for every sufficiently large a. -/
theorem alphabet_large :
    ∀ᶠ a : ℕ in atTop, 3^(a+a+2) < alphabet a := by
  have ht := absorb_polynomial 1 180 (by norm_num : (0:ℝ) ≤ 9)
    (by norm_num : (9:ℝ) < 256/27)
  filter_upwards [eventually_ge_atTop 1, ht] with a ha ht'
  have hu := ht'.trans_le (alphabet_lower a ha)
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr (show 0 < a from ha)
  have h : (3:ℝ)^(a+a+2) < (alphabet a : ℝ) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 20*(a : ℝ) by positivity)
    rw [show a+a+2 = 2*a+2 by omega, pow_add, pow_mul]
    norm_num at hu ⊢
    linarith only [hu]
  exact_mod_cast h

/-- The usable number of paths per long block beats b^(4d+1) whenever
b is strictly below 4/3. The comparison already pays for the factor 4*3^d
and the extra step in 4d+1. -/
theorem alphabet_gain {b : ℝ} (hb : 0 < b) (hb' : b < 4/3) :
    ∀ᶠ a : ℕ in atTop,
      4*(3:ℝ)^(a+a+2)*b^(4*(a+a+2)+1) < (alphabet a : ℝ)^2 := by
  have hx : 0 ≤ 9*b^8 := by positivity
  have hxy : 9*b^8 < ((256/27:ℝ)^2) := by
    rw [show (256/27:ℝ)^2 = 9*(4/3:ℝ)^8 by norm_num]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hb' hb.le (by decide)) (by norm_num)
  have ht := absorb_polynomial 2 (14400*b^9) hx hxy
  filter_upwards [eventually_ge_atTop 1, ht] with a ha h
  rw [← pow_mul, Nat.mul_comm 2 a, pow_mul] at h
  have hu := h.trans_le (pow_le_pow_left₀ (by positivity) (alphabet_lower a ha) 2)
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr (show 0 < a from ha)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (20*(a : ℝ))^2 by positivity)
  rw [show 4*(a+a+2)+1 = 8*a+9 by omega, show a+a+2 = 2*a+2 by omega,
    pow_add, pow_mul, pow_add, pow_mul]
  rw [mul_pow (9:ℝ) _ a] at hu
  norm_num
  convert hu using 1 <;> ring

/-- A comparison along the progression L*r+1 gives a uniform estimate
at every sufficiently large integer time. -/
theorem interpolate {L N : ℕ} {A b : ℝ} (hL : 0 < L) (hA : 0 < A) (hb : 1 ≤ b)
    (hg : A * b^L < (N : ℝ)^2)
    (hf : ∀ᶠ r : ℕ in atTop, ∀ t : ℕ, ¬3 ∣ t →
      (N : ℝ)^(2*r) ≤ 2*A^r * ((pruned (L*r+1) t).card : ℝ)) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℕ, ¬3 ∣ t → b^k ≤ ((pruned k t).card : ℝ) := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have he := absorb_polynomial 0 (2*b^L) (by positivity) hg
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hf.and he)
  filter_upwards [eventually_ge_atTop (L*R+1)] with k hk
  intro t ht
  let r := (k-1)/L
  have hr : R ≤ r := (Nat.le_div_iff_mul_le hL).mpr
    (by rw [Nat.mul_comm]; omega)
  have hlow : L*r+1 ≤ k := by
    have h := Nat.mul_div_le (k-1) L
    unfold r
    omega
  have hhigh : k ≤ L*(r+1) := by
    have h := Nat.lt_mul_div_succ (k-1) hL
    unfold r
    omega
  obtain ⟨hbound,hgain⟩ := hR r hr
  rw [pow_zero, mul_one, ← pow_mul] at hgain
  refine (pow_le_pow_right₀ hb hhigh).trans (le_trans ?_
    (Nat.cast_le.mpr (pruned_card_mono t hlow)))
  apply le_of_mul_le_mul_left _ (show 0 < 2*A^r by positivity)
  calc
    2*A^r * b^(L*(r+1)) = 2*b^L * (A*b^L)^r := by
      rw [pow_mul, pow_succ, mul_pow]
      ring
    _ ≤ (N : ℝ)^(2*r) := hgain.le
    _ ≤ _ := hbound t ht

end Growth


/-- The lower half of the exponential growth law, uniform over all roots
not divisible by 3. All input parameters in the finite estimate are explicit. -/
theorem uniform_lower_of_blocks
    (hf : ∀ a : ℕ, 0 < a → 3^(a+a+2) < Nat.choose (4*a-1) (a-1) →
      ∀ᶠ r : ℕ in atTop, ∀ t : ℕ, ¬3 ∣ t →
        (Nat.choose (4*a-1) (a-1) : ℝ)^(2*r) ≤
          2 * (4 * (3 : ℝ)^(a+a+2))^r *
            ((pruned ((4*(a+a+2)+1)*r+1) t).card : ℝ)) :
    ∀ b : ℝ, 0 < b → b < 4/3 →
      ∀ᶠ k : ℕ in atTop, ∀ t : ℕ, ¬3 ∣ t → b^k ≤ ((pruned k t).card : ℝ) := by
  intro b hb hb'
  let B := max 1 b
  have hB : 1 ≤ B := le_max_left _ _
  have hB' : B < 4/3 := max_lt (by norm_num) hb'
  have hg := Growth.alphabet_gain (zero_lt_one.trans_le hB) hB'
  obtain ⟨a,ha,hN,hgain⟩ := ((eventually_ge_atTop 1).and
    (Growth.alphabet_large.and hg)).exists
  have hu := Growth.interpolate (by omega) (by positivity) hB hgain (hf a ha hN)
  filter_upwards [hu] with k hk
  intro t ht
  exact (pow_le_pow_left₀ hb.le (le_max_right _ _) k).trans (hk t ht)

end Ternary.Shortcut
