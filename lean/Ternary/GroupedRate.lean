module

public import Ternary.Grouped

/-!
# Saturation of the exponent for an abstract grouped law

The hypotheses isolate the missing probabilistic application. In particular,
constructing the grouped law for an infinite-alphabet word process is not
performed by the theorems of this module.
-/

@[expose] public section

noncomputable section

namespace Ternary.ModBlock

open Finset Real Filter
open scoped Topology

variable {p n m K L : ℕ} [Fact p.Prime] {ν : Family p}
    {q ω h c η : ℝ}

/-- An elementary linear bound absorbs the power of the number of groups. -/
theorem polynomial_loss (p K : ℕ) [Fact p.Prime] (hq : 1 < q) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, log 3 + (q-1)*log ((K*n+2 : ℕ) : ℝ) ≤ η*n*log p := by
  have hp := log_prime_pos p
  have hq' := sub_pos.mpr hq
  let d := η * log p / 2
  let B := (q-1)*((K : ℝ)+2)
  let ε := d / B
  have hd : 0 < d := half_pos (mul_pos hη hp)
  have hB : 0 < B := mul_pos hq' (by positivity)
  have he : 0 < ε := div_pos hd hB
  have he' : B * ε = d := mul_div_cancel₀ _ hB.ne'
  let A := log 3 - (q-1)*log ε
  obtain ⟨N,hN⟩ := exists_nat_gt (A / d)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn'
  have hlarge : A < n*d := (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn'
  let x := ((K*n+2 : ℕ) : ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ ((K : ℝ)+2)*n := by
    unfold x
    push_cast
    linarith only [hn1]
  have hlog := Real.log_le_sub_one_of_pos (mul_pos he hx)
  rw [Real.log_mul he.ne' hx.ne'] at hlog
  have hu := mul_le_mul_of_nonneg_left
    (hlog.trans (sub_le_self _ zero_le_one)) hq'.le
  have hv := mul_le_mul_of_nonneg_left hx' (mul_pos hq' he).le
  have hw : (q-1)*((K : ℝ)+2)*ε*n = η*log p/2*n :=
    congrArg (fun z : ℝ => z * n) he'
  change log 3 + (q-1)*log x ≤ _
  unfold A d at hlarge
  linarith only [hu, hv, hw, hlarge]

theorem Tower.power_lower (T : Tower ν q) (hq : 1 < q) (n : ℕ) :
    (p : ℝ) ^ (-(sigma ν q * n)) ≤ moment q (ν n) := by
  have hp := prime_real_pos p
  rw [← Real.log_le_log_iff (rpow_pos_of_pos hp _) (moment_pos (T.law _) _),
    Real.log_rpow hp, ← neg_mul]
  exact T.global hq n

theorem Tower.eventual_upper (T : Tower ν q) (hq : 1 < q) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, log (moment q (ν n)) ≤ -(sigma ν q - η)*n*log p := by
  have ht := (T.convergence hq).eventually (lt_mem_nhds (sub_lt_self _ hη))
  filter_upwards [ht, eventually_ge_atTop 1] with n hn hn'
  change sigma ν q - η < rate ν q n at hn
  rw [rate, lt_neg, div_lt_iff₀ (Nat.cast_pos.mpr (show 0 < n from hn')),
    logZ, div_lt_iff₀ (log_prime_pos p)] at hn
  exact hn.le

/-- Comparison with the product of the two ungrouped power sums. -/
theorem Grouped.log_gain (T : Tower ν q) (hq : 1 < q) (hω : 0 < ω)
    (hf : FlatAt ν q ω ((p : ℝ)^(-(c*m))) m)
    (hg : Grouped ν q n m (K*n+2) (2*(p : ℝ)^(-(h*n))))
    (h1 : η*n ≤ c*m) (h2 : η*n + q*ω*m ≤ (h-sigma ν q)*n) :
    log (moment q (ν (n+m))) ≤ log (moment q (ν n)) + log (moment q (ν m)) -
      η*n*log p + (log 3 + (q-1)*log ((K*n+2 : ℕ) : ℝ)) := by
  let Z := fun k => moment q (ν k)
  let F := (p : ℝ)^(-(c*m))
  let A := (p : ℝ)^(-(η*n))
  let R := (p : ℝ)^(q*ω*m)
  let r := ((K*n+2 : ℕ) : ℝ)
  have hp := prime_real_pos p
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hz (k) : 0 < Z k := moment_pos (T.law k) q
  have hr : 0 < r := by unfold r; positivity
  have hA : 0 < A := rpow_pos_of_pos hp _
  have hF : F ≤ A := rpow_le_rpow_of_exponent_le hp' (neg_le_neg h1)
  have hR : R * (p : ℝ)^(-(h*n)) ≤ A * Z n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (T.power_lower hq n) hA.le)
    unfold R A
    rw [← Real.rpow_add hp, ← Real.rpow_add hp]
    exact rpow_le_rpow_of_exponent_le hp' (by linarith only [h2])
  have hbound : Z (n+m) ≤ r^(q-1) * (3 * A * Z n * Z m) := by
    refine (hg.bound T hq hω (rpow_nonneg hp.le _) hf).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hz m).le)
        (rpow_nonneg hr.le _))
    change F * Z n + R * (2*(p : ℝ)^(-(h*n))) ≤ 3*A*Z n
    linarith only [hR, mul_le_mul_of_nonneg_right hF (hz n).le]
  have hu := Real.log_le_log (hz _) hbound
  have h3 : (0:ℝ) < 3 := by norm_num
  have ht := mul_pos h3 hA
  rw [Real.log_mul (rpow_pos_of_pos hr _).ne'
      (mul_pos (mul_pos ht (hz n)) (hz m)).ne',
      Real.log_mul (mul_pos ht (hz n)).ne' (hz m).ne',
      Real.log_mul ht.ne' (hz n).ne', Real.log_mul h3.ne' hA.ne',
      Real.log_rpow hr, Real.log_rpow hp] at hu
  change log (Z (n+m)) ≤ log (Z n) + log (Z m) - η*n*log p + (log 3 + (q-1)*log r)
  linarith only [hu]

/-- Abstract saturation theorem. The grouping hypothesis charges conditional
offsets and any exceptional groups at an exponential rate h. -/
theorem Tower.sigma_lower_of_grouped (T : Tower ν q) (hq : 1 < q) (hL : 0 < L)
    (hg : ∀ᶠ n : ℕ in atTop,
      Grouped ν q n (L*n) (K*n+2) (2*(p : ℝ)^(-(h*n)))) :
    min (q-1) h ≤ sigma ν q := by
  by_contra! hbad
  obtain ⟨hσ,hh⟩ := lt_min_iff.mp hbad
  let d := (h-sigma ν q)/2
  let ω := d / (q*L)
  have hd : 0 < d := half_pos (sub_pos.mpr hh)
  have hL' : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hqL := mul_pos (zero_lt_one.trans hq) hL'
  have hω : 0 < ω := div_pos hd hqL
  have he : q * L * ω = d := mul_div_cancel₀ _ hqL.ne'
  obtain ⟨c,hc,N,hf⟩ := T.flattening_affine hq hσ hω
  let η := min (c*L) d
  have hη : 0 < η := lt_min (mul_pos hc hL') hd
  let α := η / (4*(1+L))
  have hden : (0:ℝ) < 4*(1+L) := by positivity
  have hα : 0 < α := div_pos hη hden
  have ha : α * (4*(1+L)) = η := div_mul_cancel₀ _ hden.ne'
  obtain ⟨M,hu⟩ := eventually_atTop.mp (T.eventual_upper hq hα)
  have hp := polynomial_loss p K hq (half_pos hη)
  obtain ⟨n,hn,hp',hg'⟩ := ((eventually_ge_atTop (max 1 (max M N))).and
    (hp.and hg)).exists
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hmn : n ≤ L*n := Nat.le_mul_of_pos_left n hL
  have hm0 : M ≤ n := by omega
  have hm1 : M ≤ L*n := by omega
  have hfact : FlatAt ν q ω ((p : ℝ)^(-(c*(L*n : ℕ)))) (L*n) := hf (L*n) (by omega)
  have h1 : η*n ≤ c*(L*n : ℕ) := by
    rw [Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le
  have h2 : η*n + q*ω*(L*n : ℕ) ≤ (h-sigma ν q)*n := by
    rw [Nat.cast_mul]
    have he' := congrArg (fun x : ℝ => x*n) he
    have hd' := mul_le_mul_of_nonneg_right (show η ≤ d from min_le_right _ _) hn'.le
    change q*L*ω*n = d*n at he'
    unfold d at he' hd'
    linarith only [he',hd']
  have hl := hg'.log_gain T hq hω hfact h1 h2
  have hu1 := hu n hm0
  have hu2 := hu (L*n) hm1
  have hlow := T.global hq (n+L*n)
  rw [Nat.cast_add] at hlow
  have hx : η*n*log p / 2 ≤ α*(n+(L*n : ℕ))*log p := by
    linarith only [hl,hu1,hu2,hlow,hp']
  rw [Nat.cast_mul] at hx
  have hy : α*(4*(1+L))*n*log p = η*n*log p := congrArg (fun z : ℝ => z*n*log p) ha
  linarith only [hx, hy, mul_pos (mul_pos hη hn') (log_prime_pos p)]

/-- If the original word power sum also bounds the observed power sum
from below, both exponential bounds agree. -/
theorem Tower.sigma_of_grouped (T : Tower ν q) (hq : 1 < q) (hL : 0 < L)
    (hg : ∀ᶠ n : ℕ in atTop,
      Grouped ν q n (L*n) (K*n+2) (2*(p : ℝ)^(-(h*n))))
    (hword : ∀ n : ℕ, (p : ℝ)^(-(h*n)) ≤ moment q (ν n)) :
    sigma ν q = min (q-1) h := by
  refine le_antisymm (le_min (T.sigma_le hq) ?_) (T.sigma_lower_of_grouped hq hL hg)
  apply csSup_le (Set.nonempty_Ici.image _)
  rintro _ ⟨n,hn,rfl⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (show 0 < n from hn)
  rw [rate, neg_le, le_div_iff₀ hn', logZ, le_div_iff₀ (log_prime_pos p)]
  have hp := prime_real_pos p
  have he := Real.log_le_log (rpow_pos_of_pos hp _) (hword n)
  rw [Real.log_rpow hp, ← neg_mul] at he
  exact he

/-- Passage from logarithmic rates to nth roots, for every tower. -/
theorem Tower.root_limit (T : Tower ν q) (hq : 1 < q) :
    Tendsto (fun n : ℕ => moment q (ν n) ^ (n : ℝ)⁻¹) atTop
      (𝓝 ((p : ℝ)^(-sigma ν q))) := by
  rw [Real.rpow_def_of_pos (prime_real_pos p)]
  apply (((T.convergence hq).neg.const_mul (log p)).rexp).congr'
  filter_upwards with n
  simp only [rate, neg_neg, logZ, Real.rpow_def_of_pos
    (moment_pos (T.law n) q)]
  rw [← mul_div_assoc, mul_div_cancel₀ _ (log_prime_pos p).ne', div_eq_mul_inv]

/-- The first root formula in (4) for a grouped family. -/
theorem Tower.grouped_root_limit (T : Tower ν q) (hq : 1 < q) (hL : 0 < L)
    {W : ℝ} (hW : 0 < W)
    (hg : ∀ᶠ n : ℕ in atTop, Grouped ν q n (L*n) (K*n+2) (2*W^n))
    (hword : ∀ n : ℕ, W^n ≤ moment q (ν n)) :
    Tendsto (fun n : ℕ => moment q (ν n) ^ (n : ℝ)⁻¹) atTop
      (𝓝 (max ((p : ℝ)^(1-q)) W)) := by
  let h := -(log W / log p)
  have hp := prime_real_pos p
  have he : (p : ℝ)^(-h) = W := by
    rw [Real.rpow_def_of_pos hp]
    unfold h
    rw [neg_neg, mul_div_cancel₀ _ (log_prime_pos p).ne', Real.exp_log hW]
  have he' (n : ℕ) : (p : ℝ)^(-(h*n)) = W^n := by
    rw [← neg_mul, Real.rpow_mul hp.le, Real.rpow_natCast, he]
  have hg' : ∀ᶠ n : ℕ in atTop,
      Grouped ν q n (L*n) (K*n+2) (2*(p : ℝ)^(-(h*n))) := by
    simpa only [he'] using hg
  have hs := T.sigma_of_grouped hq hL hg' (fun n => by rw [he']; exact hword n)
  have hm : (p : ℝ)^(-sigma ν q) = max ((p : ℝ)^(1-q)) W := by
    have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    rw [hs, ← he]
    rcases le_total (q-1) h with h1 | h1
    · rw [min_eq_left h1, neg_sub, max_eq_left
        (rpow_le_rpow_of_exponent_le hp' (by linarith only [h1] : -h ≤ 1-q))]
    · rw [min_eq_right h1, max_eq_right
        (rpow_le_rpow_of_exponent_le hp' (by linarith only [h1] : 1-q ≤ -h))]
  rw [← hm]
  exact T.root_limit hq

end Ternary.ModBlock
