module

public import Ternary.ScheduleSplit

/-!
# A simultaneous improvement at all separating cuts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.ModBlock.ScheduledCode

open Finset Real Filter
open scoped Topology

variable {I : Type*} [Fintype I] {S : ℕ → Type*} {p d H n m : ℕ} [Fact p.Prime]
    (C : ScheduledCode I S p d H)

variable {q β γ σ c δ ω : ℝ}

private theorem log_add_bound {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : log a ≤ x) (h2 : log b ≤ x) : log (a+b) ≤ log 2 + x := by
  have h : a+b ≤ 2 * exp x := by
    linarith only [(Real.log_le_iff_le_exp ha).mp h1, (Real.log_le_iff_le_exp hb).mp h2]
  have g := Real.log_le_log (add_pos ha hb) h
  rwa [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (exp_pos x).ne', log_exp] at g

variable {C} {s : S (n+m)} (R : C.Cut s)

theorem Cut.log_bound (hN : p^d < Fintype.card I) (hq : 1 < q) (hm : m = H*n)
    (h1 : 2*δ ≤ c*H) (h2 : δ + (δ+q*ω)*H ≤ q-1-σ)
    (hpref : log (moment q (C.dist n R.first)) ≤ -(σ-δ)*(d*n : ℕ)*log p)
    (hsuff : log (moment q (C.dist m R.last)) ≤ -(σ-δ)*(d*m : ℕ)*log p)
    (hf : ∀ b : ZMod (p^(d*m)) → ℝ, Law b →
      (∀ t, b t ≤ (p : ℝ)^(-(ω*(d*m : ℕ)))) →
      log (moment q (convolve R.B b)) ≤ -(σ+c)*(d*m : ℕ)*log p) :
    log (moment q (C.dist (n+m) s)) ≤ log 2 +
      (-σ*(d*(n+m) : ℕ) - δ*(d*n : ℕ))*log p := by
  let A := exp (-(σ+c)*(d*m : ℕ)*log p)
  have ha : 0 < A := exp_pos _
  have hB : Law R.B :=
    ⟨fun _ => (C.law hN m R.last).nonneg _,
      (Equiv.sum_comp (Units.mulLeft R.unit) _).trans (C.law hN m R.last).total⟩
  have h := R.moment_estimate (ω := ω) hN hq hm ha.le
    (fun b hb hc => (Real.log_le_iff_le_exp (moment_pos (hB.convolve hb) q)).mp (hf b hb hc))
  have hp := prime_real_pos p
  have hd' : 0 ≤ (d*n : ℕ) * log (p : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (log_prime_pos p).le
  have hem : ((d*m : ℕ) : ℝ) = H * ((d*n : ℕ) : ℝ) := by
    rw [hm]
    push_cast
    ring
  have he : ((d*(n+m) : ℕ) : ℝ) = ((d*n : ℕ) : ℝ) + ((d*m : ℕ) : ℝ) := by
    rw [Nat.mul_add, Nat.cast_add]
  have hpr := moment_pos (C.law hN _ R.first) q
  have hsu := moment_pos (C.law hN _ R.last) q
  apply (Real.log_le_log (moment_pos (C.law hN _ s) q) h).trans
  refine log_add_bound (mul_pos ha hpr)
    (mul_pos (mul_pos hsu (rpow_pos_of_pos hp _)) (rpow_pos_of_pos hp _)) ?_ ?_
  · rw [Real.log_mul ha.ne' hpr.ne', he]
    unfold A
    rw [log_exp, hem]
    linarith only [hpref, mul_le_mul_of_nonneg_right h1 hd']
  · rw [Real.log_mul (mul_pos hsu (rpow_pos_of_pos hp _)).ne' (rpow_pos_of_pos hp _).ne',
        Real.log_mul hsu.ne' (rpow_pos_of_pos hp _).ne', Real.log_rpow hp, Real.log_rpow hp,
        he, hem]
    rw [hem] at hsuff
    linarith only [hsuff, mul_le_mul_of_nonneg_right h2 hd']

variable (C)

/-- The worst eventual exponent cannot be below q-1. Under that assumption
one fixed gain δ works at all sufficiently long (H+1)*n schedules. -/
theorem improving_cuts (hd : 0 < d) (hH : 0 < H)
    (hN : p^d < Fintype.card I) (hq : 1 < q)
    (hgap : C.exponent q < q-1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ s : S (n+H*n),
      log (moment q (C.dist (n+H*n) s)) ≤ log 2 +
        (-C.exponent q*(d*(n+H*n) : ℕ) - δ*(d*n : ℕ))*log p := by
  let g := q-1-C.exponent q
  have hg : 0 < g := sub_pos.mpr hgap
  have hH' : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hH1 : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  let ω := g / (4*q*H)
  have hden : 0 < 4*q*H := by positivity
  have hω : 0 < ω := div_pos hg hden
  have he : 4*q*H*ω = g := mul_div_cancel₀ _ hden.ne'
  obtain ⟨c,hc,M,hf⟩ := C.fresh_gain hd hN hq hgap hω
  let δ := min (c/2) (g/(4*H))
  have hden' : 0 < 4*(H : ℝ) := by positivity
  have hδ : 0 < δ := lt_min (half_pos hc) (div_pos hg hden')
  have hl : δ ≤ c/2 := min_le_left _ _
  have hu : δ*(4*H) ≤ g := (le_div_iff₀ hden').mp (min_le_right _ _)
  have hδ' : δ ≤ δ*H := le_mul_of_one_le_right hδ.le hH1
  have h1 : 2*δ ≤ c*H := by
    linarith only [hl,le_mul_of_one_le_right hc.le hH1]
  have h2 : δ + (δ+q*ω)*H ≤ g := by linarith only [hu, he, hδ', hg]
  obtain ⟨N,hgood⟩ := C.good_of_lt hN hq (sub_lt_self _ hδ)
  refine ⟨δ,hδ,max M N,?_⟩
  intro n hn s
  have hmn : n ≤ H*n := Nat.le_mul_of_pos_left n hH
  let R := C.cut n (H*n) s
  exact R.log_bound hN hq rfl h1 h2 (hgood n (by omega) _) (hgood _ (by omega) _)
    (fun b hb hcap => hf _ (by omega) R.last b hb hcap R.unit)

/-- Prefix projection cannot decrease the power sum. -/
theorem shorten (hN : p^d < Fintype.card I) (hq : 1 < q)
    {r k : ℕ} (h : k ≤ r) (s : S r) :
    ∃ v : S k, log (moment q (C.dist r s)) ≤ log (moment q (C.dist k v)) := by
  obtain ⟨v,hv⟩ := C.project hN h s
  refine ⟨v,?_⟩
  rw [← hv]
  exact Real.log_le_log (moment_pos (C.law hN _ _) q)
    (moment_push_ge (C.law hN _ _) hq _)

/-- Extend the improvement from the arithmetic progression of cuts to
all sufficiently large lengths by discarding a bounded final segment. -/
theorem improve (hd : 0 < d) (hN : p^d < Fintype.card I) (hq : 1 < q)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) {N : ℕ}
    (hcut : ∀ n ≥ N, ∀ s : S (n+H*n),
      log (moment q (C.dist (n+H*n) s)) ≤ log 2 +
        (-σ*(d*(n+H*n) : ℕ) - δ*(d*n : ℕ))*log p) :
    ∃ β : ℝ, σ < β ∧ C.Good q β := by
  let b := (1+H : ℕ)
  have hb : 0 < b := by unfold b; omega
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  let β := σ + δ / (2*b)
  have hden : 0 < 2*(b : ℝ) := by positivity
  have hβ : σ < β := lt_add_of_pos_right _ (div_pos hδ hden)
  have hβ0 := hσ.trans hβ.le
  have he : (β-σ)*(2*b) = δ := by
    unfold β
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hden.ne']
  let A := log 2 + β * d * b * log p
  let D := δ * d * log p / 2
  have hp := log_prime_pos p
  have hD : 0 < D := half_pos (mul_pos (mul_pos hδ (Nat.cast_pos.mpr hd)) hp)
  obtain ⟨M,hM⟩ := exists_nat_gt (A / D)
  refine ⟨β,hβ,b * max N M,?_⟩
  intro r hr s
  let n := r / b
  have hn : max N M ≤ n := (Nat.le_div_iff_mul_le hb).mpr
    (by rw [Nat.mul_comm]; exact hr)
  have hlarge : A ≤ n*D := (div_le_iff₀ hD).mp
    (hM.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  have he' : n+H*n = b*n := by unfold b; rw [Nat.add_mul, Nat.one_mul]
  have hk : n+H*n ≤ r := by rw [he']; exact Nat.mul_div_le _ _
  have hmul := Nat.lt_mul_div_succ r hb
  have hupper : (r : ℝ) ≤ (b : ℝ)*(n+1) := by
    exact_mod_cast hmul.le
  obtain ⟨v,hv⟩ := C.shorten hN hq hk s
  have hx := (hv.trans (hcut n ((le_max_left _ _).trans hn) v))
  rw [he'] at hx
  push_cast at hx ⊢
  have hh : (β-σ)*(2*b)*d*n*log p = δ*d*n*log p :=
    congrArg (fun x : ℝ => x*d*n*log p) he
  have hu := mul_le_mul_of_nonneg_left hupper
    (mul_nonneg (mul_nonneg hβ0 (Nat.cast_nonneg d)) hp.le)
  unfold A D at hlarge
  linarith only [hx,hu,hh,hlarge]

theorem good_mono (h : C.Good q β) (hγ : γ ≤ β) : C.Good q γ := by
  obtain ⟨N,hh⟩ := h
  refine ⟨N,?_⟩
  intro n hn s
  exact (hh n hn s).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg hγ) (Nat.cast_nonneg _)) (log_prime_pos p).le)

/-- The uniform moment exponent for arbitrary deterministic schedules. -/
theorem exponent_eq (hd : 0 < d) (hH : 0 < H) (hN : p^d < Fintype.card I)
    (hq : 1 < q) : C.exponent q = q-1 := by
  apply le_antisymm (C.exponent_le hN hq)
  by_contra! hgap
  obtain ⟨δ,hδ,N,hcut⟩ := C.improving_cuts hd hH hN hq hgap
  have hσ : 0 ≤ C.exponent q := C.rate_le
    ⟨sub_nonneg.mpr hq.le, C.good_zero hN hq⟩
  obtain ⟨β,hβ,hg⟩ := C.improve hd hN hq hδ hσ hcut
  exact (not_le_of_gt (lt_min hgap hβ))
    (C.rate_le ⟨min_le_left _ _, C.good_mono hg (min_le_right _ _)⟩)

end Ternary.ModBlock.ScheduledCode
