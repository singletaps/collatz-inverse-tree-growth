module

public import Ternary.Flattening

/-!
# Uniform convolution bound for a family varying with the schedule

The log form of (7) of `Clock.tex`. Use a predicate to specify which laws
occur at each depth. It may even be empty away from aligned depths.
Only upper bounds on moments are needed. These are the hypothesis on the
whole law and the conditional window hypothesis (6).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.ModBlock

open Real

variable {p : ℕ} [Fact p.Prime] {q σ ω : ℝ}

/-- The conclusion is uniform over all allowed laws, digit windows,
noise distributions and affine changes of the first variable. -/
theorem envelope_affine (A : ∀ m : ℕ, (ZMod (p^m) → ℝ) → Prop)
    (hq : 1 < q) (hσ : σ < q-1) (hω : 0 < ω)
    (whole : ∀ β : ℝ, β < σ → ∃ N : ℕ, ∀ m ≥ N, ∀ a, A m a →
      log (moment q a) ≤ -β * m * log p)
    (windows : ∀ β : ℝ, β < σ → ∃ D : ℕ, 0 < D ∧ ∀ m ≥ D, ∀ a, A m a →
      Regular a D q β) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ m ≥ N, ∀ a b : ZMod (p^m) → ℝ,
      A m a → Law a → Law b → (∀ y, b y ≤ (p : ℝ) ^ (-(ω*m))) →
      ∀ (u : (ZMod (p^m))ˣ) (v : ZMod (p^m)),
      log (moment q (convolve (fun x => a (u.val*x+v)) b)) ≤ -(σ+c) * m * log p := by
  let d := (q-1-σ)/2
  let δ := ω/2
  let β := σ - ω*d/4
  let τ := σ + ω*d/8
  have hd : 0 < d := half_pos (sub_pos.mpr hσ)
  have hδ : 0 < δ := half_pos hω
  have hβ : β < σ := sub_lt_self _ (by linarith only [mul_pos hω hd])
  have hg : β+d < q-1 := by unfold d; linarith only [hβ,hσ]
  have hj : τ < β + (ω-δ)*d := by
    unfold β δ τ
    linarith only [mul_pos hω hd]
  obtain ⟨D,hD,hreg⟩ := windows β hβ
  obtain ⟨_,C⟩ := exists_control (p := p) hD hq hδ hd hg
  obtain ⟨c,hc,N,hgain⟩ := C.uniform hj
  obtain ⟨n,hn⟩ := whole (σ-c/2) (sub_lt_self _ (half_pos hc))
  have h8 : 0 < ω*d/8 := by positivity
  refine ⟨min (ω*d/8) (c/2), lt_min h8 (half_pos hc), max D (max N n), ?_⟩
  intro m hm a b hA ha hb hcap u v
  rw [affine_moment]
  let B := b ∘ (Units.mulLeft u).symm
  have hB : Law B := ⟨fun _ => hb.nonneg _,(Equiv.sum_comp _ b).trans hb.total⟩
  have hp := log_prime_pos p
  have he (x y : ℝ) (h : x ≤ y) : -y * m * log p ≤ -x * m * log p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg h)
      (Nat.cast_nonneg _)) hp.le
  have hz := moment_pos ha q
  have hw := moment_pos (ha.convolve hB) q
  obtain ⟨hmD,hm'⟩ := max_le_iff.mp hm
  obtain ⟨hmN,hmn⟩ := max_le_iff.mp hm'
  rcases le_total (log (moment q a)) (-τ*m*log p) with h | h
  · have hmon := gibbs_nonneg ha hB hq
    rw [Real.log_div hz.ne' hw.ne'] at hmon
    exact ((sub_nonneg.mp hmon).trans h).trans
      (he _ τ (add_le_add_right (min_le_left _ _) σ))
  · have h1 := hgain m hmN a B ha hB (hreg m hmD a hA) h (fun _ => hcap _)
    have h2 := Real.log_le_log hw h1
    have hp' := prime_real_pos p
    rw [Real.log_mul (rpow_pos_of_pos hp' _).ne' hz.ne', Real.log_rpow hp'] at h2
    apply le_trans _ (he _ (σ+c/2) (add_le_add_right (min_le_right _ _) σ))
    linarith only [h2,hn m hmn a hA]

end Ternary.ModBlock
