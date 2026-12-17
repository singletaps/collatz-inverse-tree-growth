module

public import Ternary.LiveTree
public import Ternary.SchedulePeak

/-!
# Bounding both sides at a leaf

Freeze any single input from the opposite side of a nonempty leaf.
The entire side now lies in a single residue class of a scheduled code.
The time threshold is uniform in the leaf and the chosen opposite input.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Clock.Alphabet

open Words Shortcut Discount Finset Filter Real
open scoped Topology

variable {I : Type*} {r l s : ℕ} (A : Alphabet I l s)

private theorem margin (d b : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℕ,
      (((3 : ℝ)^(-((1-ε)*(d*r : ℕ))))^2 * (((3:ℝ)^d)^2)^r)^b ≤ 2^r := by
  let f := fun e : ℝ => (((3:ℝ)^(-((1-e)*(d:ℝ))))^2 * ((3:ℝ)^d)^2)^b
  have hc : Continuous f := by
    have hp : Continuous (fun e : ℝ => (3:ℝ)^(-((1-e)*(d:ℝ)))) :=
      (Real.continuous_const_rpow (by norm_num : (3:ℝ) ≠ 0)).comp
        (((continuous_const.sub continuous_id).mul continuous_const).neg)
    exact ((hp.pow 2).mul continuous_const).pow _
  have hf : f 0 < 2 := by
    unfold f
    rw [sub_zero,one_mul,rpow_neg (by norm_num : (0:ℝ) ≤ 3),rpow_natCast,inv_pow,
      inv_mul_cancel₀ (by positivity),one_pow]
    norm_num
  have he : ∀ᶠ e in 𝓝[>] (0:ℝ), f e < 2 :=
    (hc.continuousAt.eventually_lt continuousAt_const hf).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨ε,hε,hh⟩ := (hp.and he).exists
  refine ⟨ε,hε,?_⟩
  intro r
  have h0 : 0 ≤ f ε := by unfold f; positivity
  apply le_trans _ (pow_le_pow_left₀ h0 hh.le r)
  rw [Nat.cast_mul,← mul_assoc (1-ε), ← neg_mul, rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
  unfold f
  rw [← pow_mul,mul_comm r 2,pow_mul,← mul_pow,← pow_mul,← pow_mul,mul_comm r b,
    pow_mul _ b r]

private theorem cap_calculation (b r : ℕ) {L N M x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hM : 0 < M) (hN : 0 ≤ N)
    (h₁ : x ≤ L*N) (h₂ : y ≤ L*N)
    (h : (L^2 * (M^2)^r)^b ≤ 2^r) :
    (x*y)^b ≤ 2^r * (N*N)^b / ((M^2)^r)^b := by
  have hxy := mul_le_mul h₁ h₂ hy (hx.trans h₁)
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hx hy) hxy b) (by positivity))
  rw [← mul_pow,show L*N*(L*N)*(M^2)^r = (L^2*(M^2)^r)*(N*N) by ring,mul_pow]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem residue_of_extended {t : ℕ} {x y : Fin r → I} {c : Fin r → Repair l}
    (h : extended t (A.build c x y)) :
    residue (width l * r) (A.build c x y) = (t : ZMod (3 ^ (width l * r))) := by
  rw [residue_iff]
  have he := (residue_iff ..).mp h.fits
  rwa [A.build_length] at he

/-- The terminal cap needed for the power estimate. It holds simultaneously
for all roots, all rectangles, all correction counts and all schedules. -/
theorem leaf_cap [Fintype I] (hN : 3^width l < Fintype.card I) (b : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ t k P Q, A.leaf (r := r) t k P Q →
      area P Q^b ≤ 2^r * area (univ : Finset (Fin r → I)) (univ : Finset (Fin r → I))^b /
        (((Fintype.card (Digit l) : ℝ)^2)^r)^b := by
  obtain ⟨ε,hε,hmargin⟩ := margin (width l) b
  have hH : 0 < base s + extra l := by unfold base; omega
  let C := fun f => (A.side f).scheduled (width_pos l)
  filter_upwards [(C true).count_bound (width_pos l) hH hN hε,
    (C false).count_bound (width_pos l) hH hN hε] with r hrow hcol
  intro t k P Q h
  obtain ⟨c,_,hc⟩ := h
  have hcard : (Fintype.card (Digit l) : ℝ) = (3:ℝ)^width l := by
    rw [ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
  rw [hcard]
  simp only [area,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  let L : ℝ := (3:ℝ)^(-((1-ε)*(width l*r : ℕ)))
  let N : ℝ := (Fintype.card I : ℝ)^r
  have hL : 0 < L := by unfold L; positivity
  have hn : 0 ≤ N := by unfold N; positivity
  rcases P.eq_empty_or_nonempty with hP | ⟨x,hx⟩
  · subst P
    by_cases hb : b = 0
    · simp [hb,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)]
    · simp only [card_empty,Nat.cast_zero,zero_mul,zero_pow hb]; positivity
  rcases Q.eq_empty_or_nonempty with hQ | ⟨y,hy⟩
  · subst Q
    by_cases hb : b = 0
    · simp [hb,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)]
    · simp only [card_empty,Nat.cast_zero,mul_zero,zero_pow hb]; positivity
  refine cap_calculation b r (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
    hn ?_ ?_ (hmargin r)
  · apply le_trans _ (hrow (fun i => (c i,y i)) (t : ZMod (3^(width l*r))))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,A.residue_of_extended (hc z hz y hy)⟩
  · apply le_trans _ (hcol (fun i => (c i,x i)) (t : ZMod (3^(width l*r))))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,A.residue_of_extended (hc x hx z hz)⟩

end Ternary.Clock.Alphabet
