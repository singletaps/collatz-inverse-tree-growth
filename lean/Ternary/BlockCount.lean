module

public import Ternary.LeafCap
public import Ternary.Growth

/-!
# From whole rectangles to actual shortcut preimages

Every affordable input pair supplies a single word. The two coordinates
are recoverable even across different correction schedules. The first
trit is handled by at most one extra inverse doubling.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Clock.Alphabet

open Words Shortcut Discount Finset Filter

variable {I : Type*} [Fintype I] {r l s : ℕ} (A : Alphabet I l s)

/-- The input pairs for which at least one affordable schedule succeeds. -/
def winners (r k t : ℕ) : Finset ((Fin r → I) × (Fin r → I)) := by
  classical
  exact univ.filter fun p => ∃ c : Fin r → Repair l, A.joint.time c ≤ k ∧
    extended t (A.build c p.1 p.2)

theorem winners_iff {k t : ℕ} {p : (Fin r → I) × (Fin r → I)} :
    p ∈ A.winners r k t ↔ ∃ c : Fin r → Repair l, A.joint.time c ≤ k ∧
      extended t (A.build c p.1 p.2) := by
  classical
  simp only [winners,mem_filter,mem_univ,true_and]

theorem inject_winners (r k t : ℕ) : (A.winners r k t).card ≤ (pruned k t).card := by
  classical
  have h (p : (Fin r → I) × (Fin r → I)) :
      ∃ x, p ∈ A.winners r k t → x ∈ pruned k t ∧
        ∃ c, Shortcut.word k x = A.build c p.1 p.2 := by
    by_cases hp : p ∈ A.winners r k t
    · obtain ⟨c,hc,he⟩ := A.winners_iff.mp hp
      have hw := mem_codes.mpr ⟨A.build_valid c p.1 p.2,(A.build_sum c p.1 p.2).trans_le hc⟩
      obtain ⟨x,hx,hword⟩ := realize_pruned hw he
      exact ⟨x,fun _ => ⟨hx,c,hword⟩⟩
    · exact ⟨0,fun h => False.elim (hp h)⟩
  let f p := Classical.choose (h p)
  apply card_le_card_of_injOn f (fun p hp => ((h p).choose_spec hp).1)
  intro p hp q hq he
  obtain ⟨c,hp'⟩ := ((h p).choose_spec hp).2
  obtain ⟨c',hq'⟩ := ((h q).choose_spec hq).2
  have hw := hp'.symm.trans ((congrArg (Shortcut.word k) he).trans hq')
  obtain ⟨hx,hy⟩ := A.recover_inputs hw
  exact Prod.ext hx hy

private theorem power_choice (l : ℕ) :
    ∃ b : ℕ, ((b+1:ℕ) : ℝ) = 2 * (((8 * Fintype.card (Digit l) : ℕ) : ℝ)^extra l)^2 := by
  let n := 2 * ((8 * Fintype.card (Digit l))^extra l)^2
  have hn : 0 < n := by unfold n; positivity
  refine ⟨n-1,?_⟩
  rw [Nat.sub_add_cancel hn]
  unfold n
  push_cast
  rfl

include A in
/-- Uniform lower bound for roots congruent to one modulo three. -/
theorem count_one (hN : 3^width l < Fintype.card I) :
    ∀ᶠ r : ℕ in atTop, ∀ t : ℕ, t % 3 = 1 →
      (Fintype.card I : ℝ)^(2*r) ≤ 2 * (4 * (3:ℝ)^width l)^r *
        ((pruned ((base s+1)*r) t).card : ℝ) := by
  classical
  obtain ⟨b,hb⟩ := power_choice l
  filter_upwards [A.leaf_cap hN b,eventually_gt_atTop 0] with r hcap hr
  intro t ht
  let Z := (univ : Finset (Fin r → I))
  have hs : 0 < area Z Z := by
    have hi : 0 < Fintype.card I := lt_trans (by positivity) hN
    simp only [area,Z,card_univ,Fintype.card_fun,Fintype.card_fin]
    positivity
  have h := affordable hr hs (A.unit_tree ht r) (A.winners r ((base s+1)*r) t) hb (hcap t)
    (by
      intro k P Q h hk x hx y hy
      obtain ⟨c,hc,he⟩ := h
      rw [winners_iff]
      refine ⟨c,?_,he _ hx _ hy⟩
      rw [add_mul,one_mul]
      exact hc.trans (Nat.add_le_add_left hk _))
  simp only [area,Z,card_univ,Fintype.card_fun,Fintype.card_fin,Digit,
    ZMod.card,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [mul_comm 2 r,pow_mul,pow_two]
  exact h.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (A.inject_winners ..)) (by positivity))

private theorem double_root (k t : ℕ) :
    (pruned k (2*t)).card ≤ (pruned (k+1) t).card := by
  apply card_le_card
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_pre.mpr ?_,h₂⟩
  rw [Function.iterate_succ_apply',mem_pre.mp h₁]
  simp [T]

include A in
/-- The same threshold and the same coefficient work for every unit target. -/
theorem count_units (hN : 3^width l < Fintype.card I) :
    ∀ᶠ r : ℕ in atTop, ∀ t : ℕ, ¬3 ∣ t →
      (Fintype.card I : ℝ)^(2*r) ≤ 2 * (4*(3:ℝ)^width l)^r *
        ((pruned ((base s+1)*r+1) t).card : ℝ) := by
  filter_upwards [A.count_one hN] with r h
  intro t ht
  rcases show t % 3 = 1 ∨ (2*t)%3 = 1 by omega with hu | hu
  · exact (h _ hu).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (pruned_card_mono t (Nat.le_succ _))) (by positivity))
  · exact (h _ hu).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (double_root _ _)) (by positivity))

end Ternary.Clock.Alphabet
