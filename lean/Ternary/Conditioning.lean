module

public import Ternary.Estimates

/-!
# Conditioning and entropy chain rules on finite sample spaces

A null conditioning stratum is assigned the zero function. The conditional
law and support lemmas explicitly restrict to positive strata.
-/

@[expose] public section

noncomputable section

namespace Ternary

open Finset Real

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] {Q : Ω → ℝ}

/-- Two statistics recorded jointly. -/
def pair (X : Ω → α) (Y : Ω → β) (v : Ω) : α × β := (X v, Y v)

/-- The two statistics determine each other, regardless of their codomains. -/
def SameInfo (A : Ω → α) (B : Ω → β) : Prop := ∀ u v, A u = A v ↔ B u = B v

/-- Entropy of a statistic. -/
def H (Q : Ω → ℝ) (X : Ω → α) : ℝ := ent (push X Q)

/-- Conditional distribution of X given P = p. -/
def cond (Q : Ω → ℝ) (P : Ω → α) (X : Ω → β) (p : α) (x : β) : ℝ :=
  push (pair P X) Q (p,x) / push P Q p

/-- Entropy of X given P. -/
def condH (Q : Ω → ℝ) (P : Ω → α) (X : Ω → β) : ℝ :=
  ∑ p, push P Q p * ent (cond Q P X p)

theorem push_sum (X : Ω → α) (Q : Ω → ℝ) (g : α → ℝ) :
    ∑ x, push X Q x * g x = ∑ v, Q v * g (X v) := by
  simp only [push, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

omit [Fintype α] in
theorem push_pos (hQ : Law Q) (X : Ω → α) {v : Ω} (hv : 0 < Q v) :
    0 < push X Q (X v) := by
  apply sum_pos'
  · intro i _
    split
    · exact hQ.nonneg _
    · exact le_rfl
  · exact ⟨v, mem_univ _, by simp [hv]⟩

theorem H_eq (X : Ω → α) (Q : Ω → ℝ) :
    H Q X = -(∑ v, Q v * log (push X Q (X v))) := by
  rw [H, ent, push_sum X Q (fun x => log (push X Q x))]

omit [Fintype α] [Fintype β] in
theorem SameInfo.mass {X : Ω → α} {Y : Ω → β} (h : SameInfo X Y) (Q : Ω → ℝ) (v : Ω) :
    push X Q (X v) = push Y Q (Y v) := by
  apply sum_congr rfl
  intro w _
  simp only [h w v]

theorem SameInfo.H_eq {X : Ω → α} {Y : Ω → β} (h : SameInfo X Y) (Q : Ω → ℝ) :
    H Q X = H Q Y := by
  rw [Ternary.H_eq, Ternary.H_eq]
  simp only [h.mass Q]

omit [Fintype α] in
theorem left_push (X : Ω → α) (Y : Ω → β) (Q : Ω → ℝ) :
    left (push (pair X Y) Q) = push X Q := by
  funext x
  unfold left push
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases h : X v = x <;> simp [pair, h]

omit [Fintype β] in
theorem right_push (X : Ω → α) (Y : Ω → β) (Q : Ω → ℝ) :
    right (push (pair X Y) Q) = push Y Q := by
  funext y
  unfold right push
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases h : Y v = y <;> simp [pair, h]

theorem mi_push (hQ : Law Q) (X : Ω → α) (Y : Ω → β) :
    mi (push (pair X Y) Q) = H Q X + H Q Y - H Q (pair X Y) := by
  rw [mi_ent (hQ.push _), left_push, right_push]
  rfl

theorem Law.cond (hQ : Law Q) (P : Ω → α) (X : Ω → β) {p : α}
    (hp : 0 < Ternary.push P Q p) : Law (Ternary.cond Q P X p) where
  nonneg x := div_nonneg ((hQ.push _).nonneg _) hp.le
  total := by
    simp only [Ternary.cond, div_eq_mul_inv, ← sum_mul]
    change Ternary.left (Ternary.push (pair P X) Q) p * _ = _
    rw [left_push, mul_inv_cancel₀ hp.ne']

omit [Fintype α] [Fintype β] in
theorem cond_pos (hQ : Law Q) (P : Ω → α) (X : Ω → β) {v : Ω} (hv : 0 < Q v) :
    0 < cond Q P X (P v) (X v) :=
  div_pos (push_pos hQ (pair P X) hv) (push_pos hQ P hv)

theorem cond_mul (hQ : Law Q) (P : Ω → α) (X : Ω → β) (p : α) (x : β) :
    push P Q p * cond Q P X p x = push (pair P X) Q (p,x) := by
  rcases ((hQ.push P).nonneg p).eq_or_lt with h | h
  · have hz : push (pair P X) Q (p,x) = 0 := by
      apply le_antisymm _ ((hQ.push _).nonneg _)
      by_contra! ht
      have hl := left_pos (hQ.push (pair P X)) ht
      rw [left_push] at hl
      exact hl.ne h
    rw [← h, zero_mul, hz]
  · exact mul_div_cancel₀ _ h.ne'

theorem cond_sum (hQ : Law Q) (P : Ω → α) (X : Ω → β) (g : α → β → ℝ) :
    (∑ p, push P Q p * ∑ x, cond Q P X p x * g p x) =
    ∑ v, Q v * g (P v) (X v) := by
  have he := push_sum (pair P X) Q (fun z => g z.1 z.2)
  rw [Fintype.sum_prod_type] at he
  simp only [mul_sum, ← mul_assoc, cond_mul hQ]
  exact he

/-- Entropy chain rule, including zero-probability strata. -/
theorem condH_eq (hQ : Law Q) (P : Ω → α) (X : Ω → β) :
    condH Q P X = H Q (pair P X) - H Q P := by
  have he : condH Q P X = -(∑ v, Q v * log (cond Q P X (P v) (X v))) := by
    simp only [condH, ent, mul_neg, sum_neg_distrib,
      cond_sum hQ P X (fun p x => log (cond Q P X p x))]
  rw [he, H_eq, H_eq, neg_sub_neg, ← neg_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro v _
  rcases (hQ.nonneg v).eq_or_lt with hv | hv
  · simp [← hv]
  change Q v * log (push (pair P X) Q (pair P X v) / push P Q (P v)) = _
  rw [Real.log_div (push_pos hQ (pair P X) hv).ne' (push_pos hQ P hv).ne', mul_sub]

omit [Fintype α] [Fintype β] in
theorem left_cond (Q : Ω → ℝ) (P : Ω → α) (X : Ω → β) (Y : Ω → γ) (p : α) :
    left (cond Q P (pair X Y) p) = cond Q P X p := by
  funext x
  simp only [left, cond, div_eq_mul_inv, ← sum_mul]
  congr 1
  unfold push
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases hp : P v = p <;> by_cases hx : X v = x <;> simp [pair, hp, hx]

omit [Fintype α] [Fintype γ] in
theorem right_cond (Q : Ω → ℝ) (P : Ω → α) (X : Ω → β) (Y : Ω → γ) (p : α) :
    right (cond Q P (pair X Y) p) = cond Q P Y p := by
  funext y
  simp only [right, cond, div_eq_mul_inv, ← sum_mul]
  congr 1
  unfold push
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases hp : P v = p <;> by_cases hy : Y v = y <;> simp [pair, hp, hy]

/-- Averaging the mutual information of conditional laws. -/
theorem cond_mi_eq (hQ : Law Q) (P : Ω → α) (X : Ω → β) (Y : Ω → γ) :
    ∑ p, push P Q p * mi (cond Q P (pair X Y) p) =
    condH Q P X + condH Q P Y - condH Q P (pair X Y) := by
  simp only [condH, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rcases ((hQ.push P).nonneg p).eq_or_lt with hp | hp
  · simp [← hp]
  rw [mi_ent (hQ.cond P _ hp), left_cond, right_cond, mul_sub, mul_add]

theorem cond_subadditive (hQ : Law Q) (P : Ω → α) (X : Ω → β) (Y : Ω → γ) :
    condH Q P (pair X Y) ≤ condH Q P X + condH Q P Y := by
  rw [← sub_nonneg, ← cond_mi_eq hQ]
  apply sum_nonneg
  intro p _
  rcases ((hQ.push P).nonneg p).eq_or_lt with hp | hp
  · simp [← hp]
  exact mul_nonneg hp.le (mi_nonneg (hQ.cond P _ hp))

/-- Revealing more of the past can only reduce conditional entropy. -/
theorem cond_mono (hQ : Law Q) {P : Ω → α} {A : Ω → β} (X : Ω → γ)
    (h : ∀ u v, P u = P v → A u = A v) : condH Q P X ≤ condH Q A X := by
  have h1 : SameInfo (pair A P) P := by
    intro u v
    simp only [pair, Prod.mk.injEq]
    exact ⟨fun hs => hs.2, fun hp => ⟨h u v hp, hp⟩⟩
  have h2 : SameInfo (pair A (pair P X)) (pair P X) := by
    intro u v
    simp only [pair, Prod.mk.injEq]
    exact ⟨fun hs => hs.2, fun hp => ⟨h u v hp.1, hp⟩⟩
  have he := cond_subadditive hQ A P X
  rw [condH_eq hQ A (pair P X), condH_eq hQ A P, h1.H_eq, h2.H_eq] at he
  rw [condH_eq hQ P X]
  linarith only [he]

end Ternary
