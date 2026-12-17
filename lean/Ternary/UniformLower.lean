module

public import Ternary.BlockCount

/-!
# The uniform lower exponent for pruned Collatz inverse trees

The binomial alphabet is constructed explicitly by the Pascal recursion.
All deterministic, combinatorial and analytic parameters are discharged.
The order of quantifiers includes targets that vary with the horizon.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Clock

open Words Shortcut Finset Filter

private def raiseFirst : List ℕ → List ℕ
  | [] => []
  | a :: w => (a+1) :: w

private theorem raise_inj : Function.Injective raiseFirst := by
  intro u v h
  cases u <;> cases v <;> simp_all [raiseFirst]

/-- Supply as many distinct positive compositions as the binomial formula requires. -/
theorem positive_words (n k : ℕ) :
    ∃ F : Finset (List ℕ), F.card = Nat.choose n k ∧
      ∀ w ∈ F, Valid w ∧ w.length = k+1 ∧ w.sum = n+1 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact ⟨{[1]},by simp,by simp [Valid]⟩
    | succ k => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    cases k with
    | zero => exact ⟨{[n+2]},by simp,by simp [Valid]⟩
    | succ k =>
      obtain ⟨F,hF,hf⟩ := ih k
      obtain ⟨G,hG,hg⟩ := ih (k+1)
      have hd : Disjoint (F.image (List.cons 1)) (G.image raiseFirst) := by
        apply disjoint_left.mpr
        intro w hw hw'
        obtain ⟨x,_,rfl⟩ := mem_image.mp hw
        obtain ⟨y,hy,he⟩ := mem_image.mp hw'
        have hv := (hg y hy).1
        cases y with
        | nil => simp [raiseFirst] at he
        | cons a y =>
          have h := (valid_cons.mp hv).1
          have he' := (List.cons.inj he).1
          omega
      refine ⟨F.image (List.cons 1) ∪ G.image raiseFirst,?_,?_⟩
      · rw [card_union_of_disjoint hd,card_image_of_injective _ raise_inj,
          card_image_of_injective _ (show Function.Injective (List.cons (α := ℕ) 1) from
            fun _ _ h => (List.cons.inj h).2),hF,hG,Nat.choose_succ_succ]
      · intro w hw
        rcases mem_union.mp hw with hw | hw
        · obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
          obtain ⟨hv,hl,hs⟩ := hf x hx
          rw [valid_cons,List.length_cons,List.sum_cons]
          exact ⟨⟨by decide,hv⟩,by omega,by omega⟩
        · obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
          obtain ⟨hv,hl,hs⟩ := hg y hy
          cases y with
          | nil => simp at hl
          | cons a w =>
            rw [List.length_cons] at hl
            rw [List.sum_cons] at hs
            simp only [raiseFirst,valid_cons,List.length_cons,List.sum_cons]
            exact ⟨⟨by omega,(valid_cons.mp hv).2⟩,by omega,by omega⟩

theorem block_bound (a : ℕ) (ha : 0 < a) (hN : 3^(a+a+2) < Nat.choose (4*a-1) (a-1)) :
    ∀ᶠ r : ℕ in atTop, ∀ t : ℕ, ¬3 ∣ t →
      (Nat.choose (4*a-1) (a-1) : ℝ)^(2*r) ≤
        2 * (4 * (3 : ℝ)^(a+a+2))^r *
          ((pruned ((4*(a+a+2)+1)*r+1) t).card : ℝ) := by
  obtain ⟨F,hF,hf⟩ := positive_words (4*a-1) (a-1)
  have h₁ : a-1+1 = a := by omega
  have h₂ : 4*a-1+1 = 4*a := by omega
  rw [h₁,h₂] at hf
  let A : Alphabet F a (4*a) :=
    { word := fun w => w.val
      valid := fun w => (hf _ w.property).1
      length := fun w => (hf _ w.property).2.1
      total := fun w => (hf _ w.property).2.2
      inj := Subtype.val_injective }
  have hc : Fintype.card F = Nat.choose (4*a-1) (a-1) := by rw [Fintype.card_coe,hF]
  have hB : base (4*a) = 4*(a+a+2) := by unfold base; omega
  have h := A.count_units (by rw [hc]; exact hN)
  rw [hc,hB] at h
  exact h

end Ternary.Clock

namespace Ternary.Shortcut

open Filter

/-- Every positive real rate strictly below 4/3 holds eventually at once
for all natural targets prime to three. Only unit sources are counted. -/
theorem uniform_pruned_lower :
    ∀ b : ℝ, 0 < b → b < 4/3 →
      ∀ᶠ k : ℕ in atTop, ∀ t : ℕ, ¬3 ∣ t → b^k ≤ ((pruned k t).card : ℝ) :=
  uniform_lower_of_blocks Clock.block_bound

end Ternary.Shortcut
