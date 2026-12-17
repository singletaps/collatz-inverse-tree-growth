module

public import Ternary.Assemble

/-!
# Row and column labels for the next ordinary trial

A four-point identity makes the ordinary deficit the difference of
two labels on the current rectangle of inputs. Thus the same correction
works throughout each child rectangle.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Clock.Alphabet

open Words Shortcut

variable {I : Type*} {n r l s : ℕ} (A : Alphabet I l s)

theorem local_add (x y X Y : I) :
    gap 1 (A.packet 0 x y) / 3 + gap 1 (A.packet 0 X Y) / 3 =
    gap 1 (A.packet 0 x Y) / 3 + gap 1 (A.packet 0 X y) / 3 := by
  apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
  rw [mul_add,mul_add,Int.mul_ediv_cancel' (A.packet_gap_dvd x y),
    Int.mul_ediv_cancel' (A.packet_gap_dvd X Y),Int.mul_ediv_cancel' (A.packet_gap_dvd x Y),
    Int.mul_ediv_cancel' (A.packet_gap_dvd X y)]
  simp only [gap,packet_total,packet_length]
  have hh := congrArg (Nat.cast : ℕ → ℤ) (A.packet_add 0 x y X Y)
  simp only [Nat.cast_add] at hh
  linarith only [hh]

def cut (h : n ≤ r) (x : Fin r → I) := fun i : Fin n => x (i.castLE h)

theorem cut_next (h : n < r) (x : Fin r → I) :
    cut h x = Fin.snoc (cut h.le x) (x ⟨n,h⟩) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]; rfl
  · rw [Fin.snoc_castSucc]; rfl

theorem cut_self (x : Fin r → I) : cut le_rfl x = x := rfl

def readDigit (t : ℕ) (h : n < r) (c : Fin n → Repair l) (x y : Fin r → I) : Digit l :=
  A.symbol t (A.build c (cut h.le x) (cut h.le y)) (x ⟨n,h⟩) (y ⟨n,h⟩)

/-- Every member of this rectangle meets the extra-trit test. -/
def live (t : ℕ) (h : n ≤ r) (c : Fin n → Repair l)
    (P Q : Finset (Fin r → I)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ Q, extended t (A.build c (cut h x) (cut h y))

theorem digit_add {P Q : Finset (Fin r → I)} {t : ℕ} {h : n < r} {c : Fin n → Repair l}
    (he : A.live t h.le c P Q) {x y X Y} (hx : x ∈ P) (hy : y ∈ Q)
    (hX : X ∈ P) (hY : Y ∈ Q) :
    A.readDigit t h c x y + A.readDigit t h c X Y =
      A.readDigit t h c x Y + A.readDigit t h c X y := by
  have hh := A.quotient_add t c _ _ _ _ (he _ hx _ hy) (he _ hX _ hY)
    (he _ hx _ hY) (he _ hX _ hy)
  have hg := A.local_add (x ⟨n,h⟩) (y ⟨n,h⟩) (X ⟨n,h⟩) (Y ⟨n,h⟩)
  unfold readDigit symbol
  rw [← Int.cast_add,← Int.cast_add]
  apply congrArg (Int.cast : ℤ → Digit l)
  linarith only [hg,congrArg (fun z => (2:ℤ)^base s * z) hh]

theorem label_split {P Q : Finset (Fin r → I)} {t : ℕ} {h : n < r} {c : Fin n → Repair l}
    (he : A.live t h.le c P Q) (hp : P.Nonempty) (hq : Q.Nonempty) :
    ∃ f g : (Fin r → I) → Digit l, ∀ x ∈ P, ∀ y ∈ Q,
      A.readDigit t h c x y = f x - g y := by
  obtain ⟨X,hX⟩ := hp
  obtain ⟨Y,hY⟩ := hq
  refine ⟨fun x => A.readDigit t h c x Y,
    fun y => A.readDigit t h c X Y - A.readDigit t h c X y,?_⟩
  intro x hx y hy
  have hh := A.digit_add (h := h) he hx hy hX hY
  apply add_right_cancel (b := A.readDigit t h c X Y)
  rw [hh]
  ring

theorem live_next {P Q : Finset (Fin r → I)} {t : ℕ} {h : n < r} {c : Fin n → Repair l}
    (he : A.live t h.le c P Q) (z : Digit l)
    (hz : ∀ x ∈ P, ∀ y ∈ Q, A.readDigit t h c x y = z) :
    A.live t h (Fin.snoc c (repair s z)) P Q := by
  intro x hx y hy
  rw [cut_next,cut_next,build_push,← hz x hx y hy]
  exact A.repair_correct (he x hx y hy) _ _

end Ternary.Clock.Alphabet
