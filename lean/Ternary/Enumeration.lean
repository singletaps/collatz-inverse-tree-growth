module

public import Ternary.Shortcut
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# From the ternary test to the entire inverse tree

Equation (36) is expressed as one finite sum over the gap words, with
`w.length` and `w.sum` playing the roles of the two indices. The empty word
contributes the term one. The identity holds over any commutative semiring.
-/

@[expose] public section

set_option autoImplicit false

namespace Ternary.Shortcut

open Words Finset

variable {k t x : ℕ} {w : List ℕ}

/-- The test used in the inverse sum. -/
def Fits (t : ℕ) (w : List ℕ) : Prop := residue w.length w = (t : ZMod (3 ^ w.length))

instance (t : ℕ) (w : List ℕ) : Decidable (Fits t w) := by unfold Fits; infer_instance

private theorem fits_tail {a : ℕ} (h : Fits t (a :: w)) : Fits t w := by
  unfold Fits at *
  rw [residue_iff, num_cons, List.sum_cons, List.length_cons, pow_succ, pow_add,
    mul_assoc] at h
  rw [residue_iff]
  have h' : 2 ^ a * (2 ^ w.sum * t) ≡ 2 ^ a * num w [MOD 3 ^ w.length] :=
    (h.of_mul_right 3).trans (by simp [Nat.ModEq])
  exact h'.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow _ _)

private theorem odd_lift (hs : (word k x).sum ≤ k)
    (h : Fits (T^[k] x) ((k + 1 - (word k x).sum) :: word k x)) :
    ∃ y, y % 2 ≠ 0 ∧ T y = x := by
  let w := word k x
  have ha : k + 1 - w.sum = k - w.sum + 1 := by change w.sum ≤ k at hs; omega
  have hb : k + 1 - w.sum + w.sum = k + 1 := by change w.sum ≤ k at hs; omega
  change Fits _ ((k + 1 - w.sum) :: w) at h
  rw [Fits, residue_iff, List.sum_cons, hb, List.length_cons, num_cons, ha,
    pow_succ' 2 k, pow_succ' 2 (k - w.sum), pow_succ, mul_assoc, word_affine] at h
  change 2 * (3 ^ w.length * x + 2 ^ (k - w.sum) * num w) ≡
    2 * 2 ^ (k - w.sum) * num w + 3 ^ w.length [MOD 3 ^ w.length * 3] at h
  rw [mul_add, ← mul_assoc 2 (2 ^ _), add_comm _ (3 ^ w.length),
    mul_left_comm 2 (3 ^ w.length)] at h
  have h' := h.add_right_cancel' _
  have hh : 3 ^ w.length * (2 * x) ≡ 3 ^ w.length * 1 [MOD 3 ^ w.length * 3] := by
    rw [mul_one]
    exact h'
  have he := hh.mul_left_cancel' (by positivity)
  change (2 * x) % 3 = 1 % 3 at he
  have hy : 2 * x / 3 % 2 ≠ 0 := by omega
  exact ⟨2 * x / 3,hy,by simp only [T, hy, ↓reduceIte]; omega⟩

theorem realize (hw : w ∈ codes k) (h : Fits t w) :
    ∃ x ∈ pre k t, word k x = w := by
  induction k generalizing w with
  | zero =>
    simp only [codes, mem_singleton] at hw
    exact ⟨t,mem_pre.mpr rfl,hw.symm⟩
  | succ k ih =>
    rw [codes, mem_union, mem_image] at hw
    rcases hw with hw | ⟨u,hu,rfl⟩
    · obtain ⟨x,hx,hwx⟩ := ih hw h
      have he : (2 * x) % 2 = 0 := by omega
      have hT : T (2 * x) = x := by simp [T, he]
      refine ⟨2 * x,mem_pre.mpr ?_,?_⟩
      · rw [Function.iterate_succ_apply, hT]
        exact mem_pre.mp hx
      · simp [word, he, hT, hwx]
    · obtain ⟨x,hx,hwx⟩ := ih hu (fits_tail h)
      rw [← mem_pre.mp hx, ← hwx] at h
      obtain ⟨y,hy,he⟩ := odd_lift (mem_codes.mp (word_mem k x)).2 h
      refine ⟨y,mem_pre.mpr ?_,?_⟩
      · rw [Function.iterate_succ_apply, he]
        exact mem_pre.mp hx
      · simp [word, hy, he, hwx]

variable {R : Type*} [CommSemiring R]

/-- The weighted sum over integer sources, without a restriction on first visits. -/
def A (k t : ℕ) (z : R) : R := ∑ x ∈ pre k t, z ^ oddCount k x

/-- The weighted inverse count of (36) over all words with total at most `k`. -/
theorem enumeration (k t : ℕ) (z : R) :
    A k t z = ∑ w ∈ codes k, if Fits t w then z ^ w.length else 0 := by
  rw [A, ← sum_filter]
  refine sum_bij (fun x _ => word k x) ?_ ?_ ?_ ?_
  · intro x hx
    refine mem_filter.mpr ⟨word_mem _ _,?_⟩
    rw [Fits, ← mem_pre.mp hx]
    exact word_residue _ _
  · intro x hx y hy h
    exact word_inj ((mem_pre.mp hx).trans (mem_pre.mp hy).symm) h
  · intro w hw
    obtain ⟨hw,h⟩ := mem_filter.mp hw
    obtain ⟨x,hx,he⟩ := realize hw h
    exact ⟨x,hx,he⟩
  · intro x _
    rw [word_length]

theorem count_eq (k t : ℕ) : A k t (1 : ℕ) = (pre k t).card := by simp [A]

theorem length_le {w : List ℕ} (hw : Valid w) : w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [valid_cons] at hw
    specialize ih hw.2
    rw [List.length_cons, List.sum_cons]
    omega

theorem periodic {s t k : ℕ} (z : R) (h : s ≡ t [MOD 3 ^ k]) : A k s z = A k t z := by
  rw [enumeration, enumeration]
  refine sum_congr rfl ?_
  intro w hw
  obtain ⟨hv,hs⟩ := mem_codes.mp hw
  have he : (s : ZMod (3 ^ w.length)) = t :=
    (ZMod.natCast_eq_natCast_iff ..).mpr
      (h.of_dvd (pow_dvd_pow _ ((length_le hv).trans hs)))
  simp only [Fits, he]

end Ternary.Shortcut
