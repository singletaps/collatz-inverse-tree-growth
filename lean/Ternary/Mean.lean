module

public import Ternary.Enumeration
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The finite mean and the lower bound on the maximum

The weighted mean is proved after clearing the factor `3^k`. This also
works in positive characteristic. The last two statements use only natural
numbers and make the order of the quantifiers explicit.
-/

@[expose] public section

set_option autoImplicit false

namespace Ternary.Shortcut

open Finset Words

variable {R : Type*} [CommSemiring R]

theorem sum_fits (w : List ℕ) (n : ℕ) (a : R) :
    (∑ t ∈ range (3 ^ w.length * n), if Fits t w then a else 0) = (n : R) * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    have h : ∀ t ∈ range (3 ^ w.length),
        Fits (3 ^ w.length * n + t) w ↔ low w.length w = t := by
      intro t ht
      have he : (↑(3 ^ w.length * n + t : ℕ) : ZMod (3 ^ w.length)) = t := by
        rw [ZMod.natCast_eq_natCast_iff]
        simp [Nat.ModEq]
      rw [Fits, he]
      exact ⟨fun h => by rw [low,h,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp ht)],
        fun h => by rw [← h, low, ZMod.natCast_zmod_val]⟩
    calc
      _ = ∑ t ∈ range (3 ^ w.length), if low w.length w = t then a else 0 := by
        exact sum_congr rfl fun t ht => if_congr (h t ht) rfl rfl
      _ = a := by
        have hm : low w.length w ∈ range (3 ^ w.length) := mem_range.mpr (ZMod.val_lt _)
        rw [sum_ite_eq _ _ (fun _ => a)]
        simp only [hm, ↓reduceIte]

theorem codes_sum (k : ℕ) (z : R) :
    ∑ w ∈ codes k, (3 : R) ^ (k - w.length) * z ^ w.length = (3 + z) ^ k := by
  induction k with
  | zero => simp [codes]
  | succ k ih =>
    let f := fun w : List ℕ => (k + 1 - w.sum) :: w
    have hd : Disjoint (codes k) ((codes k).image f) := by
      rw [disjoint_left]
      intro w hw h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      have hn := (mem_codes.mp hu).2
      have hm := (mem_codes.mp hw).2
      simp only [f, List.sum_cons] at hm
      omega
    have hf : Set.InjOn f ↑(codes k) := fun _ _ _ _ h => (List.cons.inj h).2
    rw [codes, sum_union hd, sum_image hf, pow_succ' (3 + z), ← ih, add_mul,
      mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl ?_
      intro w hw
      obtain ⟨hv,hs⟩ := mem_codes.mp hw
      have hl := (length_le hv).trans hs
      rw [show k + 1 - w.length = k - w.length + 1 by omega, pow_succ', mul_assoc]
    · refine sum_congr rfl ?_
      intro w _
      simp only [f, List.length_cons, Nat.succ_sub_succ_eq_sub, pow_succ']
      ring

/-- Exact weighted sum over one period, equivalently mean `(1+z/3)^k`. -/
theorem mean (k : ℕ) (z : R) : ∑ t ∈ range (3 ^ k), A k t z = (3 + z) ^ k := by
  simp only [enumeration]
  rw [sum_comm, ← codes_sum]
  refine sum_congr rfl ?_
  intro w hw
  obtain ⟨hv,hs⟩ := mem_codes.mp hw
  have hl := (length_le hv).trans hs
  have he : 3 ^ w.length * 3 ^ (k - w.length) = 3 ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hl]
  have h := sum_fits w (3 ^ (k - w.length)) (z ^ w.length)
  rw [he, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

theorem mass (k : ℕ) : ∑ t ∈ range (3 ^ k), (pre k t).card = 4 ^ k := by
  simpa [count_eq] using mean k (1 : ℕ)

/-- A positive integer endpoint attains at least the mean at each horizon. -/
theorem exists_large (k : ℕ) :
    ∃ t : ℕ, 0 < t ∧ 4 ^ k ≤ 3 ^ k * (pre k t).card := by
  have hp : 0 < 3 ^ k := by positivity
  obtain ⟨t,_,ht⟩ := exists_max_image (range (3 ^ k)) (fun t => (pre k t).card)
    ⟨0,mem_range.mpr hp⟩
  have he : (pre k (t + 3 ^ k)).card = (pre k t).card := by
    rw [← count_eq, ← count_eq]
    exact periodic _ (by simp [Nat.ModEq])
  refine ⟨t + 3 ^ k,by omega,?_⟩
  rw [he, ← mass]
  exact (sum_le_sum ht).trans_eq (by simp)

end Ternary.Shortcut
