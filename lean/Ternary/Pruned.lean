module

public import Ternary.Enumeration

/-!
# The last trit and the pruned inverse tree

The stronger residue test used by the correction mechanism determines the
residue of the source even after the remaining doublings. In particular
different words passing the stronger test count towards the pruned tree.
-/

@[expose] public section

set_option autoImplicit false

namespace Ternary.Shortcut

open Words Finset

/-- A source is retained when it is not a multiple of three. -/
def pruned (k t : ℕ) : Finset ℕ := (pre k t).filter fun x => ¬ 3 ∣ x

/-- Test the word and require the unpadded source to be one modulo three. -/
def extended (t : ℕ) (w : List ℕ) : Prop :=
  2 ^ w.sum * t ≡ num w + 3 ^ w.length [MOD 3 ^ (w.length + 1)]

variable {k t x : ℕ} {w : List ℕ}

theorem extended.fits (h : extended t w) : Fits t w := by
  rw [Fits,residue_iff]
  rw [extended, pow_succ] at h
  exact (h.of_mul_right 3).trans (by simp [Nat.ModEq])

theorem padded_trit (hx : x ∈ pre k t) (hw : word k x = w) (h : extended t w) :
    x ≡ 2 ^ (k - w.sum) [MOD 3] := by
  have hs : w.sum ≤ k := (mem_codes.mp (hw ▸ word_mem k x : w ∈ codes k)).2
  have he := word_affine k x
  rw [mem_pre.mp hx,hw] at he
  unfold extended at h
  have hm := h.mul_left (2 ^ (k - w.sum))
  rw [← mul_assoc, ← pow_add 2, Nat.sub_add_cancel hs, he, mul_add,
    add_comm (2 ^ (k - w.sum) * num w), mul_comm _ (3 ^ w.length), pow_succ] at hm
  exact (hm.add_right_cancel' _).mul_left_cancel' (by positivity)

theorem realize_pruned (hw : w ∈ codes k) (h : extended t w) :
    ∃ x ∈ pruned k t, word k x = w := by
  obtain ⟨x,hx,he⟩ := realize hw h.fits
  have ht := padded_trit hx he h
  have hn : ¬ 3 ∣ x := by
    intro h3
    have h2 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow ((ht.dvd_iff (dvd_refl _)).mp h3)
    exact (by decide : ¬ 3 ∣ 2) h2
  exact ⟨x,mem_filter.mpr ⟨hx,hn⟩,he⟩

/-- The combinatorial input for the lower bound in (1). -/
theorem pruned_lower (s : Finset (List ℕ))
    (hw : ∀ w ∈ s, Valid w ∧ w.sum ≤ k ∧ extended t w) :
    s.card ≤ (pruned k t).card := by
  apply card_le_card_of_surjOn (word k)
  intro w hs
  obtain ⟨hv,hk,ht⟩ := hw w hs
  exact realize_pruned (mem_codes.mpr ⟨hv,hk⟩) ht

theorem pruned_le_full (k t : ℕ) : (pruned k t).card ≤ (pre k t).card :=
  card_le_card (filter_subset _ _)

/-- An exact-budget word with positive length does not start with a doubling. -/
theorem odd_of_full {n : ℕ} (hl : (word k x).length = n + 1)
    (hs : (word k x).sum = k) : Odd x := by
  cases k with
  | zero => simp [word] at hl
  | succ k =>
    rw [Nat.odd_iff]
    have h := (mem_codes.mp (word_mem k (T x))).2
    by_cases he : x % 2 = 0
    · simp only [word, he, ↓reduceIte] at hs
      omega
    · omega

/-- Exact-budget bridge to sources with exactly `n+1` odd inputs. -/
theorem fixed_lower (n : ℕ) (s : Finset (List ℕ))
    (hw : ∀ w ∈ s, Valid w ∧ w.sum = k ∧ w.length = n + 1 ∧ extended t w) :
    s.card ≤ ((pruned k t).filter fun x => Odd x ∧ oddCount k x = n+1).card := by
  apply card_le_card_of_surjOn (word k)
  intro w hs
  obtain ⟨hv,hk,hl,ht⟩ := hw w hs
  obtain ⟨x,hx,he⟩ := realize_pruned (mem_codes.mpr ⟨hv,hk.le⟩) ht
  have hlen : (word k x).length = n + 1 := by rw [he,hl]
  refine ⟨x,mem_filter.mpr ⟨hx,odd_of_full hlen (by rw [he,hk]),?_⟩,he⟩
  rw [← word_length, hlen]

end Ternary.Shortcut
