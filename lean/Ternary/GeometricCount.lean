module

public import Ternary.GeometricPeak
public import Ternary.Growth

/-!
# From truncated geometric atom bounds to actual shortcut preimages
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Shortcut

open Finset Filter Real
open Ternary.Words Ternary.Syracuse
open scoped Topology

variable {K k n t : ℕ}

/-- Every positive word with the required budget is represented when
the alphabet cutoff is at least the budget. -/
theorem letters_cover {w : List ℕ} (hv : Valid w) (hs : w.sum ≤ K) (hn : w.length = n) :
    ∃ v : Fin n → Fin K, letters v = w := by
  have hlen : w.reverse.length = n := by simp [hn]
  let idx := fun i : Fin n => Fin.cast hlen.symm i
  let e := fun i : Fin n => w.reverse.get (idx i)
  have he (i : Fin n) : e i ∈ w :=
    List.mem_reverse.mp (w.reverse.get_mem (idx i))
  have hpos (i : Fin n) : 0 < e i := hv _ (he i)
  have hle (i : Fin n) : e i ≤ K := (List.le_sum_of_mem (he i)).trans hs
  let v := fun i : Fin n => (⟨e i - 1, by have := hpos i; have := hle i; omega⟩ : Fin K)
  have he' (i : Fin n) : (v i).val + 1 = e i := Nat.sub_add_cancel (hpos i)
  refine ⟨v,?_⟩
  have hlist : List.ofFn e = w.reverse := by
    apply List.ext_getElem (by simp [hn])
    intro j hj hj'
    rw [List.getElem_ofFn]
    rfl
  simp only [letters, he', hlist, List.reverse_reverse]

/-- The full inverse cardinality is the number of fitting positive gap
words. Repeated visits are counted at the prescribed time. -/
theorem pre_count (k t : ℕ) :
    (pre k t).card = ((codes k).filter (Fits t)).card := by
  rw [← count_eq, enumeration, card_filter]
  simp only [one_pow]

theorem words_fiber (hK : k ≤ K) (n t : ℕ) :
    (((codes k).filter (Fits t)).filter (fun w => w.length = n)).card ≤
      (univ.filter (fun v : Fin n → Fin K =>
        (letters v).sum ≤ k ∧ (model K).code n v = (t : ZMod (3^n)))).card := by
  apply card_le_card_of_surjOn letters
  intro w hw
  obtain ⟨hw,hn⟩ := mem_filter.mp hw
  obtain ⟨hw,ht⟩ := mem_filter.mp hw
  obtain ⟨hv,hs⟩ := mem_codes.mp hw
  obtain ⟨v,rfl⟩ := letters_cover hv (hs.trans hK) hn
  refine ⟨v,mem_filter.mpr ⟨mem_univ _,hs,?_⟩,rfl⟩
  rw [Fits, length_letters] at ht
  exact ht

theorem counted_weight (hK : 5 ≤ K) (k n t : ℕ) :
    ((univ.filter (fun v : Fin n → Fin K =>
      (letters v).sum ≤ k ∧ (model K).code n v = (t : ZMod (3^n)))).card : ℝ) *
      ((3:ℝ)⁻¹^n * (3/4:ℝ)^k) ≤ Geometric.mu K n (t : ZMod (3^n)) := by
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  change _ ≤ push ((model K).code n) (Geometric.mass K n) _
  apply sum_le_sum
  intro v _
  split
  next h =>
    simp only [h.2, ite_true]
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) h.1)
      (by positivity)) (Geometric.mass_ge hK v)
  next =>
    split
    · exact (Geometric.mass_law hK n).nonneg _
    · exact le_rfl

/-- Finite version of (10). The cutoff can be chosen anew for every k. -/
theorem pre_bound (hK : 5 ≤ K) (hk : k ≤ K) (t : ℕ) :
    ((pre k t).card : ℝ) ≤ (4/3:ℝ)^k *
      ∑ n ∈ range (k+1), (3:ℝ)^n * Geometric.mu K n (t : ZMod (3^n)) := by
  have he : Set.MapsTo (fun w : List ℕ => w.length)
      ↑((codes k).filter (Fits t)) ↑(range (k+1)) := by
    intro w hw
    obtain ⟨hv,hs⟩ := mem_codes.mp (mem_filter.mp hw).1
    exact mem_range.mpr (Nat.lt_succ_of_le ((length_le hv).trans hs))
  rw [pre_count, card_eq_sum_card_fiberwise he, Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro n _
  have hc := counted_weight hK k n t
  refine (Nat.cast_le.mpr (words_fiber hk n t)).trans ?_
  rw [show (3/4 : ℝ) = (4/3 : ℝ)⁻¹ by norm_num, inv_pow, inv_pow,
    ← mul_inv, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hc
  exact hc.trans_eq (by ring)

/-- The full inverse tree has upper exponential base at most 4/3.
The threshold is independent of the target, including multiples of three. -/
theorem uniform_upper :
    ∀ b : ℝ, 4/3 < b → ∀ᶠ k : ℕ in atTop, ∀ t : ℕ,
      ((pre k t).card : ℝ) ≤ b^k := by
  intro b hb
  let r := (1 + b*(3/4))/2
  have hr : 1 < r := by unfold r; linarith only [hb]
  have hpos : 0 < r := zero_lt_one.trans hr
  have hrb : (4/3:ℝ)*r < b := by unfold r; linarith only [hb]
  obtain ⟨N,hu⟩ := Geometric.peak_all hr
  have hh := Growth.absorb_polynomial 1 (2*3^N) (by positivity) hrb
  filter_upwards [eventually_ge_atTop 5, hh] with k hk hk'
  intro t
  have hsum : (∑ n ∈ range (k+1), (3:ℝ)^n * Geometric.mu k n (t : ZMod (3^n))) ≤
      (k+1:ℝ)*(3^N*r^k) := by
    have he := sum_le_sum (s := range (k+1)) (fun n hn =>
      (hu n k hk (t : ZMod (3^n))).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr.le (Nat.le_of_lt_succ (mem_range.mp hn))) (by positivity)))
    simpa only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using he
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h2 : (k+1:ℝ) ≤ 2*k := by linarith only [h1]
  refine (pre_bound hk le_rfl t).trans ?_
  calc
    _ ≤ (4/3:ℝ)^k * ((2*k)*(3^N*r^k)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hsum.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    _ = (2*3^N)*(k:ℝ)^1*((4/3:ℝ)*r)^k := by rw [mul_pow]; ring
    _ ≤ _ := hk'.le

end Ternary.Shortcut
