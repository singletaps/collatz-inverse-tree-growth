module

public import Ternary.ScheduleWindows

/-!
# An eventual uniform exponent without taking a maximum over schedules
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.ModBlock.ScheduledCode

open Finset Real Filter
open scoped Topology

variable {I : Type*} [Fintype I] {S : ℕ → Type*} {p d H n m : ℕ} [Fact p.Prime]
    (C : ScheduledCode I S p d H)

variable {q β γ ω : ℝ}

/-- The exponent β holds uniformly at all sufficiently large lengths. -/
def Good (q β : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ s : S n,
    log (moment q (C.dist n s)) ≤ -β * (d*n : ℕ) * log p

/-- Capping at the uniform exponent handles empty families of schedules.
For a nonempty family the same bound follows from the size of the ring. -/
def rates (q : ℝ) := {β : ℝ | β ≤ q-1 ∧ C.Good q β}

def exponent (q : ℝ) : ℝ := sSup (C.rates q)

theorem good_zero (hN : p^d < Fintype.card I) (hq : 1 < q) : C.Good q 0 := by
  refine ⟨0,?_⟩
  intro n _ s
  have ha := C.law hN n s
  have hh : moment q (C.dist n s) ≤ 1 := by
    apply le_trans _ ha.total.le
    exact sum_le_sum fun i _ => Real.rpow_le_self_of_le_one (ha.nonneg i)
      (ha.le_one i) hq.le
  rw [neg_zero, zero_mul, zero_mul]
  exact Real.log_nonpos (moment_pos ha q).le hh

theorem rates_nonempty (hN : p^d < Fintype.card I) (hq : 1 < q) :
    (C.rates q).Nonempty :=
  ⟨0, sub_nonneg.mpr hq.le, C.good_zero hN hq⟩

theorem rate_le (h : β ∈ C.rates q) : β ≤ C.exponent q :=
  le_csSup (show BddAbove (C.rates q) from ⟨q-1, fun _ ha => ha.1⟩) h

theorem exponent_le (hN : p^d < Fintype.card I) (hq : 1 < q) :
    C.exponent q ≤ q-1 :=
  csSup_le (C.rates_nonempty hN hq) fun _ ha => ha.1

theorem good_of_lt (hN : p^d < Fintype.card I) (hq : 1 < q) (hβ : β < C.exponent q) :
    C.Good q β := by
  obtain ⟨γ,⟨_,N,hN'⟩,h⟩ := exists_lt_of_lt_csSup (C.rates_nonempty hN hq) hβ
  refine ⟨N,?_⟩
  intro n hn s
  exact (hN' n hn s).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg h.le) (Nat.cast_nonneg _)) (log_prime_pos p).le)

/-- An output law at an aligned depth. The index avoids casting laws
between dependent function types. -/
inductive Occurs : ∀ r : ℕ, (ZMod (p^r) → ℝ) → Prop where
  | actual (n : ℕ) (s : S n) : Occurs (d*n) (C.dist n s)

theorem whole (hd : 0 < d) (hN : p^d < Fintype.card I) (hq : 1 < q)
    (β : ℝ) (hβ : β < C.exponent q) :
    ∃ N : ℕ, ∀ r ≥ N, ∀ a, C.Occurs r a → log (moment q a) ≤ -β*r*log p := by
  obtain ⟨N,hu⟩ := C.good_of_lt hN hq hβ
  refine ⟨d*N,?_⟩
  intro r hr a h
  cases h with
  | actual n s => exact hu n (Nat.le_of_mul_le_mul_left hr hd) s

theorem windows (hd : 0 < d) (hN : p^d < Fintype.card I) (hq : 1 < q)
    (β : ℝ) (hβ : β < C.exponent q) :
    ∃ D : ℕ, 0 < D ∧ ∀ r ≥ D, ∀ a, C.Occurs r a → Regular a D q β := by
  obtain ⟨γ,h1,h2⟩ := exists_between hβ
  obtain ⟨N,hu⟩ := C.good_of_lt hN hq h2
  obtain ⟨M,hM⟩ := exists_nat_gt (β / (γ-β))
  let B := max N M
  have hb : β ≤ B * (γ-β) :=
    (div_le_iff₀ (sub_pos.mpr h1)).mp (hM.le.trans (Nat.cast_le.mpr (le_max_right _ _)))
  have hsize : -γ * (d*B : ℕ) * log p ≤ -β * (d*(B+1) : ℕ) * log p := by
    apply mul_le_mul_of_nonneg_right _ (log_prime_pos p).le
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  refine ⟨d*(B+1), Nat.mul_pos hd (Nat.succ_pos B), ?_⟩
  intro r _ a ha
  cases ha with
  | actual n s =>
    intro i hi y hy
    obtain ⟨v,hv⟩ := C.window hd hN hq hi hy
    exact (Real.log_le_log (moment_pos ((C.law hN n s).cond _ _ hy) q) hv).trans
      ((hu B (le_max_left _ _) v).trans hsize)

/-- Uniform convolution gain for every fresh scheduled suffix. -/
theorem fresh_gain (hd : 0 < d) (hN : p^d < Fintype.card I) (hq : 1 < q)
    (hσ : C.exponent q < q-1) (hω : 0 < ω) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ m ≥ M, ∀ (s : S m) (b : ZMod (p^(d*m)) → ℝ),
      Law b → (∀ y, b y ≤ (p : ℝ)^(-(ω * (d*m : ℕ)))) →
      ∀ u : (ZMod (p^(d*m)))ˣ,
      log (moment q (convolve (fun x => C.dist m s (u.val*x)) b)) ≤
        -(C.exponent q+c) * (d*m : ℕ) * log p := by
  obtain ⟨c,hc,M,h⟩ := envelope_affine C.Occurs hq hσ hω
    (C.whole hd hN hq) (C.windows hd hN hq)
  refine ⟨c,hc,M,?_⟩
  intro m hm s b hb hcap u
  simpa only [add_zero] using h (d*m) (hm.trans (Nat.le_mul_of_pos_left m hd))
    (C.dist m s) b (.actual m s) (C.law hN _ _) hb hcap u 0

end Ternary.ModBlock.ScheduledCode
