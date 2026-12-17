module

public import Ternary.GeometricGrouping
public import Ternary.Envelope

/-!
# One convolution estimate for all alphabet cutoffs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Syracuse.Geometric

open Finset Filter Real
open scoped Topology

variable {K n m : ℕ} {q : ℝ}

open Ternary.ModBlock

variable {β γ ω : ℝ}

/-- A uniform bound across all truncation lengths at all sufficiently
large output depths. -/
def Good (q β : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ K ≥ 5, log (moment q (mu K n)) ≤ -β*n*log 3

def rates (q : ℝ) := {β : ℝ | β ≤ q-1 ∧ Good q β}

def exponent (q : ℝ) := sSup (rates q)

theorem good_zero (hq : 1 < q) : Good q 0 := by
  refine ⟨0,?_⟩
  intro n _ K hK
  have ha := mu_law hK n
  have hh : moment q (mu K n) ≤ 1 := by
    apply le_trans _ ha.total.le
    exact sum_le_sum fun i _ => Real.rpow_le_self_of_le_one (ha.nonneg i)
      (ha.le_one i) hq.le
  rw [neg_zero, zero_mul, zero_mul]
  exact Real.log_nonpos (moment_pos ha q).le hh

theorem rate_le (h : β ∈ rates q) : β ≤ exponent q :=
  le_csSup (show BddAbove (rates q) from ⟨q-1,fun _ ha => ha.1⟩) h

theorem exponent_bounds (hq : 1 < q) : 0 ≤ exponent q ∧ exponent q ≤ q-1 := by
  have h0 : (0:ℝ) ∈ rates q := ⟨sub_nonneg.mpr hq.le, good_zero hq⟩
  exact ⟨rate_le h0, csSup_le ⟨0,h0⟩ (fun _ ha => ha.1)⟩

theorem good_mono (h : Good q β) (hγ : γ ≤ β) : Good q γ := by
  obtain ⟨N,hh⟩ := h
  refine ⟨N,?_⟩
  intro n hn K hK
  exact (hh n hn K hK).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg hγ) (Nat.cast_nonneg _))
    (Real.log_pos (by norm_num : (1:ℝ) < 3)).le)

theorem good_of_lt (hq : 1 < q) (hβ : β < exponent q) : Good q β := by
  have h0 : (rates q).Nonempty := ⟨0,sub_nonneg.mpr hq.le,good_zero hq⟩
  obtain ⟨γ,hγ,h⟩ := exists_lt_of_lt_csSup h0 hβ
  exact good_mono hγ.2 h.le

/-- The density cutoff may vary freely with depth. -/
def admissible (n : ℕ) (a : ZMod (3^n) → ℝ) : Prop := ∃ K ≥ 5, a = mu K n

theorem whole (hq : 1 < q) (β : ℝ) (hβ : β < exponent q) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a, admissible n a → log (moment q a) ≤ -β*n*log 3 := by
  obtain ⟨N,h⟩ := good_of_lt hq hβ
  refine ⟨N,?_⟩
  rintro n hn _ ⟨K,hK,rfl⟩
  exact h n hn K hK

theorem windows (hq : 1 < q) (β : ℝ) (hβ : β < exponent q) :
    ∃ D : ℕ, 0 < D ∧ ∀ n ≥ D, ∀ a, admissible n a → Regular a D q β := by
  obtain ⟨N,h⟩ := good_of_lt hq hβ
  refine ⟨N+1,Nat.succ_pos _,?_⟩
  rintro n _ _ ⟨K,hK,rfl⟩
  have he := h (N+1) (Nat.le_succ _) K hK
  exact (tower hK hq).regular (by simpa using he) _

/-- The uniform convolution theorem also controls affine suffixes for
every truncation at once. -/
theorem fresh_gain (hq : 1 < q) (hσ : exponent q < q-1) (hω : 0 < ω) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ m ≥ N, ∀ K ≥ 5,
      FlatAt (mu K) q ω
        ((3:ℝ)^(-((exponent q+c)*m)) / moment q (mu K m)) m := by
  obtain ⟨c,hc,N,hu⟩ := envelope_affine admissible hq hσ hω (whole hq) (windows hq)
  refine ⟨c,hc,N,?_⟩
  intro m hm K hK b u v hb hcap
  have ha := mu_law hK m
  have hcap' (y) : b y ≤ ((3:ℕ):ℝ)^(-(ω*m)) := hcap y
  have he := hu m hm (mu K m) b ⟨K,hK,rfl⟩ ha hb hcap' u v
  rw [div_mul_cancel₀ _ (moment_pos ha q).ne', affine_moment]
  rw [affine_moment] at he
  let b' := b ∘ (Units.mulLeft u).symm
  have hb' : Law b' := ⟨fun _ => hb.nonneg _, (Equiv.sum_comp _ b).trans hb.total⟩
  have hp : (0:ℝ) < 3 := by norm_num
  change moment q (convolve (mu K m) b') ≤ (3:ℝ)^(-((exponent q+c)*m))
  rw [← Real.log_le_log_iff (moment_pos (ha.convolve hb') q)
      (rpow_pos_of_pos hp _), Real.log_rpow hp, ← neg_mul]
  simpa only [Nat.cast_ofNat] using he

end Ternary.Syracuse.Geometric
