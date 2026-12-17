module

public import Ternary.Windows

/-!
# Finite convolution flattening

All logarithms are natural. The exponent normalization includes log p.
No limit or compatibility assumption is required in the finite estimate.
-/

@[expose] public section

noncomputable section

namespace Ternary

open Finset Real

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

omit [AddCommGroup G] in
theorem push_pair (Q : G × G → ℝ) : push (pair Prod.fst Prod.snd) Q = Q :=
  push_id Q

theorem push_shear (Q : G × G → ℝ) :
    push (pair (fun z : G × G => z.1 + z.2) Prod.snd) Q = shear Q := by
  funext z
  obtain ⟨x,y⟩ := z
  unfold push
  rw [sum_eq_single (x-y,y)]
  · simp [pair, shear]
  · rintro ⟨u,v⟩ _ hn
    by_cases h : v = y
    · subst v
      simp [pair, show u + y ≠ x from mt eq_sub_iff_add_eq.mpr
        (fun h => hn (Prod.ext h rfl))]
    · simp [pair, h]
  · simp

omit [AddCommGroup G] in
theorem push_fst (Q : G × G → ℝ) : push Prod.fst Q = left Q := by
  rw [← left_push (Y := Prod.snd)]
  exact congrArg left (push_id Q)

omit [AddCommGroup G] in
theorem push_snd (Q : G × G → ℝ) : push Prod.snd Q = right Q := by
  rw [← right_push (X := Prod.fst)]
  exact congrArg right (push_id Q)

omit [DecidableEq G] in
theorem gibbs_support_and_loss {a b : G → ℝ} {q : ℝ} (ha : Law a) (hb : Law b) (hq : 1 < q) :
    let Q := gibbs q a b
    Dominated (left Q) a ∧ log (moment q (convolve a b)) ≤
      log (moment q a) - kl (left Q) (tilt q a) - mi Q := by
  have hQ := gibbs_law ha hb hq
  obtain ⟨hl,hr⟩ := gibbs_support ha hb hq
  constructor
  · intro x hx
    rcases (ha.nonneg x).eq_or_lt with h | h
    · have he := hl x hx
      simp [tilt, ← h, Real.zero_rpow (by linarith : q ≠ 0)] at he
    exact h
  · have he := gibbs_identity ha hb hq
    rw [Real.log_div (moment_pos ha q).ne' (moment_pos (ha.convolve hb) q).ne'] at he
    have h1 := mul_nonneg (zero_lt_one.trans hq).le (kl_bounds hQ.right hb hr).1
    have h2 := mul_nonneg (sub_nonneg.mpr hq.le) (mi_nonneg hQ.shear)
    linarith only [he, h1, h2]

namespace ModBlock

variable {p D m : ℕ} [Fact p.Prime] {q β δ d t σ ω : ℝ}
    {a b : ZMod (p^m) → ℝ}

theorem gibbs_terminal (ha : Law a) (hb : Law b) (hq : 1 < q)
    (hcap : ∀ y, b y ≤ exp (-(ω * m * log p))) :
    let Q := gibbs q a b
    let L := log (moment q a / moment q (convolve a b))
    Dominated (push Prod.fst Q) a ∧
    info Prod.fst Prod.snd Q m ≤ L + L / (q-1) ∧
    ω*m*log p - L ≤ prefixH Prod.snd Prod.fst Q m ∧
    log (moment q (convolve a b)) ≤ potential Prod.fst Prod.snd Q a q m := by
  let Q := gibbs q a b
  have hQ : Law Q := gibbs_law ha hb hq
  obtain ⟨hs,he⟩ := gibbs_support_and_loss ha hb hq
  have hs' : Dominated (push Prod.fst Q) a := by rw [push_fst]; exact hs
  obtain ⟨hi,_,hh⟩ := gibbs_estimates ha hb hq hcap
  refine ⟨hs', ?_, ?_, ?_⟩
  · rw [info_end, push_pair, push_shear]
    exact hi
  · have hm : SameInfo (pair Prod.snd Prod.fst : ZMod (p^m) × ZMod (p^m) → _)
        (pair Prod.fst Prod.snd) := by
      intro u v
      simp only [pair, Prod.mk.injEq, and_comm]
    rw [prefixH_end, hm.H_eq, H, H, push_pair, push_fst]
    exact hh
  · rw [potential_end Prod.fst Prod.snd hQ ha hs', push_pair, push_fst]
    exact he

/-- Finite estimate with a linear main term and a boundary correction.
Dividing through by log p gives the base-p version. -/
theorem Control.finite (C : Control p D q β δ d t) (ha : Law a) (hb : Law b)
    (hm : D ≤ m) (hc : Regular a D q β)
    (hglobal : -σ * m * log p ≤ log (moment q a))
    (hcap : ∀ y, b y ≤ exp (-(ω * m * log p))) :
    ((β + (ω-δ)*d - σ)*m - (β-δ*d+d)*D)*log p ≤
      (1+d+d*t*D*(1+(q-1)⁻¹)) * log (moment q a / moment q (convolve a b)) := by
  let Q := gibbs q a b
  let L := log (moment q a / moment q (convolve a b))
  have hQ : Law Q := gibbs_law ha hb C.order
  obtain ⟨hs, hi, hh, hf⟩ := gibbs_terminal ha hb C.order hcap
  have h := hf.trans (C.total Prod.fst Prod.snd hQ ha hs hc hm)
  have he : L = log (moment q a) - log (moment q (convolve a b)) :=
    Real.log_div (moment_pos ha q).ne' (moment_pos (ha.convolve hb) q).ne'
  have h1 := mul_le_mul_of_nonneg_left hh C.gain.le
  have h2 := mul_le_mul_of_nonneg_left hi
    (mul_nonneg (mul_pos C.gain C.penalty).le (Nat.cast_nonneg D))
  change _ ≤ _ * L
  change d * (ω*m*log p - L) ≤ d * prefixH Prod.snd Prod.fst Q m at h1
  change d*t*D*info Prod.fst Prod.snd Q m ≤ d*t*D*(L + L / (q-1)) at h2
  rw [div_eq_mul_inv L] at h2
  linarith only [h, h1, h2, he, hglobal]

theorem prime_real_pos (p : ℕ) [hp : Fact p.Prime] : 0 < (p : ℝ) :=
  Nat.cast_pos.mpr hp.out.pos

private theorem exp_gain {c : ℝ} (ha : Law a) (hb : Law b)
    (h : c*m*log p ≤ log (moment q a / moment q (convolve a b))) :
    moment q (convolve a b) ≤ (p : ℝ) ^ (-(c*m)) * moment q a := by
  have h1 := moment_pos ha q
  have h2 := moment_pos (ha.convolve hb) q
  have hp := prime_real_pos p
  have hr := rpow_pos_of_pos hp (-(c*(m : ℝ)))
  apply (Real.log_le_log_iff h2 (mul_pos hr h1)).mp
  rw [Real.log_mul hr.ne' h1.ne', Real.log_rpow hp]
  rw [Real.log_div h1.ne' h2.ne'] at h
  linarith only [h]

/-- A uniform exponent for all sufficiently deep finite laws. Neither
the distribution of a nor that of b needs to be fixed across depths. -/
theorem Control.uniform (C : Control p D q β δ d t) (hgap : σ < β + (ω-δ)*d) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ a b : ZMod (p^m) → ℝ,
      Law a → Law b → Regular a D q β → -σ*m*log p ≤ log (moment q a) →
      (∀ y, b y ≤ (p : ℝ) ^ (-(ω*m))) →
      moment q (convolve a b) ≤ (p : ℝ) ^ (-(c*m)) * moment q a := by
  let A := β + (ω-δ)*d - σ
  let B := 1+d+d*t*D*(1+(q-1)⁻¹)
  let K := (β-δ*d+d)*D
  have hA : 0 < A := sub_pos.mpr hgap
  have hB : 0 < B := add_pos (add_pos one_pos C.gain)
    (mul_pos (mul_pos (mul_pos C.gain C.penalty) (Nat.cast_pos.mpr C.length))
      (add_pos one_pos (inv_pos.mpr (sub_pos.mpr C.order))))
  obtain ⟨N,hN⟩ := exists_nat_gt (K / (A/2))
  refine ⟨A / 2 / B, div_pos (half_pos hA) hB, max D N, ?_⟩
  intro m hm a b ha hb hc hglobal hcap
  have hcap' (y) : b y ≤ exp (-(ω*m*log p)) := by
    have h := hcap y
    rw [Real.rpow_def_of_pos (prime_real_pos p), mul_neg, mul_comm (log p)] at h
    exact h
  have h := C.finite ha hb ((le_max_left _ _).trans hm) hc hglobal hcap'
  have hlarge : K ≤ m * (A/2) := by
    apply (div_le_iff₀ (half_pos hA)).mp
    exact hN.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hm))
  apply exp_gain ha hb
  apply le_of_mul_le_mul_left _ hB
  change B * (A / 2 / B * m * log p) ≤ B * _
  rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hB.ne']
  change (A*m-K)*log p ≤ B * _ at h
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hlarge])
    (log_prime_pos p).le) h

/-- Affine change of variables using a unit u and a shift v. We use
precomposition, which runs through the same collection of permutations. -/
theorem affine_moment (q : ℝ) (a b : ZMod (p^m) → ℝ)
    (u : (ZMod (p^m))ˣ) (v : ZMod (p^m)) :
    moment q (convolve (fun x => a (u.val * x + v)) b) =
    moment q (convolve a (b ∘ (Units.mulLeft u).symm)) := by
  let e := (Units.mulLeft u).trans (Equiv.addRight v)
  unfold moment
  rw [← Equiv.sum_comp e (fun x => convolve a (b ∘ (Units.mulLeft u).symm) x ^ q)]
  apply sum_congr rfl
  intro x _
  congr 1
  unfold convolve left
  rw [← Equiv.sum_comp (Units.mulLeft u)
    (fun y => shear (independent a (b ∘ (Units.mulLeft u).symm)) (e x,y))]
  apply sum_congr rfl
  intro y _
  simp only [shear, independent, Function.comp_apply, Equiv.symm_apply_apply]
  change a (u.val * (x-y) + v) * b y = a (u.val*x+v-u.val*y) * b y
  congr 2
  ring

end ModBlock

end Ternary
