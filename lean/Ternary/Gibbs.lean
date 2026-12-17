module

public import Ternary.Information

/-!
# The finite Gibbs coupling

Equations (5) and (6) for real q > 1. The group may be any finite additive
commutative group. No strict positivity assumption is placed on the input laws.
-/

@[expose] public section

noncomputable section

namespace Ternary

open Finset Real

variable {ι : Type*} [Fintype ι] {a b : ι → ℝ} {q : ℝ}

private theorem sum_div_const (c : ℝ) (f : ι → ℝ) :
    (∑ i, f i) / c = ∑ i, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Power sum. -/
def moment (q : ℝ) (a : ι → ℝ) : ℝ := ∑ i, a i ^ q

/-- Probability obtained by reweighting with a real power. -/
def tilt (q : ℝ) (a : ι → ℝ) (i : ι) : ℝ := a i ^ q / moment q a

theorem moment_pos (ha : Law a) (q : ℝ) : 0 < moment q a := by
  obtain ⟨i,hi⟩ := ha.exists_pos
  exact sum_pos' (fun j _ => rpow_nonneg (ha.nonneg j) _)
    ⟨i,mem_univ _, rpow_pos_of_pos hi _⟩

theorem Law.tilt (ha : Law a) (q : ℝ) : Law (Ternary.tilt q a) where
  nonneg i := div_nonneg (rpow_nonneg (ha.nonneg i) _) (moment_pos ha q).le
  total := by
    simp only [Ternary.tilt, ← sum_div_const]
    exact div_self (moment_pos ha q).ne'

theorem tilt_pos (ha : Law a) (q : ℝ) {i : ι} (hi : 0 < a i) :
    0 < tilt q a i := div_pos (rpow_pos_of_pos hi _) (moment_pos ha q)

theorem log_tilt (ha : Law a) (q : ℝ) {i : ι} (hi : 0 < a i) :
    log (tilt q a i) = q * log (a i) - log (moment q a) := by
  rw [tilt, Real.log_div (rpow_pos_of_pos hi q).ne' (moment_pos ha q).ne',
      Real.log_rpow hi]

/-- Equation (5). The KL arguments are supported. -/
theorem score_identity (ha : Law a) (hb : Law b) (hs : Dominated b a) (q : ℝ) :
    ent b + q * (∑ i, b i * log (a i)) = log (moment q a) - kl b (tilt q a) := by
  have key : kl b (tilt q a) =
      ∑ i, (b i * log (b i) - q * (b i * log (a i)) + b i * log (moment q a)) := by
    apply sum_congr rfl
    intro i _
    rcases (hb.nonneg i).eq_or_lt with h | h
    · simp [← h]
    rw [log_tilt ha q (hs i h)]
    ring
  rw [key, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      ← sum_mul, hb.total, one_mul, ent]
  ring

theorem score_le (ha : Law a) (hb : Law b) (hs : Dominated b a) (q : ℝ) :
    ent b + q * (∑ i, b i * log (a i)) ≤ log (moment q a) := by
  rw [score_identity ha hb hs]
  exact sub_le_self _ (kl_bounds hb (ha.tilt q) (fun i h => tilt_pos ha q (hs i h))).1

theorem score_le_ent (ha : Law a) (hb : Law b) (hs : Dominated b a) (hq : 0 ≤ q) :
    ent b + q * (∑ i, b i * log (a i)) ≤ -(q - 1) * ent b := by
  have hh := (kl_bounds hb ha hs).1
  simp only [kl, mul_sub, sum_sub_distrib] at hh
  unfold ent
  linarith only [mul_nonneg hq hh]

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- Change coordinates from (X,Y) to (X+Y,Y). -/
def shear (Q : G × G → ℝ) (z : G × G) : ℝ := Q (z.1 - z.2, z.2)

/-- Convolution on the finite group. -/
def convolve (a b : G → ℝ) : G → ℝ := left (shear (independent a b))

/-- A reindexing formula for expectations of a function of the sum and noise. -/
theorem shear_sum (Q : G × G → ℝ) (f : G × G → ℝ) :
    ∑ z, shear Q z * f z = ∑ z : G × G, Q z * f (z.1 + z.2, z.2) := by
  let e : G × G ≃ G × G :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  exact Fintype.sum_equiv e _ _ (by intro p; simp [e, shear])

theorem shear_right (Q : G × G → ℝ) : right (shear Q) = right Q := by
  funext y
  simpa [right, shear, sub_eq_add_neg] using
    (Equiv.sum_comp (Equiv.addRight (-y)) (fun x => Q (x,y)))

theorem shear_total (Q : G × G → ℝ) : ∑ z, shear Q z = ∑ z, Q z := by
  simpa using shear_sum Q (fun _ => 1)

theorem Law.shear {Q : G × G → ℝ} (hQ : Law Q) : Law (Ternary.shear Q) where
  nonneg _ := hQ.nonneg _
  total := (shear_total Q).trans hQ.total

theorem Law.convolve {a b : G → ℝ} (ha : Law a) (hb : Law b) :
    Law (Ternary.convolve a b) := (ha.independent hb).shear.left

/-- Gibbs coupling proportional to a(x)b(y)c(x+y)^(q-1), with c=a*b. -/
def gibbs (q : ℝ) (a b : G → ℝ) (v : G × G) : ℝ :=
  a v.1 * b v.2 * convolve a b (v.1 + v.2) ^ (q - 1) / moment q (convolve a b)

section
variable {a b : G → ℝ}

/-- The marginal law of the sum is exactly the tilted convolution. -/
theorem gibbs_sum (ha : Law a) (hb : Law b) (hq : 1 < q) :
    left (shear (gibbs q a b)) = tilt q (convolve a b) := by
  funext z
  let c := convolve a b
  have hc := ha.convolve hb
  have hz : c z * c z ^ (q - 1) = c z ^ q := by
    rcases (hc.nonneg z).eq_or_lt with h | h
    · change 0 = c z at h
      rw [← h, zero_mul, Real.zero_rpow (by linarith : q ≠ 0)]
    · rw [Real.rpow_sub_one h.ne', mul_div_cancel₀ _ h.ne']
  simp only [left, shear, gibbs, tilt, sub_add_cancel, ← sum_div_const, ← sum_mul]
  exact congrArg (fun x => x / moment q c) hz

theorem gibbs_law (ha : Law a) (hb : Law b) (hq : 1 < q) :
    Law (gibbs q a b) where
  nonneg v := div_nonneg
    (mul_nonneg (mul_nonneg (ha.nonneg _) (hb.nonneg _))
      (rpow_nonneg ((ha.convolve hb).nonneg _) _)) (moment_pos (ha.convolve hb) q).le
  total := by
    rw [← shear_total, Fintype.sum_prod_type]
    change ∑ z, left (shear (gibbs q a b)) z = 1
    rw [gibbs_sum ha hb hq]
    exact ((ha.convolve hb).tilt q).total

private theorem gibbs_inputs (ha : Law a) (hb : Law b) (hq : 1 < q)
    (x y : G) (h : 0 < gibbs q a b (x,y)) :
    0 < a x ∧ 0 < b y ∧ 0 < convolve a b (x+y) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases (ha.nonneg x).eq_or_lt with z | z
    · simp [gibbs, ← z] at h
    exact z
  · rcases (hb.nonneg y).eq_or_lt with z | z
    · simp [gibbs, ← z] at h
    exact z
  · rcases ((ha.convolve hb).nonneg (x+y)).eq_or_lt with z | z
    · simp [gibbs, ← z, Real.zero_rpow (sub_pos.mpr hq).ne'] at h
    exact z

theorem gibbs_support (ha : Law a) (hb : Law b) (_hq : 1 < q) :
    Dominated (left (gibbs q a b)) (tilt q a) ∧ Dominated (right (gibbs q a b)) b := by
  constructor
  · intro x hx
    apply tilt_pos ha
    rcases (ha.nonneg x).eq_or_lt with ha' | ha'
    · simp [left, gibbs, ← ha'] at hx
    exact ha'
  · intro y hy
    rcases (hb.nonneg y).eq_or_lt with hb' | hb'
    · simp [right, gibbs, ← hb'] at hy
    exact hb'

end

section
variable {a b : G → ℝ}

private theorem gibbs_log_point (ha : Law a) (hb : Law b) (hq : 1 < q)
    (x y : G) (h : 0 < gibbs q a b (x,y)) :
    log (moment q a / moment q (convolve a b)) =
    (log (left (gibbs q a b) x) - log (tilt q a x)) +
    q * (log (right (gibbs q a b) y) - log (b y)) +
    (log (gibbs q a b (x,y)) -
      log (independent (left (gibbs q a b)) (right (gibbs q a b)) (x,y))) +
    (q-1) * (log (shear (gibbs q a b) (x+y,y)) -
      log (independent (left (shear (gibbs q a b))) (right (shear (gibbs q a b))) (x+y,y))) := by
  obtain ⟨hx,hy,hc⟩ := gibbs_inputs ha hb hq x y h
  have hQ := gibbs_law ha hb hq
  have hL := left_pos hQ h
  have hR := right_pos hQ h
  have hS := tilt_pos (ha.convolve hb) q hc
  have hW : log (gibbs q a b (x,y)) =
      log (a x) + log (b y) + (q-1) * log (convolve a b (x+y))
        - log (moment q (convolve a b)) := by
    change log (a x * b y * convolve a b (x+y) ^ (q-1) / moment q (convolve a b)) = _
    rw [Real.log_div (mul_pos (mul_pos hx hy) (rpow_pos_of_pos hc _)).ne'
      (moment_pos (ha.convolve hb) _).ne',
      Real.log_mul (mul_pos hx hy).ne' (rpow_pos_of_pos hc _).ne',
      Real.log_mul hx.ne' hy.ne', Real.log_rpow hc]
  rw [gibbs_sum ha hb hq, shear_right]
  simp only [independent, Real.log_mul hL.ne' hR.ne', Real.log_mul hS.ne' hR.ne',
    Real.log_div (moment_pos ha q).ne' (moment_pos (ha.convolve hb) q).ne',
    log_tilt ha q hx, log_tilt (ha.convolve hb) q hc, shear, add_sub_cancel_right, hW]
  ring

/-- Equation (6), in nats. The two KL terms are supported by gibbs_support.
The joint and sum variables may have arbitrary zeros. -/
theorem gibbs_identity (ha : Law a) (hb : Law b) (hq : 1 < q) :
    log (moment q a / moment q (convolve a b)) =
      kl (left (gibbs q a b)) (tilt q a) + q * kl (right (gibbs q a b)) b +
      mi (gibbs q a b) + (q-1) * mi (shear (gibbs q a b)) := by
  let J := gibbs q a b
  let L x := log (left J x) - log (tilt q a x)
  let R y := log (right J y) - log (b y)
  let I (P : G × G → ℝ) (z : G × G) :=
    log (P z) - log (independent (left P) (right P) z)
  let c := log (moment q a / moment q (convolve a b))
  have hJ : Law J := gibbs_law ha hb hq
  have hpt (z : G × G) :
      J z * c = J z * L z.1 + q * (J z * R z.2) + J z * I J z +
        (q-1) * (J z * I (shear J) (z.1+z.2,z.2)) := by
    rcases (hJ.nonneg z).eq_or_lt with hz | hz
    · simp only [← hz, zero_mul, mul_zero, zero_add]
    obtain ⟨x,y⟩ := z
    have hh : c = L x + q * R y + I J (x,y) + (q-1) * I (shear J) (x+y,y) :=
      gibbs_log_point ha hb hq x y hz
    rw [hh]
    dsimp only
    ring
  have hsum := Finset.sum_congr (s₁ := univ) rfl (fun z _ => hpt z)
  rw [← sum_mul, hJ.total, one_mul, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, ← mul_sum, ← mul_sum, sum_left J L, sum_right J R,
    ← shear_sum J (I (shear J))] at hsum
  exact hsum

/-- Equation (6) for arbitrary real base p > 1. Each term is measured in base p. -/
theorem gibbs_identity_base (ha : Law a) (hb : Law b) (hq : 1 < q)
    {p : ℝ} (hp : 1 < p) :
    log (moment q a / moment q (convolve a b)) / log p =
      kl (left (gibbs q a b)) (tilt q a) / log p +
      q * (kl (right (gibbs q a b)) b / log p) +
      mi (gibbs q a b) / log p + (q-1) * (mi (shear (gibbs q a b)) / log p) := by
  rw [gibbs_identity ha hb hq]
  have hl := (Real.log_pos hp).ne'
  field_simp

/-- The loss is nonnegative since all four terms have compatible supports. -/
theorem gibbs_nonneg (ha : Law a) (hb : Law b) (hq : 1 < q) :
    0 ≤ log (moment q a / moment q (convolve a b)) := by
  have hJ := gibbs_law ha hb hq
  obtain ⟨hl,hr⟩ := gibbs_support ha hb hq
  rw [gibbs_identity ha hb hq]
  exact add_nonneg (add_nonneg (add_nonneg (kl_bounds hJ.left (ha.tilt q) hl).1
    (mul_nonneg (by linarith) (kl_bounds hJ.right hb hr).1)) (mi_nonneg hJ))
    (mul_nonneg (by linarith) (mi_nonneg hJ.shear))

end

end Ternary
