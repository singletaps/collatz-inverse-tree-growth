module

public import Ternary.Flattening
public import Mathlib.Analysis.Subadditive

/-!
# Compatible measures and the flattening theorem

The conditional hypothesis (8) is imposed only at depth k+D. Compatibility
transfers it to the corresponding window inside every longer word.
-/

@[expose] public section

noncomputable section

namespace Ternary
open Finset Real Filter
open scoped Topology

variable {Ω α γ : Type*} [Fintype Ω] [Fintype α] [Fintype γ]
  [DecidableEq α] [DecidableEq γ]

omit [Fintype γ] in
theorem push_push (X : Ω → α) (f : α → γ) (a : Ω → ℝ) :
    push f (push X a) = push (f ∘ X) a := by
  funext y
  have h := push_sum X a (fun x => if f x = y then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  exact h

omit [Fintype α] in
theorem push_equiv (e : Ω ≃ α) (a : Ω → ℝ) (x : Ω) :
    push e a (e x) = a x := by
  classical
  simp [push, e.injective.eq_iff]

theorem moment_equiv (e : Ω ≃ α) (a : Ω → ℝ) (q : ℝ) :
    moment q (push e a) = moment q a := by
  unfold moment
  rw [← Equiv.sum_comp e (fun x => push e a x ^ q)]
  simp only [push_equiv]

namespace ModBlock

variable {p D k m : ℕ} [Fact p.Prime] {q : ℝ}

/-- All laws live on their actual finite rings. -/
abbrev Family (p : ℕ) := (m : ℕ) → ZMod (p^m) → ℝ

/-- Compatibility and the conditional power-sum hypothesis (8). -/
structure Tower (ν : Family p) (q : ℝ) : Prop where
  law : ∀ m, Law (ν m)
  compatible : ∀ {k m : ℕ}, k ≤ m → push (low k) (ν m) = ν k
  local_bound : ∀ k D : ℕ, ∀ s : ZMod (p^k), 0 < ν k s →
    moment q (cond (ν (k+D)) (low k) (block k D) s) ≤ moment q (ν D)

variable {ν : Family p}

/-- Splitting a residue into a past and a block is bijective. -/
def splitEquiv (p k D : ℕ) [Fact p.Prime] : ZMod (p^(k+D)) ≃ ZMod (p^k) × ZMod (p^D) :=
  Equiv.ofBijective (pair (low k) (block k D)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro x y h
      have he := (low_split k D x y).mpr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      simpa only [low_self] using he
    · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, pow_add])

theorem Tower.cond_restrict (T : Tower ν q) (hk : k+D ≤ m) :
    cond (ν m) (low k) (block k D) =
      cond (ν (k+D)) (low k) (block k D) := by
  have h : pair (low k) (block k D) ∘ (low (k+D) : ZMod (p^m) → _) =
      pair (low k) (block k D) := by
    funext x
    simp only [Function.comp_apply, pair, low, block, ZMod.val_natCast, pow_add,
      Nat.mod_mul_right_div_self, ZMod.natCast_mod, Prod.mk.injEq, and_true]
    rw [ZMod.natCast_eq_natCast_iff]
    exact Nat.mod_mul_right_mod _ _ _
  have he := congrArg (push (pair (low k) (block k D))) (T.compatible hk)
  rw [push_push, h] at he
  funext s x
  rw [cond, cond, he, T.compatible (show k ≤ m by omega), T.compatible (Nat.le_add_right k D)]

theorem Tower.regular (T : Tower ν q) {β : ℝ}
    (hD : log (moment q (ν D)) ≤ -β*D*log p) (m : ℕ) : Regular (ν m) D q β := by
  intro k hk s hs
  rw [T.cond_restrict hk]
  rw [T.compatible (show k ≤ m by omega)] at hs
  have hs' : 0 < push (low k) (ν (k+D)) s := by
    rw [T.compatible (Nat.le_add_right k D)]
    exact hs
  exact (Real.log_le_log (moment_pos ((T.law _).cond _ _ hs') q)
    (T.local_bound k D s hs)).trans hD

theorem Tower.submultiplicative (T : Tower ν q) (hq : 1 < q) (k D : ℕ) :
    moment q (ν (k+D)) ≤ moment q (ν k) * moment q (ν D) := by
  let P := low k (p := p) (m := k+D)
  let B := block k D (p := p) (m := k+D)
  let a := ν (k+D)
  have ha : Law a := T.law _
  have hp : push P a = ν k := T.compatible (Nat.le_add_right k D)
  have he : moment q (push (pair P B) a) = moment q a :=
    moment_equiv (splitEquiv p k D) a q
  change moment q a ≤ _
  rw [← he, moment, Fintype.sum_prod_type, moment, sum_mul]
  apply sum_le_sum
  intro s _
  have hj (x) : push (pair P B) a (s,x) = ν k s * cond a P B s x := by
    rw [← hp, cond_mul ha]
  rcases ((T.law k).nonneg s).eq_or_lt with hs | hs
  · simp [hj, ← hs, Real.zero_rpow (by linarith : q ≠ 0)]
  have hs' : 0 < push P a s := hp.symm ▸ hs
  have hw := ha.cond P B hs'
  simp only [hj, Real.mul_rpow hs.le (hw.nonneg _), ← mul_sum]
  exact mul_le_mul_of_nonneg_left (T.local_bound k D s hs) (rpow_nonneg hs.le _)

/-- The unnormalized logarithm to base p. -/
def logZ (ν : Family p) (q : ℝ) (m : ℕ) := log (moment q (ν m)) / log p

/-- Finite-depth exponent. The value at zero is immaterial. -/
def rate (ν : Family p) (q : ℝ) (m : ℕ) := -(logZ ν q m / m)

/-- Exponential rate in (8) and (9). -/
def sigma (ν : Family p) (q : ℝ) := sSup (rate ν q '' Set.Ici 1)

theorem Tower.subadditive (T : Tower ν q) (hq : 1 < q) : Subadditive (logZ ν q) := by
  intro k D
  have he := Real.log_le_log (moment_pos (T.law _) q) (T.submultiplicative hq k D)
  rw [Real.log_mul (moment_pos (T.law k) q).ne' (moment_pos (T.law D) q).ne'] at he
  unfold logZ
  rw [← add_div]
  exact div_le_div_of_nonneg_right he (log_prime_pos p).le

theorem Tower.uniform_lower (T : Tower ν q) (hq : 1 < q) (m : ℕ) :
    -(q-1)*m ≤ logZ ν q m := by
  have ha := T.law m
  have h := score_le ha ha (fun _ h => h) q
  have e := ent_le_card ha
  rw [ZMod.card, Nat.cast_pow, Real.log_pow] at e
  unfold logZ
  rw [le_div_iff₀ (log_prime_pos p)]
  unfold ent at h e
  linarith only [h, mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hq.le)]

theorem Tower.rate_upper (T : Tower ν q) (hq : 1 < q) (m : ℕ) :
    rate ν q m ≤ q-1 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h, rate, sub_nonneg.mpr hq.le]
  · rw [rate, neg_le, le_div_iff₀ (Nat.cast_pos.mpr h)]
    exact T.uniform_lower hq m

theorem Tower.bounded (T : Tower ν q) (hq : 1 < q) :
    BddBelow (Set.range fun n => logZ ν q n / n) := by
  refine ⟨-(q-1), ?_⟩
  rintro _ ⟨m,rfl⟩
  exact neg_le.mp (T.rate_upper hq m)

theorem Tower.sigma_le (T : Tower ν q) (hq : 1 < q) :
    sigma ν q ≤ q-1 := by
  apply csSup_le (Set.nonempty_Ici.image _)
  rintro _ ⟨m,_,rfl⟩
  exact T.rate_upper hq m

theorem Tower.sigma_eq (T : Tower ν q) (hq : 1 < q) :
    sigma ν q = -(T.subadditive hq).lim := by
  have hh := T.subadditive hq
  have hm (m : ℕ) (h : 1 ≤ m) : rate ν q m ≤ -hh.lim :=
    neg_le_neg (hh.lim_le_div (T.bounded hq) (by omega))
  refine IsLUB.csSup_eq ⟨?_,?_⟩ (Set.nonempty_Ici.image _)
  · rintro _ ⟨m,h,rfl⟩
    exact hm m h
  · intro b hb
    rw [neg_le, Subadditive.lim]
    apply le_csInf (Set.nonempty_Ici.image _)
    rintro _ ⟨m,h,rfl⟩
    exact neg_le.mp (hb (show rate ν q m ∈ rate ν q '' Set.Ici 1 from ⟨m,h,rfl⟩))

/-- Fekete's lemma identifies the supremum with the actual limit. -/
theorem Tower.convergence (T : Tower ν q) (hq : 1 < q) :
    Tendsto (rate ν q) atTop (𝓝 (sigma ν q)) := by
  rw [T.sigma_eq hq]
  exact ((T.subadditive hq).tendsto_lim (T.bounded hq)).neg

theorem Tower.global (T : Tower ν q) (hq : 1 < q) (m : ℕ) :
    -sigma ν q * m * log p ≤ log (moment q (ν m)) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have he := T.uniform_lower hq m
    rw [logZ, le_div_iff₀ (log_prime_pos p)] at he
    simpa only [hm, Nat.cast_zero, mul_zero, zero_mul] using he
  rw [T.sigma_eq hq, neg_neg]
  have he := (T.subadditive hq).lim_le_div (T.bounded hq) hm.ne'
  rwa [le_div_iff₀ (Nat.cast_pos.mpr hm), logZ, le_div_iff₀ (log_prime_pos p)] at he

/-- Theorem 3, equation (9). One exponent c and one starting depth work
for all noise distributions and all larger depths. -/
theorem Tower.flattening (T : Tower ν q) (hq : 1 < q)
    (hσ : sigma ν q < q-1) {ω : ℝ} (hω : 0 < ω) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ b : ZMod (p^m) → ℝ,
      Law b → (∀ y, b y ≤ (p : ℝ) ^ (-(ω*m))) →
      moment q (convolve (ν m) b) ≤ (p : ℝ) ^ (-(c*m)) * moment q (ν m) := by
  let d := (q-1-sigma ν q)/2
  let δ := ω/2
  let β := sigma ν q - ω*d/4
  have hd : 0 < d := half_pos (sub_pos.mpr hσ)
  have hδ : 0 < δ := half_pos hω
  have hβ : β < sigma ν q := sub_lt_self _ (by exact div_pos (mul_pos hω hd) (by norm_num))
  have hg : β+d < q-1 := by unfold d; linarith only [hβ, hσ]
  have hj : sigma ν q < β + (ω-δ)*d := by
    unfold β δ
    linarith only [mul_pos hω hd]
  obtain ⟨_,⟨D,hD,rfl⟩,hD'⟩ := exists_lt_of_lt_csSup
    (s := rate ν q '' Set.Ici 1) (Set.nonempty_Ici.image _) hβ
  have hD0 : 0 < D := hD
  have hc : log (moment q (ν D)) ≤ -β * D * log p := by
    rw [rate, lt_neg, div_lt_iff₀ (Nat.cast_pos.mpr hD0), logZ,
      div_lt_iff₀ (log_prime_pos p)] at hD'
    exact hD'.le
  obtain ⟨t,C⟩ := exists_control (p := p) hD0 hq hδ hd hg
  obtain ⟨c,hc',N,hu⟩ := C.uniform hj
  refine ⟨c, hc', N, ?_⟩
  exact fun m hm b hb => hu m hm _ b (T.law m) hb (T.regular hc m) (T.global hq m)

/-- The same constants work for all translations and multiplications by units. -/
theorem Tower.flattening_affine (T : Tower ν q) (hq : 1 < q)
    (hσ : sigma ν q < q-1) {ω : ℝ} (hω : 0 < ω) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (b : ZMod (p^m) → ℝ)
      (u : (ZMod (p^m))ˣ) (v : ZMod (p^m)),
      Law b → (∀ y, b y ≤ (p : ℝ) ^ (-(ω*m))) →
      moment q (convolve (fun x => ν m (u.val*x+v)) b) ≤
        (p : ℝ) ^ (-(c*m)) * moment q (ν m) := by
  obtain ⟨c,hc,N,h⟩ := T.flattening hq hσ hω
  refine ⟨c,hc,N,?_⟩
  intro m hm b u v hb hcap
  rw [affine_moment]
  exact h m hm _ ⟨fun _ => hb.nonneg _, (Equiv.sum_comp _ b).trans hb.total⟩
    (fun _ => hcap _)

end ModBlock

end Ternary
