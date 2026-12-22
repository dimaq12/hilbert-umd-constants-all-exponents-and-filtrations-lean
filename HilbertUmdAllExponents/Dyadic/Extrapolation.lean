import HilbertUmdAllExponents.Dyadic.UmdConstant
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Extrapolation from `L²` to `L^p` for dyadic martingale transforms

Let `N` be a seminorm and suppose that all transforms with multipliers in the unit disc are bounded
in `L²(N)` with constant `A`.  Then they are bounded in `L^p(N)`, with constant
`8 p (p / (p - 2))^{1/2} A` for `p > 2` and `√5 (p / (p - 1)) A` for `1 < p < 2`.
-/

open Finset MeasureTheory

namespace HilbertUmdAllExponents.Dyadic

/-! ### Doob's inequality for general exponents -/

/-- Hölder's inequality for averages. -/
theorem avg_holder_conj {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q) (F G : Cube n → ℝ)
    (hF : ∀ ω, 0 ≤ F ω) (hG : ∀ ω, 0 ≤ G ω) :
    avg (fun ω => F ω * G ω) ≤
      avg (fun ω => F ω ^ p) ^ (1 / p) * avg (fun ω => G ω ^ q) ^ (1 / q) := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq (fun ω _ => hF ω) (fun ω _ => hG ω)
  have hc0 : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
  simp only [avg, smul_eq_mul]
  set c := ((2 : ℝ) ^ n)⁻¹
  have h1 : 0 ≤ ∑ ω, F ω ^ p := sum_nonneg fun ω _ => Real.rpow_nonneg (hF ω) _
  have h2 : 0 ≤ ∑ ω, G ω ^ q := sum_nonneg fun ω _ => Real.rpow_nonneg (hG ω) _
  rw [Real.mul_rpow hc0.le h1, Real.mul_rpow hc0.le h2]
  have hcc : c ^ (1 / p) * c ^ (1 / q) = c := by
    rw [← Real.rpow_add hc0, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
  calc c * ∑ ω, F ω * G ω
      ≤ c * ((∑ ω, F ω ^ p) ^ (1 / p) * (∑ ω, G ω ^ q) ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left h hc0.le
    _ = c ^ (1 / p) * c ^ (1 / q) *
        ((∑ ω, F ω ^ p) ^ (1 / p) * (∑ ω, G ω ^ q) ^ (1 / q)) := by rw [hcc]
    _ = _ := by ring

theorem young_rpow {q a b : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q * (a ^ (q - 1) * b) ≤ (q - 1) * a ^ q + b ^ q := by
  have hpq : (q / (q - 1)).HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
  have h := Real.young_inequality_of_nonneg (Real.rpow_nonneg ha (q - 1)) hb hpq
  have hq1 : 0 < q - 1 := by linarith
  rw [← Real.rpow_mul ha, mul_div_cancel₀ _ hq1.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ q)
  refine h'.trans (le_of_eq ?_)
  field_simp

theorem avg_runMax_rpow_le {q : ℝ} (hq : 1 < q) : ∀ {n : ℕ} (g : Cube n → ℝ) (_ : ∀ ω, 0 ≤ g ω)
    {m : ℝ} (_ : 0 ≤ m),
    avg (fun ω => (q - 1) * runMax m g ω ^ q - q * (runMax m g ω ^ (q - 1) * g ω)) ≤
      (q - 1) * m ^ q - q * (m ^ (q - 1) * avg g)
  | 0, g, _, m, _ => by simp only [avg_eq_zero_dim, runMax]; exact le_rfl
  | n + 1, g, hg, m, hm => by
    have hb : ∀ b, avg (fun ω : Cube n => (q - 1) * runMax m g (Fin.cons b ω) ^ q -
        q * (runMax m g (Fin.cons b ω) ^ (q - 1) * g (Fin.cons b ω))) ≤
        (q - 1) * m ^ q - q * (m ^ (q - 1) * avg fun ω : Cube n => g (Fin.cons b ω)) := by
      intro b
      set w := avg fun ω : Cube n => g (Fin.cons b ω)
      have hw : 0 ≤ w := avg_nonneg fun ω => hg _
      have h := avg_runMax_rpow_le hq (fun ω : Cube n => g (Fin.cons b ω)) (fun ω => hg _)
        (m := max m w) (hm.trans (le_max_left _ _))
      simp only [runMax_cons]
      refine h.trans ?_
      change (q - 1) * max m w ^ q - q * (max m w ^ (q - 1) * w) ≤ _
      rcases le_total w m with hwm | hwm
      · rw [max_eq_left hwm]
      · rw [max_eq_right hwm]
        have e : w ^ (q - 1) * w = w ^ q := by
          rw [← Real.rpow_add_one' hw (by linarith)]; congr 1; ring
        have y := young_rpow hq hm hw
        rw [e]
        have hww : (q - 1) * w ^ q - q * w ^ q = -w ^ q := by ring
        linarith
    have h1 := hb true
    have h2 := hb false
    rw [avg_succ, avg_succ g, smul_eq_mul, smul_eq_mul]
    linarith

theorem maxFun_nonneg {n : ℕ} {g : Cube n → ℝ} (hg : ∀ ω, 0 ≤ g ω) (ω : Cube n) :
    0 ≤ maxFun g ω := (hg ω).trans (le_maxFun g ω)

/-- `E (g*)^q ≤ (q/(q-1)) E (g*)^{q-1} g`. -/
theorem avg_maxFun_rpow_le {q : ℝ} (hq : 1 < q) {n : ℕ} (g : Cube n → ℝ) (hg : ∀ ω, 0 ≤ g ω) :
    (q - 1) * avg (fun ω => maxFun g ω ^ q) ≤ q * avg fun ω => maxFun g ω ^ (q - 1) * g ω := by
  have h0 : 0 ≤ avg g := avg_nonneg hg
  have h := avg_runMax_rpow_le hq g hg h0
  simp only [runMax_avg] at h
  rw [avg_sub, avg_const_mul, avg_const_mul, ← Real.rpow_add_one' h0 (by linarith),
    sub_add_cancel] at h
  have : 0 ≤ avg g ^ q := Real.rpow_nonneg h0 _
  linarith

/-- If `x ≤ c x^{1/q'} y` then `x^{1/q} ≤ c y`. -/
theorem rpow_cancel {q r x c : ℝ} (hqr : q.HolderConjugate r) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (h : x ≤ x ^ (1 / r) * c) : x ^ (1 / q) ≤ c := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow (one_div_ne_zero hqr.ne_zero)]; exact hc
  · have h1 : 0 < x ^ (1 / r) := Real.rpow_pos_of_pos h0 _
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h) h1
    rw [← Real.rpow_add h0, one_div, one_div, add_comm, hqr.inv_add_inv_eq_one, Real.rpow_one]

/-- **Doob's inequality** in `L^q`, `q > 1`, for non-negative functions on the cube. -/
theorem doob_rpow {q : ℝ} (hq : 1 < q) {n : ℕ} (g : Cube n → ℝ) (hg : ∀ ω, 0 ≤ g ω) :
    avg (fun ω => maxFun g ω ^ q) ^ (1 / q) ≤ q / (q - 1) * avg (fun ω => g ω ^ q) ^ (1 / q) := by
  have hq1 : 0 < q - 1 := by linarith
  have hqr : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
  have hM := maxFun_nonneg hg
  have h1 := avg_maxFun_rpow_le hq g hg
  have h2 := avg_holder_conj hqr.symm (fun ω => maxFun g ω ^ (q - 1)) g
    (fun ω => Real.rpow_nonneg (hM ω) _) hg
  have e : ∀ ω, (maxFun g ω ^ (q - 1)) ^ (q / (q - 1)) = maxFun g ω ^ q := fun ω => by
    rw [← Real.rpow_mul (hM ω), mul_div_cancel₀ _ hq1.ne']
  simp only [e] at h2
  set X := avg fun ω => maxFun g ω ^ q
  set Y := avg fun ω => g ω ^ q
  have hX : 0 ≤ X := avg_nonneg fun ω => Real.rpow_nonneg (hM ω) _
  have hY : 0 ≤ Y := avg_nonneg fun ω => Real.rpow_nonneg (hg ω) _
  refine rpow_cancel hqr hX (mul_nonneg (div_nonneg (by linarith) hq1.le)
    (Real.rpow_nonneg hY _)) ?_
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ q)
  have h4 : X ≤ (q * (X ^ (1 / (q / (q - 1))) * Y ^ (1 / q))) / (q - 1) := by
    rw [le_div_iff₀ hq1]; linarith
  refine h4.trans (le_of_eq ?_)
  ring

/-! ### Estimates by the oscillation -/

/-- **Weighted estimate by the oscillation.**  If `s` dominates all mean oscillations of `y` and `M`
dominates all conditional averages of the weight `w`, then
`E N(y - a) w ≤ 2 L E N(y - a) + 4 E s (max (L, 2M) - L)` for `L ≥ E w`. -/
theorem weighted_oscillation {V : Type*} [AddCommGroup V] [Module ℝ V] {N : V → ℝ}
    (N0 : ∀ x, 0 ≤ N x) (Nadd : ∀ x y, N (x + y) ≤ N x + N y)
    (Navg : ∀ {n : ℕ} (f : Cube n → V), N (avg f) ≤ avg fun ω => N (f ω)) : ∀ {n : ℕ} (y : Cube n → V) (w s M : Cube n → ℝ)
    (_ : ∀ ω, 0 ≤ w ω) (_ : ∀ ω, 0 ≤ s ω)
    (_ : ∀ k ≤ n, ∀ ω, condAvg k (fun η => N (y η - condAvg k y ω)) ω ≤ s ω)
    (_ : ∀ k ≤ n, ∀ ω, condAvg k w ω ≤ M ω) (a : V) (L : ℝ) (_ : avg w ≤ L),
    avg (fun ω => N (y ω - a) * w ω) ≤
      2 * L * avg (fun ω => N (y ω - a)) + 4 * avg fun ω => s ω * (max L (2 * M ω) - L)
  | 0, y, w, s, M, hw, hs, _, _, a, L, hL => by
    simp only [avg_eq_zero_dim] at hL ⊢
    have h1 := mul_le_mul_of_nonneg_left hL (N0 (y default - a))
    have h2 := mul_nonneg (hs default) (sub_nonneg.2 (le_max_left L (2 * M default)))
    have h3 : 0 ≤ L * N (y default - a) :=
      mul_nonneg ((hw _).trans hL) (N0 _)
    linarith
  | n + 1, y, w, s, M, hw, hs, hy, hM, a, L, hL => by
    have hL2 := hL
    rw [avg_succ, smul_eq_mul] at hL2
    have w0 : ∀ b, 0 ≤ avg fun ω : Cube n => w (Fin.cons b ω) := fun b => avg_nonneg fun ω => hw _
    have hb : ∀ b, avg (fun ω : Cube n => N (y (Fin.cons b ω) - a) * w (Fin.cons b ω)) ≤
        2 * L * avg (fun ω : Cube n => N (y (Fin.cons b ω) - a)) +
          4 * avg fun ω : Cube n => s (Fin.cons b ω) * (max L (2 * M (Fin.cons b ω)) - L) := by
      intro b
      have hy' : ∀ k ≤ n, ∀ ω, condAvg k (fun η => N (y (Fin.cons b η) -
          condAvg k (fun η => y (Fin.cons b η)) ω)) ω ≤ s (Fin.cons b ω) := by
        intro k hk ω
        have h := hy (k + 1) (by omega) (Fin.cons b ω)
        rw [condAvg_succ, condAvg_succ] at h
        exact h
      have hM' : ∀ k ≤ n, ∀ ω, condAvg k (fun η => w (Fin.cons b η)) ω ≤ M (Fin.cons b ω) := by
        intro k hk ω
        have h := hM (k + 1) (by omega) (Fin.cons b ω)
        rwa [condAvg_succ] at h
      have ih := weighted_oscillation N0 Nadd Navg (fun ω : Cube n => y (Fin.cons b ω))
        (fun ω => w (Fin.cons b ω)) (fun ω => s (Fin.cons b ω)) (fun ω => M (Fin.cons b ω))
        (fun ω => hw _) (fun ω => hs _) hy' hM'
      set wb := avg fun ω : Cube n => w (Fin.cons b ω) with hwb
      rcases le_or_gt wb L with hle | hgt
      · exact ih a L hle
      set yb := avg fun ω : Cube n => y (Fin.cons b ω) with hyb
      have h1 := ih yb (2 * wb) (by linarith [w0 b])
      have h2 : ∀ ω : Cube n, avg (fun η : Cube n => N (y (Fin.cons b η) - yb)) ≤
          s (Fin.cons b ω) := by
        intro ω
        have h := hy' 0 (Nat.zero_le _) ω
        rwa [condAvg_zero, condAvg_zero] at h
      have h3 : avg (fun η : Cube n => N (y (Fin.cons b η) - yb)) ≤
          avg fun ω : Cube n => s (Fin.cons b ω) := by
        have := avg_mono h2; rwa [avg_const] at this
      have h4 : ∀ ω : Cube n, wb ≤ M (Fin.cons b ω) := by
        intro ω
        have h := hM' 0 (Nat.zero_le _) ω
        rwa [condAvg_zero] at h
      have h5 : N (yb - a) ≤ avg fun ω : Cube n => N (y (Fin.cons b ω) - a) := by
        have h := Navg fun ω : Cube n => y (Fin.cons b ω) - a
        rwa [avg_vsub, avg_const] at h
      have h6 : wb ≤ 2 * L := by
        have : wb ≤ (avg fun ω : Cube n => w (Fin.cons true ω)) +
            avg fun ω : Cube n => w (Fin.cons false ω) := by
          cases b
          · linarith [w0 true]
          · linarith [w0 false]
        linarith
      have h7 : avg (fun ω : Cube n => N (y (Fin.cons b ω) - a) * w (Fin.cons b ω)) ≤
          avg (fun ω : Cube n => N (y (Fin.cons b ω) - yb) * w (Fin.cons b ω)) + N (yb - a) * wb := by
        rw [hwb, ← avg_const_mul, ← avg_add]
        refine avg_mono fun ω => ?_
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hw _)
        have := Nadd (y (Fin.cons b ω) - yb) (yb - a)
        rwa [sub_add_sub_cancel] at this
      have h8 : avg (fun ω : Cube n => s (Fin.cons b ω) *
          (max (2 * wb) (2 * M (Fin.cons b ω)) - 2 * wb)) + wb * avg (fun ω : Cube n =>
            s (Fin.cons b ω)) ≤
          avg fun ω : Cube n => s (Fin.cons b ω) * (max L (2 * M (Fin.cons b ω)) - L) := by
        rw [← avg_const_mul wb fun ω : Cube n => s (Fin.cons b ω), ← avg_add]
        refine avg_mono fun ω => ?_
        have i1 : max (2 * wb) (2 * M (Fin.cons b ω)) = 2 * M (Fin.cons b ω) :=
          max_eq_right (by linarith [h4 ω])
        have i2 : 2 * M (Fin.cons b ω) ≤ max L (2 * M (Fin.cons b ω)) := le_max_right _ _
        rw [i1]
        have i3 := mul_le_mul_of_nonneg_left (show 2 * M (Fin.cons b ω) - 2 * wb + wb ≤
          max L (2 * M (Fin.cons b ω)) - L by linarith) (hs (Fin.cons b ω))
        linarith
      have h9 := mul_le_mul_of_nonneg_left h3 (w0 b)
      have n0 : 0 ≤ avg fun ω : Cube n => N (y (Fin.cons b ω) - a) :=
        avg_nonneg fun ω => N0 _
      have h10 : N (yb - a) * wb ≤ 2 * L * avg fun ω : Cube n => N (y (Fin.cons b ω) - a) := by
        calc N (yb - a) * wb ≤ (avg fun ω : Cube n => N (y (Fin.cons b ω) - a)) * wb :=
              mul_le_mul_of_nonneg_right h5 (w0 b)
          _ ≤ (avg fun ω : Cube n => N (y (Fin.cons b ω) - a)) * (2 * L) :=
              mul_le_mul_of_nonneg_left h6 n0
          _ = _ := by ring
      linarith
    have h1 := hb true
    have h2 := hb false
    rw [avg_succ, avg_succ fun ω => N (y ω - a),
      avg_succ fun ω => s ω * (max L (2 * M ω) - L), smul_eq_mul, smul_eq_mul, smul_eq_mul]
    linarith

/-- **Estimate by the oscillation in `L^q`.** -/
theorem avg_rpow_of_oscillation {V : Type*} [AddCommGroup V] [Module ℝ V] {N : V → ℝ}
    (N0 : ∀ x, 0 ≤ N x) (Nadd : ∀ x y, N (x + y) ≤ N x + N y)
    (Navg : ∀ {n : ℕ} (f : Cube n → V), N (avg f) ≤ avg fun ω => N (f ω)) {p : ℝ} (hp : 1 < p) {n : ℕ}
    (y : Cube n → V) (s : Cube n → ℝ) (hy0 : avg y = 0) (hs0 : ∀ ω, 0 ≤ s ω)
    (osc : ∀ k ≤ n, ∀ ω, condAvg k (fun η => N (y η - condAvg k y ω)) ω ≤ s ω) :
    avg (fun ω => N (y ω) ^ p) ^ (1 / p) ≤ 8 * p * avg (fun ω => s ω ^ p) ^ (1 / p) := by
  have hp1 : 0 < p - 1 := by linarith
  set w : Cube n → ℝ := fun ω => N (y ω) ^ (p - 1) with hw
  have ny : ∀ ω, 0 ≤ N (y ω) := fun ω => N0 _
  have hw0 : ∀ ω, 0 ≤ w ω := fun ω => Real.rpow_nonneg (ny ω) _
  have cm : ∀ (g : Cube n → ℝ) (k : ℕ), k ≤ n → ∀ ω, condAvg k g ω ≤ maxFun g ω := by
    intro g k hk ω
    have := condAvg_le_runMax g le_rfl ω k hk
    rwa [runMax_avg] at this
  have hM0 := maxFun_nonneg hw0
  -- the weighted estimate
  have h1 : avg (fun ω => N (y ω) ^ p) ≤ 8 * avg fun ω => s ω * maxFun w ω := by
    have h2 := weighted_oscillation N0 Nadd Navg y w s (maxFun w) hw0 hs0 osc (cm w) 0 (avg w) le_rfl
    simp only [sub_zero] at h2
    have e : ∀ ω, N (y ω) * w ω = N (y ω) ^ p := fun ω => by
      rw [hw, mul_comm, ← Real.rpow_add_one' (ny ω) (by linarith), sub_add_cancel]
    simp only [e] at h2
    have h3 : avg (fun ω => N (y ω)) ≤ avg s := by
      have h4 : ∀ ω, avg (fun η => N (y η)) ≤ s ω := by
        intro ω
        have := osc 0 (Nat.zero_le _) ω
        rw [condAvg_zero, condAvg_zero, hy0] at this
        simpa only [sub_zero] using this
      have := avg_mono h4; rwa [avg_const] at this
    have hL : 0 ≤ avg w := avg_nonneg hw0
    have h5 := mul_le_mul_of_nonneg_left h3 hL
    have h6 : avg (fun ω => s ω * (max (avg w) (2 * maxFun w ω) - avg w)) + avg w * avg s ≤
        2 * avg fun ω => s ω * maxFun w ω := by
      rw [← avg_const_mul, ← avg_const_mul, ← avg_add]
      refine avg_mono fun ω => ?_
      have i1 : avg w ≤ maxFun w ω := by
        have := cm w 0 (Nat.zero_le _) ω; rwa [condAvg_zero] at this
      rw [max_eq_right (by linarith [hM0 ω])]
      linarith
    have h7 : 0 ≤ avg w * avg s := mul_nonneg hL (avg_nonneg hs0)
    linarith
  -- Hölder and Doob
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent (by linarith)
  have hq : 1 < p / (p - 1) := hpq.symm.lt
  have h2 := avg_holder_conj hpq s (maxFun w) hs0 hM0
  have h3 := doob_rpow hq w hw0
  have e1 : p / (p - 1) / (p / (p - 1) - 1) = p := by field_simp; ring
  have e2 : ∀ ω, w ω ^ (p / (p - 1)) = N (y ω) ^ p := fun ω => by
    rw [hw, ← Real.rpow_mul (ny ω), mul_div_cancel₀ _ hp1.ne']
  rw [e1] at h3
  simp only [e2] at h3
  set X := avg fun ω => N (y ω) ^ p
  have hX : 0 ≤ X := avg_nonneg fun ω => Real.rpow_nonneg (ny ω) _
  have hS : 0 ≤ avg (fun ω => s ω ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (avg_nonneg fun ω => Real.rpow_nonneg (hs0 ω) _) _
  refine rpow_cancel hpq hX (by positivity) ?_
  have h5 := mul_le_mul_of_nonneg_left h3 hS
  refine (h1.trans (mul_le_mul_of_nonneg_left (h2.trans h5) (by norm_num))).trans (le_of_eq ?_)
  ring

section seminorm
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  (N : Seminorm ℂ V)

theorem semi_avg_le {n : ℕ} (f : Cube n → V) : N (avg f) ≤ avg fun ω => N (f ω) := by
  have h : ∀ s : Finset (Cube n), N (∑ ω ∈ s, f ω) ≤ ∑ ω ∈ s, N (f ω) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact (map_add_le_add N _ _).trans (add_le_add le_rfl ih)
  have e : avg f = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) • ∑ ω, f ω := by
    rw [avg, RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl
  rw [e, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), avg, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h univ) (by positivity)

/-- The hypothesis of the extrapolation: all transforms are bounded in `L²(N)` by `A`. -/
def TransL2 (A : ℝ) : Prop :=
  ∀ (m : ℕ) (lam : ℕ → ℂ), (∀ k, ‖lam k‖ ≤ 1) → ∀ f : Cube m → V,
    avg (fun ω => N (trans lam f ω) ^ 2) ≤ A ^ 2 * avg fun ω => N (f ω) ^ 2

/-! ### Exponents above two -/

omit [Module ℂ V] [IsScalarTower ℝ ℂ V] in
theorem avg_sq_le {n : ℕ} (g : Cube n → ℝ) : avg g ^ 2 ≤ avg fun ω => g ω ^ 2 := by
  have h := avg_nonneg (f := fun ω => (g ω - avg g) ^ 2) fun ω => sq_nonneg _
  have e : (fun ω => (g ω - avg g) ^ 2) = fun ω => g ω ^ 2 + (-2 * avg g * g ω + avg g ^ 2) := by
    funext ω; ring
  rw [e, avg_add, avg_add, avg_const_mul, avg_const] at h
  linarith

omit [IsScalarTower ℝ ℂ V] in
/-- The mean oscillation of a transform is controlled by averages of `N(f)²`. -/
theorem oscillation_trans_le {A : ℝ} (hA : 0 ≤ A) (h : TransL2 N A) : ∀ {n : ℕ} {lam : ℕ → ℂ}
    (_ : ∀ k, ‖lam k‖ ≤ 1) (f : Cube n → V) (k : ℕ) (_ : k ≤ n) (ω : Cube n),
    condAvg k (fun η => N (trans lam f η - condAvg k (trans lam f) ω)) ω ≤
      A * Real.sqrt (condAvg k (fun η => N (f η) ^ 2) ω)
  | n, lam, hl, f, 0, _, ω => by
    rw [condAvg_zero, condAvg_zero, condAvg_zero, avg_trans]
    simp only [sub_zero]
    have h0 : 0 ≤ avg fun η => N (trans lam f η) := avg_nonneg fun η => apply_nonneg N _
    rw [← Real.sqrt_sq hA, ← Real.sqrt_mul (sq_nonneg A)]
    refine Real.le_sqrt_of_sq_le ((avg_sq_le _).trans (h n lam hl f))
  | 0, _, _, _, k + 1, hk, _ => absurd hk (by omega)
  | n + 1, lam, hl, f, k + 1, hk, ω => by
    obtain ⟨b, ω, rfl⟩ : ∃ b ω', ω = Fin.cons b ω' := ⟨ω 0, Fin.tail ω, by simp⟩
    rw [condAvg_succ, condAvg_succ, condAvg_succ]
    simp only [trans_cons]
    rw [condAvg_const_add]
    simp only [add_sub_add_left_eq_sub]
    exact oscillation_trans_le hA h (fun k => hl (k + 1)) (fun η => f (Fin.cons b η)) k
      (by omega) ω

/-- **Extrapolation above two.** -/
theorem trans_Lp_of_two_lt {A : ℝ} (hA : 0 ≤ A) (h : TransL2 N A) {p : ℝ} (hp : 2 < p) {n : ℕ}
    {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1) (f : Cube n → V) :
    avg (fun ω => N (trans lam f ω) ^ p) ^ (1 / p) ≤
      8 * p * Real.sqrt (p / (p - 2)) * A * avg (fun ω => N (f ω) ^ p) ^ (1 / p) := by
  have hp2 : 0 < p - 2 := by linarith
  set y := trans lam f with hy
  set F2 : Cube n → ℝ := fun ω => N (f ω) ^ 2 with hF2
  set s : Cube n → ℝ := fun ω => A * Real.sqrt (maxFun F2 ω) with hs
  have hF0 : ∀ ω, 0 ≤ F2 ω := fun ω => sq_nonneg _
  have hs0 : ∀ ω, 0 ≤ s ω := fun ω => mul_nonneg hA (Real.sqrt_nonneg _)
  have osc : ∀ k ≤ n, ∀ ω, condAvg k (fun η => N (y η - condAvg k y ω)) ω ≤ s ω := by
    intro k hk ω
    refine (oscillation_trans_le N hA h hl f k hk ω).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hA
    have := condAvg_le_runMax F2 le_rfl ω k hk
    rwa [runMax_avg] at this
  have h1 := avg_rpow_of_oscillation (N := N) (fun x => apply_nonneg N x) (map_add_le_add N)
    (fun f => semi_avg_le N f) (by linarith : 1 < p) y s (avg_trans lam f) hs0 osc
  have h4 : avg (fun ω => s ω ^ p) ^ (1 / p) ≤
      A * Real.sqrt (p / (p - 2)) * avg (fun ω => N (f ω) ^ p) ^ (1 / p) := by
    have hq2 : 1 < p / 2 := by linarith
    have d := doob_rpow hq2 F2 hF0
    have e3 : p / 2 / (p / 2 - 1) = p / (p - 2) := by field_simp
    have e4 : ∀ ω, F2 ω ^ (p / 2) = N (f ω) ^ p := fun ω => by
      change (N (f ω) ^ 2) ^ (p / 2) = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul (apply_nonneg N _)]; congr 1; push_cast; ring
    have e5 : ∀ ω, s ω ^ p = A ^ p * maxFun F2 ω ^ (p / 2) := fun ω => by
      change (A * Real.sqrt (maxFun F2 ω)) ^ p = _
      rw [Real.mul_rpow hA (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (maxFun_nonneg hF0 ω)]
      congr 2; ring
    simp only [e4] at d
    rw [e3] at d
    simp only [e5]
    set X := avg fun ω => maxFun F2 ω ^ (p / 2)
    set Y := avg fun ω => N (f ω) ^ p
    have hX : 0 ≤ X := avg_nonneg fun ω => Real.rpow_nonneg (maxFun_nonneg hF0 ω) _
    have hY : 0 ≤ Y := avg_nonneg fun ω => Real.rpow_nonneg (apply_nonneg N _) _
    rw [avg_const_mul, Real.mul_rpow (Real.rpow_nonneg hA _) hX, ← Real.rpow_mul hA,
      mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA
    have d2 := Real.rpow_le_rpow (Real.rpow_nonneg hX _) d (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hY _), ← Real.rpow_mul hX,
      ← Real.rpow_mul hY, ← Real.sqrt_eq_rpow] at d2
    have e6 : 1 / (p / 2) * (1 / 2) = 1 / p := by field_simp
    rwa [e6] at d2
  refine h1.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_))
  ring

/-! ### Exponents below two -/

/-- The martingale of `f` stopped when the average of `N(f)` exceeds the level `t`. -/
noncomputable def stopped (t : ℝ) : ∀ {n : ℕ}, (Cube n → V) → Cube n → V
  | 0, f, ω => f ω
  | _ + 1, f, ω => if t < avg (fun η => N (f η)) then avg f else
      stopped t (fun η => f (Fin.cons (ω 0) η)) (Fin.tail ω)

omit [IsScalarTower ℝ ℂ V] in
theorem stopped_cons {t : ℝ} {n : ℕ} {f : Cube (n + 1) → V} (h : avg (fun η => N (f η)) ≤ t)
    (b : Bool) (ω : Cube n) :
    stopped N t f (Fin.cons b ω) = stopped N t (fun η => f (Fin.cons b η)) ω := by
  rw [stopped, ite_eq_right (not_lt.2 h)]; rfl

omit [IsScalarTower ℝ ℂ V] in
theorem avg_stopped (t : ℝ) : ∀ {n : ℕ} (f : Cube n → V), avg (stopped N t f) = avg f
  | 0, f => rfl
  | n + 1, f => by
    rcases lt_or_ge t (avg fun η => N (f η)) with h | h
    · rw [show stopped N t f = fun _ => avg f from funext fun ω => ite_eq_left h, avg_const]
    · rw [avg_succ, avg_succ f]
      simp only [stopped_cons N h]
      rw [show ∀ b, avg (fun ω => stopped N t (fun η => f (Fin.cons b η)) ω) =
        avg fun η => f (Fin.cons b η) from fun b => avg_stopped t _,
        show ∀ b, avg (fun ω => stopped N t (fun η => f (Fin.cons b η)) ω) =
        avg fun η => f (Fin.cons b η) from fun b => avg_stopped t _]

theorem maxFun_cons {n : ℕ} {g : Cube (n + 1) → ℝ} (b : Bool) (ω : Cube n) :
    maxFun g (Fin.cons b ω) = max (avg g) (maxFun (fun η => g (Fin.cons b η)) ω) := by
  have h : ∀ {n : ℕ} (g : Cube n → ℝ) (m m' : ℝ) (ω : Cube n),
      runMax (max m m') g ω = max m (runMax m' g ω) := by
    intro n
    induction n with
    | zero => intro g m m' ω; rfl
    | succ n ih => intro g m m' ω; simp only [runMax]; rw [max_assoc, ih]
  rw [← runMax_avg, runMax_cons, h, runMax_avg]

omit [IsScalarTower ℝ ℂ V] in
theorem trans_stopped (t : ℝ) : ∀ {n : ℕ} (lam : ℕ → ℂ) (f : Cube n → V) (ω : Cube n),
    maxFun (fun η => N (f η)) ω ≤ t → trans lam (stopped N t f) ω = trans lam f ω
  | 0, _, _, _, _ => by simp [trans]
  | n + 1, lam, f, ω, h => by
    obtain ⟨b, ω, rfl⟩ : ∃ b ω', ω = Fin.cons b ω' := ⟨ω 0, Fin.tail ω, by simp⟩
    rw [maxFun_cons] at h
    have h0 : avg (fun η => N (f η)) ≤ t := (le_max_left _ _).trans h
    rw [trans_cons, trans_cons, avg_stopped]
    simp only [stopped_cons N h0]
    rw [show avg (fun η => stopped N t (fun η => f (Fin.cons b η)) η) =
      avg fun η => f (Fin.cons b η) from avg_stopped N t _]
    congr 1
    exact trans_stopped t (fun k => lam (k + 1)) (fun η => f (Fin.cons b η)) ω
      ((le_max_right _ _).trans h)

theorem semi_stopped_le (t : ℝ) (ht : 0 ≤ t) : ∀ {n : ℕ} (f : Cube n → V)
    (_ : avg (fun η => N (f η)) ≤ 2 * t) (ω : Cube n),
    N (stopped N t f ω) ≤ if maxFun (fun η => N (f η)) ω ≤ t then maxFun (fun η => N (f η)) ω
      else 2 * t
  | 0, f, h, ω => by
    have h1 := le_maxFun (fun η => N (f η)) ω
    rw [avg_zero_dim _ ω] at h
    split_ifs
    · exact h1
    · exact h
  | n + 1, f, h, ω => by
    obtain ⟨b, ω, rfl⟩ : ∃ b ω', ω = Fin.cons b ω' := ⟨ω 0, Fin.tail ω, by simp⟩
    rw [maxFun_cons]
    rcases lt_or_ge t (avg fun η => N (f η)) with h0 | h0
    · rw [show stopped N t f (Fin.cons b ω) = avg f from ite_eq_left h0,
        ite_eq_right (not_le.2 (h0.trans_le (le_max_left _ _)))]
      exact (semi_avg_le N f).trans h
    · rw [stopped_cons N h0]
      have hb : avg (fun η : Cube n => N (f (Fin.cons b η))) ≤ 2 * t := by
        have a : ∀ b, 0 ≤ avg fun η : Cube n => N (f (Fin.cons b η)) := fun b =>
          avg_nonneg fun η => apply_nonneg N _
        rw [avg_succ, smul_eq_mul] at h0
        cases b
        · linarith [a true]
        · linarith [a false]
      have ih := semi_stopped_le t ht (fun η => f (Fin.cons b η)) hb ω
      split_ifs at ih with h1
      · rw [ite_eq_left (max_le h0 h1)]
        exact ih.trans (le_max_right _ _)
      · rw [ite_eq_right fun h2 => h1 ((le_max_right _ _).trans h2)]
        exact ih

/-- The basic estimate on the set where the maximal function is at most `t`. -/
theorem good_part_le {A : ℝ} (h : TransL2 N A) {n : ℕ} {lam : ℕ → ℂ}
    (hl : ∀ k, ‖lam k‖ ≤ 1) (f : Cube n → V) {t : ℝ} (ht : 0 < t) :
    avg (fun ω => if maxFun (fun η => N (f η)) ω ≤ t then N (trans lam f ω) ^ 2 else 0) ≤
      A ^ 2 * avg fun ω => if maxFun (fun η => N (f η)) ω ≤ t then
        maxFun (fun η => N (f η)) ω ^ 2 else 4 * t ^ 2 := by
  have m0 := maxFun_nonneg (g := fun η => N (f η)) fun η => apply_nonneg N _
  rcases le_or_gt (avg fun η => N (f η)) (2 * t) with h0 | h0
  · refine (avg_mono fun ω => ?_).trans ((h n lam hl (stopped N t f)).trans
      (mul_le_mul_of_nonneg_left (avg_mono fun ω => ?_) (sq_nonneg A)))
    · split_ifs with h1
      · rw [trans_stopped N t lam f ω h1]
      · exact sq_nonneg _
    · have h2 := semi_stopped_le N t ht.le f h0 ω
      split_ifs at h2 ⊢
      · exact pow_le_pow_left₀ (apply_nonneg N _) h2 2
      · refine (pow_le_pow_left₀ (apply_nonneg N _) h2 2).trans (le_of_eq (by ring))
  · have h1 : ∀ ω, ¬ maxFun (fun η => N (f η)) ω ≤ t := by
      intro ω h2
      have h3 := condAvg_le_runMax (fun η => N (f η)) le_rfl ω 0 (Nat.zero_le _)
      rw [runMax_avg, condAvg_zero] at h3
      linarith
    simp only [h1, ite_false]
    rw [avg_const, avg_const]
    positivity

omit [Module ℂ V] [IsScalarTower ℝ ℂ V] in
theorem layer_integral {p c : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hc : 0 < c) (u v : ℝ) :
    IntegrableOn (fun t : ℝ => (if c ≤ t then u else v * t ^ 2) * t ^ (p - 3)) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), (if c ≤ t then u else v * t ^ 2) * t ^ (p - 3) =
      u * (c ^ (p - 2) / (2 - p)) + v * (c ^ p / p) := by
  have e1 : Set.EqOn (fun t : ℝ => (if c ≤ t then u else v * t ^ 2) * t ^ (p - 3))
      (fun t => u * t ^ (p - 3)) (Set.Ioi c) := fun t ht => by
    simp only [ite_eq_left (le_of_lt (Set.mem_Ioi.1 ht))]
  have e2 : Set.EqOn (fun t : ℝ => (if c ≤ t then u else v * t ^ 2) * t ^ (p - 3))
      (fun t => v * t ^ (p - 1)) (Set.Ioo 0 c) := fun t ht => by
    simp only [ite_eq_right (not_le.2 ht.2)]
    rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add ht.1]
    congr 2; push_cast; ring
  have i1 : IntegrableOn (fun t : ℝ => u * t ^ (p - 3)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hc).const_mul u
  have i2 : IntegrableOn (fun t : ℝ => v * t ^ (p - 1)) (Set.Ioc 0 c) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c)
      (by linarith : -1 < p - 1)).const_mul v
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).1 this
  have j1 := i1.congr_fun e1.symm measurableSet_Ioi
  have j2 : IntegrableOn (fun t : ℝ => (if c ≤ t then u else v * t ^ 2) * t ^ (p - 3))
      (Set.Ioc 0 c) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo] at i2 ⊢
    exact i2.congr_fun e2.symm measurableSet_Ioo
  have hU : Set.Ioc 0 c ∪ Set.Ioi c = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hc.le
  refine ⟨hU ▸ j2.union j1, ?_⟩
  rw [← hU, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi j2 j1,
    setIntegral_congr_fun measurableSet_Ioi e1, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo e2, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hc.le, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hc]
  rw [show p - 1 + 1 = p by ring, show p - 3 + 1 = p - 2 by ring, Real.zero_rpow (by linarith)]
  have : (2 - p) ≠ 0 := by linarith
  have : (p - 2) ≠ 0 := by linarith
  rw [show c ^ (p - 2) / (2 - p) = -c ^ (p - 2) / (p - 2) by rw [neg_div, ← div_neg, neg_sub]]
  ring

/-- The weighted `L²` estimate behind the extrapolation below two. -/
theorem weighted_below_two {A : ℝ} (h : TransL2 N A) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {n : ℕ}
    {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1) (f : Cube n → V)
    (hm : ∀ ω, 0 < maxFun (fun η => N (f η)) ω) :
    avg (fun ω => N (trans lam f ω) ^ 2 * maxFun (fun η => N (f η)) ω ^ (p - 2)) ≤
      5 * A ^ 2 * avg fun ω => maxFun (fun η => N (f η)) ω ^ p := by
  set M := maxFun fun η => N (f η) with hM
  set y := fun ω => N (trans lam f ω) ^ 2 with hy
  have h2p : 0 < 2 - p := by linarith
  have hp0 : 0 < p := by linarith
  have L := fun ω => layer_integral hp1 hp2 (hm ω) (y ω) 0
  have R := fun ω => layer_integral hp1 hp2 (hm ω) (M ω ^ 2) 4
  -- averages and integrals commute
  have sw : ∀ u v : Cube n → ℝ, (∀ ω, IntegrableOn (fun t : ℝ =>
      (if M ω ≤ t then u ω else v ω * t ^ 2) * t ^ (p - 3)) (Set.Ioi 0)) →
      IntegrableOn (fun t : ℝ => avg fun ω => (if M ω ≤ t then u ω else v ω * t ^ 2) * t ^ (p - 3))
        (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), avg (fun ω => (if M ω ≤ t then u ω else v ω * t ^ 2) * t ^ (p - 3)) =
        avg fun ω => ∫ t in Set.Ioi (0 : ℝ),
          (if M ω ≤ t then u ω else v ω * t ^ 2) * t ^ (p - 3) := by
    intro u v hi
    simp only [avg, smul_eq_mul]
    refine ⟨(integrable_finsetSum _ fun ω _ => hi ω).const_mul _, ?_⟩
    rw [MeasureTheory.integral_const_mul, integral_finsetSum _ fun ω _ => hi ω]
  obtain ⟨L1, L2⟩ := sw y (fun _ => 0) fun ω => (L ω).1
  obtain ⟨R1, R2⟩ := sw (fun ω => M ω ^ 2) (fun _ => 4) fun ω => (R ω).1
  have hmono : ∫ t in Set.Ioi (0 : ℝ), avg (fun ω => (if M ω ≤ t then y ω else 0 * t ^ 2) *
      t ^ (p - 3)) ≤ ∫ t in Set.Ioi (0 : ℝ), A ^ 2 * avg (fun ω =>
        (if M ω ≤ t then M ω ^ 2 else 4 * t ^ 2) * t ^ (p - 3)) := by
    refine setIntegral_mono_on L1 (R1.const_mul _) measurableSet_Ioi fun t ht => ?_
    have g := good_part_le N h hl f ht
    have g' := mul_le_mul_of_nonneg_right g (Real.rpow_nonneg (le_of_lt ht) (p - 3))
    have c : ∀ G : Cube n → ℝ, avg (fun ω => G ω * t ^ (p - 3)) = avg G * t ^ (p - 3) := by
      intro G; simp only [mul_comm _ (t ^ (p - 3))]; rw [avg_const_mul]
    rw [c, c]
    simp only [zero_mul]
    rw [← mul_assoc]
    exact g'
  rw [MeasureTheory.integral_const_mul, L2, R2] at hmono
  simp only [(L _).2, (R _).2] at hmono
  simp only [zero_mul, add_zero] at hmono
  have e1 : ∀ ω, M ω ^ 2 * (M ω ^ (p - 2) / (2 - p)) + 4 * (M ω ^ p / p) =
      (1 / (2 - p) + 4 / p) * M ω ^ p := by
    intro ω
    have : M ω ^ 2 * M ω ^ (p - 2) = M ω ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (hm ω)]; congr 1; push_cast; ring
    rw [← this]; ring
  have e2 : ∀ ω, y ω * (M ω ^ (p - 2) / (2 - p)) = 1 / (2 - p) * (y ω * M ω ^ (p - 2)) := by
    intro ω; ring
  simp only [e1, e2] at hmono
  rw [avg_const_mul, avg_const_mul] at hmono
  have h3 := mul_le_mul_of_nonneg_left hmono h2p.le
  have hP : 0 ≤ avg fun ω => M ω ^ p := avg_nonneg fun ω => Real.rpow_nonneg (hm ω).le _
  have e3 : (2 - p) * (1 / (2 - p) * avg fun ω => y ω * M ω ^ (p - 2)) =
      avg fun ω => y ω * M ω ^ (p - 2) := by field_simp
  have e4 : (2 - p) * (1 / (2 - p) + 4 / p) ≤ 5 := by
    have : (2 - p) * (1 / (2 - p) + 4 / p) = 8 / p - 3 := by field_simp; ring
    rw [this]
    have : 8 / p ≤ 8 := div_le_self (by norm_num) hp1.le
    linarith
  rw [e3] at h3
  refine h3.trans ?_
  have h4 := mul_le_mul_of_nonneg_right e4 (mul_nonneg (sq_nonneg A) hP)
  linarith

/-- **Extrapolation below two.** -/
theorem trans_Lp_of_lt_two {A : ℝ} (hA : 0 ≤ A) (h : TransL2 N A) {p : ℝ} (hp1 : 1 < p)
    (hp2 : p < 2) {n : ℕ} {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1) (f : Cube n → V) :
    avg (fun ω => N (trans lam f ω) ^ p) ^ (1 / p) ≤
      Real.sqrt 5 * (p / (p - 1)) * A * avg (fun ω => N (f ω) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have h2p : 0 < 2 - p := by linarith
  have hY : 0 ≤ avg (fun ω => N (f ω) ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (avg_nonneg fun ω => Real.rpow_nonneg (apply_nonneg N _) _) _
  have hp1' : 0 < p - 1 := by linarith
  rcases (avg_nonneg fun η => apply_nonneg N (f η)).eq_or_lt with h0 | h0
  · -- the trivial case
    have hz : ∀ ω, N (f ω) = 0 := by
      have h1 : ∑ ω, N (f ω) = 0 := by
        have h2 : ((2 : ℝ) ^ n)⁻¹ * ∑ ω, N (f ω) = 0 := h0.symm
        exact (mul_eq_zero.1 h2).resolve_left (by positivity)
      intro ω
      exact (sum_eq_zero_iff_of_nonneg fun ω _ => apply_nonneg N _).1 h1 ω (mem_univ ω)
    have h1 := h n lam hl f
    simp only [hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, avg_const,
      mul_zero] at h1
    have h2 : ∀ ω, N (trans lam f ω) = 0 := by
      have h3 : ∑ ω, N (trans lam f ω) ^ 2 = 0 := by
        have h4 : ((2 : ℝ) ^ n)⁻¹ * ∑ ω, N (trans lam f ω) ^ 2 = 0 :=
          le_antisymm h1 (avg_nonneg fun ω => sq_nonneg _)
        exact (mul_eq_zero.1 h4).resolve_left (by positivity)
      intro ω
      have := (sum_eq_zero_iff_of_nonneg fun ω _ => sq_nonneg (N (trans lam f ω))).1 h3 ω
        (mem_univ ω)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    simp only [h2]
    rw [Real.zero_rpow hp0.ne', avg_const, Real.zero_rpow (one_div_ne_zero hp0.ne')]
    positivity
  have hm : ∀ ω, 0 < maxFun (fun η => N (f η)) ω := fun ω => by
    have h3 := condAvg_le_runMax (fun η => N (f η)) le_rfl ω 0 (Nat.zero_le _)
    rw [runMax_avg, condAvg_zero] at h3
    exact h0.trans_le h3
  have h1 := weighted_below_two N h hp1 hp2 hl f hm
  set M := maxFun fun η => N (f η) with hM
  have ny : ∀ ω, 0 ≤ N (trans lam f ω) := fun ω => apply_nonneg N _
  have hpq : (2 / p).HolderConjugate (2 / (2 - p)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ hp0]; linarith, ?_⟩
    rw [inv_div, inv_div]; ring
  have h2 := avg_holder_conj hpq
    (fun ω => (N (trans lam f ω) ^ 2 * M ω ^ (p - 2)) ^ (p / 2))
    (fun ω => (M ω ^ p) ^ ((2 - p) / 2))
    (fun ω => Real.rpow_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hm ω).le _)) _)
    (fun ω => Real.rpow_nonneg (Real.rpow_nonneg (hm ω).le _) _)
  have a1 : ∀ ω, (N (trans lam f ω) ^ 2 * M ω ^ (p - 2)) ^ (p / 2) *
      (M ω ^ p) ^ ((2 - p) / 2) = N (trans lam f ω) ^ p := by
    intro ω
    rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg (hm ω).le _), ← Real.rpow_natCast,
      ← Real.rpow_mul (ny ω), ← Real.rpow_mul (hm ω).le, ← Real.rpow_mul (hm ω).le, mul_assoc,
      ← Real.rpow_add (hm ω)]
    rw [show (p - 2) * (p / 2) + p * ((2 - p) / 2) = 0 by ring, Real.rpow_zero, mul_one]
    congr 1; push_cast; ring
  have a2 : ∀ ω, ((N (trans lam f ω) ^ 2 * M ω ^ (p - 2)) ^ (p / 2)) ^ (2 / p) =
      N (trans lam f ω) ^ 2 * M ω ^ (p - 2) := by
    intro ω
    rw [← Real.rpow_mul (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hm ω).le _)),
      show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one]
  have a3 : ∀ ω, ((M ω ^ p) ^ ((2 - p) / 2)) ^ (2 / (2 - p)) = M ω ^ p := by
    intro ω
    rw [← Real.rpow_mul (Real.rpow_nonneg (hm ω).le _),
      show (2 - p) / 2 * (2 / (2 - p)) = 1 by field_simp, Real.rpow_one]
  simp only [a1, a2, a3] at h2
  set P := avg fun ω => M ω ^ p with hPdef
  have hP : 0 < P := by
    have : 0 ≤ P := avg_nonneg fun ω => Real.rpow_nonneg (hm ω).le _
    refine lt_of_le_of_ne this fun h3 => ?_
    have h4 : ((2 : ℝ) ^ n)⁻¹ * ∑ ω, M ω ^ p = 0 := h3.symm
    have h5 : 0 < ∑ ω, M ω ^ p := sum_pos (fun ω _ => Real.rpow_pos_of_pos (hm ω) _) univ_nonempty
    have : 0 < ((2 : ℝ) ^ n)⁻¹ * ∑ ω, M ω ^ p := by positivity
    linarith
  set X := avg fun ω => N (trans lam f ω) ^ p
  have hX : 0 ≤ X := avg_nonneg fun ω => Real.rpow_nonneg (ny ω) _
  have h3 : X ≤ (5 * A ^ 2 * P) ^ (1 / (2 / p)) * P ^ (1 / (2 / (2 - p))) := by
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hP.le _))
    exact Real.rpow_le_rpow (avg_nonneg fun ω => mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (hm ω).le _)) h1 (by positivity)
  have h4 : X ≤ (Real.sqrt 5 * A) ^ p * P := by
    refine h3.trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) hP.le, mul_assoc, ← Real.rpow_add hP,
      show 1 / (2 / p) + 1 / (2 / (2 - p)) = 1 by rw [one_div_div, one_div_div]; ring,
      Real.rpow_one]
    congr 1
    rw [show 5 * A ^ 2 = (Real.sqrt 5 * A) ^ (2 : ℝ) by
      rw [Real.rpow_two, mul_pow, Real.sq_sqrt (by norm_num)], ← Real.rpow_mul (by positivity)]
    congr 1; field_simp
  have h5 := Real.rpow_le_rpow hX h4 (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hP.le, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hp0.ne', Real.rpow_one] at h5
  have h6 := doob_rpow hp1 (fun η => N (f η)) fun η => apply_nonneg N _
  refine h5.trans ((mul_le_mul_of_nonneg_left h6 (by positivity)).trans (le_of_eq ?_))
  ring

end seminorm

end HilbertUmdAllExponents.Dyadic
