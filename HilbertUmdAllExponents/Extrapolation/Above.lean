import HilbertUmdAllExponents.HilbertConstant
import HilbertUmdAllExponents.Filtration
import HilbertUmdAllExponents.Extrapolation.Maximal
import HilbertUmdAllExponents.Extrapolation.Cells

/-!
# Extrapolation to larger exponents

An estimate for the Hilbert transform in `L^r` with values in a Banach space implies the estimates in
`L^q` for all `q > r`.  The mean oscillations of the Hilbert transform are controlled by a maximal
function.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

namespace HilbertUmdAllExponents.Extrapolation

open Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-! ### Elementary properties of the Hilbert transform -/

theorem hilbert_add {f g : ℝ → E} {L R L' R' L'' R'' : ℝ} (hf : Tame f L R) (hg : Tame g L' R')
    (hfg : Tame (fun x => f x + g x) L'' R'') (x : ℝ) :
    hilbertTransform (fun x => f x + g x) x = hilbertTransform f x + hilbertTransform g x := by
  rw [hf.hilbert_eq, hg.hilbert_eq, hfg.hilbert_eq, ← smul_add,
    ← integral_add (hf.quot_integrable x) (hg.quot_integrable x)]
  congr 2; ext t
  simp only [oddQuotient]; module

theorem continuous_hilbert {f : ℝ → E} {L R : ℝ} (hf : Tame f L R) : Continuous (hilbertTransform f) := by
  have e : hilbertTransform f = fun x => Real.pi⁻¹ • ∫ t in Ioi (0 : ℝ), oddQuotient f x t :=
    funext hf.hilbert_eq
  rw [e]
  refine Continuous.const_smul (continuous_iff_continuousAt.2 fun x₀ => ?_) _
  have hi : Integrable ((Ioc (0 : ℝ) (|x₀| + 1 + R)).indicator fun _ => 2 * L)
      (volume.restrict (Ioi 0)) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))).mono_measure
      Measure.restrict_le_self
  refine continuousAt_of_dominated (Eventually.of_forall fun x => hf.quot_measurable x) ?_ hi
    (ae_of_all _ fun t => ?_)
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases h : t ≤ |x₀| + 1 + R
    · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) (|x₀| + 1 + R) from ⟨ht, h⟩)]
      exact hf.quot_le ht
    · have h1 := abs_sub_abs_le_abs_sub x x₀
      rw [mem_ball, Real.dist_eq] at hx
      have h2 : |x| + R ≤ t := by push Not at h; linarith
      rw [hf.quot_zero h2, norm_zero,
        indicator_of_notMem (show t ∉ Ioc (0 : ℝ) (|x₀| + 1 + R) from fun h' => h h'.2)]
  · have hc := hf.cont
    unfold oddQuotient
    exact (by fun_prop : Continuous fun x => t⁻¹ • (f (x - t) - f (x + t))).continuousAt

/-- Outside the support the Hilbert transform is an ordinary integral. -/
theorem hilbert_eq_of_far {g : ℝ → E} {L R : ℝ} (hg : Tame g L R) {x δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ y, |x - y| < δ → g y = 0) :
    hilbertTransform g x = Real.pi⁻¹ • ∫ y, (x - y)⁻¹ • g y := by
  have h1 := hg.tendsto x
  rw [← hg.hilbert_eq] at h1
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  rw [truncatedH]
  congr 1
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
  rw [h0 y (lt_of_le_of_lt (not_lt.1 hy) hε.2), smul_zero]

/-! ### The tail -/

/-- An integral with a quadratic weight in terms of the means over the balls. -/
theorem tail_le {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : ∀ y, 0 ≤ φ y) {x₀ L N : ℝ} (hL : 0 < L) (hN : 0 ≤ N)
    (hm : ∀ r, L ≤ r → ∫ y in ball x₀ r, φ y ≤ 2 * r * N) : ∀ k : ℕ,
    ∫ y in ball x₀ (2 ^ k * L) \ ball x₀ L, φ y / (y - x₀) ^ 2 ≤ 8 * N / L * (1 - (1 / 2) ^ k)
  | 0 => by simp
  | k + 1 => by
    have ih := tail_le hφ h0 hL hN hm k
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hr : L ≤ 2 ^ k * L := by nlinarith
    have hr2 : (2 : ℝ) ^ (k + 1) * L = 2 * (2 ^ k * L) := by rw [pow_succ]; ring
    set r := 2 ^ k * L with hrdef
    have r0 : 0 < r := by positivity
    have far : ∀ y ∉ ball x₀ L, L ^ 2 ≤ (y - x₀) ^ 2 := fun y hy => by
      rw [mem_ball, Real.dist_eq, not_lt] at hy
      rw [← sq_abs (y - x₀)]; exact pow_le_pow_left₀ hL.le hy 2
    have hint : ∀ ρ : ℝ, IntegrableOn (fun y => φ y / (y - x₀) ^ 2) (ball x₀ ρ \ ball x₀ L) := fun ρ => by
      have hcl : ContinuousOn (fun y => φ y / (y - x₀) ^ 2) (closedBall x₀ ρ \ ball x₀ L) :=
        hφ.continuousOn.div (by fun_prop) fun y hy => by
          have := far y hy.2; have := pow_pos hL 2; linarith
      exact (hcl.integrableOn_compact ((isCompact_closedBall x₀ ρ).diff isOpen_ball)).mono_set
        (diff_subset_diff_left ball_subset_closedBall)
    have hsplit : ball x₀ (2 ^ (k + 1) * L) \ ball x₀ L =
        (ball x₀ r \ ball x₀ L) ∪ (ball x₀ (2 * r) \ ball x₀ r) := by
      rw [hr2]; ext y
      simp only [mem_diff, mem_union, mem_ball, not_lt]
      constructor
      · rintro ⟨a, b⟩
        rcases lt_or_ge (dist y x₀) r with h | h
        · exact Or.inl ⟨h, b⟩
        · exact Or.inr ⟨a, h⟩
      · rintro (⟨a, b⟩ | ⟨a, b⟩)
        · exact ⟨by linarith, b⟩
        · exact ⟨a, hr.trans b⟩
    have hdis : Disjoint (ball x₀ r \ ball x₀ L) (ball x₀ (2 * r) \ ball x₀ r) :=
      Set.disjoint_left.2 fun y hy hy' => hy'.2 hy.1
    have i2 : IntegrableOn (fun y => φ y / (y - x₀) ^ 2) (ball x₀ (2 * r) \ ball x₀ r) :=
      (hint (2 * r)).mono_set (diff_subset_diff_right (ball_subset_ball hr))
    rw [hsplit, setIntegral_union hdis (measurableSet_ball.diff measurableSet_ball) (hint r) i2]
    have h2 : ∫ y in ball x₀ (2 * r) \ ball x₀ r, φ y / (y - x₀) ^ 2 ≤ 4 * N / r := by
      have iφ : IntegrableOn φ (ball x₀ (2 * r)) :=
        (hφ.continuousOn.integrableOn_compact (isCompact_closedBall x₀ (2 * r))).mono_set
          ball_subset_closedBall
      calc _ ≤ ∫ y in ball x₀ (2 * r) \ ball x₀ r, φ y / r ^ 2 := by
            refine setIntegral_mono_on i2 ((iφ.mono_set diff_subset).div_const _)
              (measurableSet_ball.diff measurableSet_ball) fun y hy => ?_
            have hy2 : r ≤ |y - x₀| := by
              have := hy.2; rwa [mem_ball, Real.dist_eq, not_lt] at this
            refine div_le_div_of_nonneg_left (h0 y) (by positivity) ?_
            rw [← sq_abs (y - x₀)]; exact pow_le_pow_left₀ r0.le hy2 2
        _ = (∫ y in ball x₀ (2 * r) \ ball x₀ r, φ y) / r ^ 2 := integral_div _ _
        _ ≤ (∫ y in ball x₀ (2 * r), φ y) / r ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact setIntegral_mono_set iφ (ae_of_all _ h0) 
              (Eventually.of_forall fun y (hy : y ∈ ball x₀ (2 * r) \ ball x₀ r) => hy.1)
        _ ≤ (2 * (2 * r) * N) / r ^ 2 :=
            div_le_div_of_nonneg_right (hm (2 * r) (by linarith)) (by positivity)
        _ = 4 * N / r := by field_simp; ring
    have h3 : 4 * N / r = 8 * N / L * ((1 / 2) ^ k - (1 / 2) ^ (k + 1)) := by
      have : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
      rw [hrdef, div_eq_iff (by positivity), pow_succ]
      field_simp
      linear_combination (-8 * N) * this
    linarith

/-! ### The local estimate -/

/-- The mean of `‖f‖` over an interval in terms of the maximal function of `‖f‖^r`. -/
theorem integral_norm_le_max {f : ℝ → E} (hf : Continuous f) {r : ℝ} (hr : 1 < r) {a b x : ℝ}
    (hx : x ∈ Ioo a b) {N : ℝ} (hN : 0 ≤ N)
    (hM : uncMax volume (fun y => ‖f y‖ₑ ^ r) x ≤ ENNReal.ofReal N ^ r) :
    (∫⁻ y in Ioo a b, ‖f y‖ₑ ^ r ≤ ENNReal.ofReal (b - a) * ENNReal.ofReal N ^ r) ∧
      ∫ y in Ioo a b, ‖f y‖ ≤ (b - a) * N := by
  have hab : 0 < b - a := by linarith [hx.1, hx.2]
  have hr0 : 0 < r := by linarith
  have h1 := (le_uncMax volume (fun y => ‖f y‖ₑ ^ r) hx).trans hM
  rw [Real.volume_Ioo] at h1
  have h0 : ENNReal.ofReal (b - a) ≠ 0 := by simpa using hab
  have h2 : ∫⁻ y in Ioo a b, ‖f y‖ₑ ^ r ≤ ENNReal.ofReal (b - a) * ENNReal.ofReal N ^ r := by
    calc _ = ENNReal.ofReal (b - a) * ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ y in Ioo a b, ‖f y‖ₑ ^ r) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := by gcongr
  refine ⟨h2, ?_⟩
  have h3 : ∫⁻ y in Ioo a b, ‖f y‖ₑ ≤ ENNReal.ofReal ((b - a) * N) := by
    have h4 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo a b))
      (Real.HolderConjugate.conjExponent hr) (f := fun y => ‖f y‖ₑ) (g := fun _ => 1)
      hf.eNorm.aemeasurable aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
      Measure.restrict_apply_univ, Real.volume_Ioo] at h4
    refine h4.trans ((mul_le_mul_left (ENNReal.rpow_le_rpow h2 (by positivity)) _).trans (le_of_eq ?_))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne',
      ENNReal.rpow_one, mul_right_comm, ← ENNReal.rpow_add _ _ h0 ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul hab.le]
    have : 1 / r + 1 / Real.conjExponent r = 1 := by
      have := (Real.HolderConjugate.conjExponent hr).inv_add_inv_eq_one
      rwa [one_div, one_div]
    rw [this, ENNReal.rpow_one]
  have h5 : ∫ y in Ioo a b, ‖f y‖ = (∫⁻ y in Ioo a b, ‖f y‖ₑ).toReal :=
    integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable
  rw [h5]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3

/-- **The mean oscillation of the Hilbert transform.** -/
theorem oscillation_le {r A : ℝ} (hr : 1 < r) (hA : 0 ≤ A)
    (hE : HilbertEstimate (ENNReal.ofReal r) E (ENNReal.ofReal A)) {f : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) {a L x N : ℝ} (hL : 0 < L) (hx : x ∈ Ioo a (a + L)) (hN : 0 ≤ N)
    (hM : uncMax volume (fun y => ‖f y‖ₑ ^ r) x ≤ ENNReal.ofReal N ^ r) :
    mean (fun y => ‖hilbertTransform f y - mean (hilbertTransform f) a L‖) a L ≤ (8 * A + 6) * N := by
  have hr0 : 0 < r := by linarith
  set x₀ := a + L / 2 with hx₀
  have hxb : ∀ ρ, L ≤ ρ → x ∈ Ioo (x₀ - ρ) (x₀ + ρ) := fun ρ hρ =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- the smooth truncation
  set χ : ContDiffBump x₀ := ⟨L, 2 * L, hL, by linarith⟩ with hχ
  have hχc : ContDiff ℝ 1 fun y => χ y := χ.contDiff
  set f₁ : ℝ → E := fun y => χ y • f y with hf₁
  set f₂ : ℝ → E := fun y => (1 - χ y) • f y with hf₂
  have c1 : ContDiff ℝ 1 f₁ := hχc.smul hf
  have c2 : ContDiff ℝ 1 f₂ := (contDiff_const.sub hχc).smul hf
  have s1 : HasCompactSupport f₁ := hs.smul_left
  have s2 : HasCompactSupport f₂ := hs.smul_left
  have e12 : (fun y => f₁ y + f₂ y) = f := by ext y; simp only [hf₁, hf₂]; module
  obtain ⟨_, _, t⟩ := exists_tame hf hs
  obtain ⟨_, _, t1⟩ := exists_tame c1 s1
  obtain ⟨_, _, t2⟩ := exists_tame c2 s2
  have hadd : ∀ y, hilbertTransform f y = hilbertTransform f₁ y + hilbertTransform f₂ y := fun y => by
    have t' := t; rw [← e12] at t'
    have := hilbert_add t1 t2 t' y
    rwa [e12] at this
  have ch := continuous_hilbert t
  have ch1 := continuous_hilbert t1
  have ch2 := continuous_hilbert t2
  have le1 : ∀ y, ‖f₁ y‖ ≤ (ball x₀ (2 * L)).indicator (fun y => ‖f y‖) y := fun y => by
    by_cases hy : y ∈ ball x₀ (2 * L)
    · rw [indicator_of_mem hy, hf₁]; simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    · rw [indicator_of_notMem hy, hf₁]
      have : χ y = 0 := χ.zero_of_le_dist (not_lt.1 hy)
      simp [this]
  have le2 : ∀ y, ‖f₂ y‖ ≤ ‖f y‖ := fun y => by
    rw [hf₂]; simp only [norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonneg (sub_nonneg.2 χ.le_one)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [χ.nonneg (x := y)])
  have z2 : ∀ y ∈ ball x₀ L, f₂ y = 0 := fun y hy => by
    have : χ y = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hy)
    simp [hf₂, this]
  -- the near part
  have near : ∫ y in a..(a + L), ‖hilbertTransform f₁ y‖ ≤ 4 * A * N * L := by
    have h1 := hE f₁ c1 s1
    rw [eLpNorm_ofReal hr0 ch1.aestronglyMeasurable, eLpNorm_ofReal hr0 c1.continuous.aestronglyMeasurable] at h1
    have h2 : ∫⁻ y, ‖f₁ y‖ₑ ^ r ≤ ENNReal.ofReal (4 * L) * ENNReal.ofReal N ^ r := by
      have h3 := (integral_norm_le_max hf.continuous hr (hxb (2 * L) (by linarith)) hN hM).1
      rw [show x₀ + 2 * L - (x₀ - 2 * L) = 4 * L by ring] at h3
      refine le_trans ?_ h3
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun y => ?_
      have h4 := le1 y
      rw [Real.ball_eq_Ioo] at h4
      by_cases hy : y ∈ Ioo (x₀ - 2 * L) (x₀ + 2 * L)
      · rw [indicator_of_mem hy] at h4 ⊢
        exact ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.2 h4) hr0.le
      · rw [indicator_of_notMem hy] at h4 ⊢
        rw [norm_le_zero_iff.1 h4]; simp [hr0]
    have h5 : (∫⁻ y, ‖hilbertTransform f₁ y‖ₑ ^ r) ^ (1 / r) ≤
        ENNReal.ofReal A * (ENNReal.ofReal (4 * L) ^ (1 / r) * ENNReal.ofReal N) := by
      refine h1.trans (mul_le_mul_right ((ENNReal.rpow_le_rpow h2 (by positivity)).trans (le_of_eq ?_)) _)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
    have hc := Real.HolderConjugate.conjExponent hr
    have h6 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc a (a + L))) hc
      (f := fun y => ‖hilbertTransform f₁ y‖ₑ) (g := fun _ => 1) ch1.eNorm.aemeasurable aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
      Measure.restrict_apply_univ, Real.volume_Ioc, add_sub_cancel_left] at h6
    have h7 : ∫⁻ y in Ioc a (a + L), ‖hilbertTransform f₁ y‖ₑ ≤ ENNReal.ofReal (4 * A * N * L) := by
      refine h6.trans ?_
      have h8 : (∫⁻ y in Ioc a (a + L), ‖hilbertTransform f₁ y‖ₑ ^ r) ^ (1 / r) ≤
          ENNReal.ofReal A * (ENNReal.ofReal (4 * L) ^ (1 / r) * ENNReal.ofReal N) :=
        (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)).trans h5
      have h9 : ENNReal.ofReal L ^ (1 / Real.conjExponent r) ≤
          ENNReal.ofReal (4 * L) ^ (1 / Real.conjExponent r) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) (by
          have := hc.symm.pos; positivity)
      refine (mul_le_mul' h8 h9).trans (le_of_eq ?_)
      have h10 : ENNReal.ofReal (4 * L) ^ (1 / r) * ENNReal.ofReal (4 * L) ^ (1 / Real.conjExponent r) =
          ENNReal.ofReal (4 * L) := by
        rw [← ENNReal.rpow_add _ _ (by simpa using hL) ENNReal.ofReal_ne_top]
        have := hc.inv_add_inv_eq_one
        rw [one_div, one_div, this, ENNReal.rpow_one]
      calc _ = ENNReal.ofReal A * ENNReal.ofReal N * (ENNReal.ofReal (4 * L) ^ (1 / r) *
            ENNReal.ofReal (4 * L) ^ (1 / Real.conjExponent r)) := by ring
        _ = _ := by
            rw [h10, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    rw [intervalIntegral.integral_of_le (by linarith), integral_norm_eq_lintegral_eNorm
      ch1.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h7
  -- the far part
  set c := hilbertTransform f₂ x₀ with hc
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ y, y ∉ ball x₀ ρ → f y = 0 := by
    obtain ⟨ρ, hρ⟩ := hs.isCompact.isBounded.subset_ball x₀
    refine ⟨max ρ 1, by positivity, fun y hy => ?_⟩
    by_contra h
    exact hy (ball_subset_ball (le_max_left _ _) (hρ (subset_tsupport f h)))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ρ ≤ 2 ^ k * L := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (ρ / L) (one_lt_two (α := ℝ))
    exact ⟨k, by rw [div_lt_iff₀ hL] at hk; exact hk.le⟩
  have tail := tail_le (φ := fun y => ‖f y‖) hf.continuous.norm (fun y => norm_nonneg _) (x₀ := x₀) hL hN
    (fun ρ hρ => by
      have := (integral_norm_le_max hf.continuous hr (hxb ρ hρ) hN hM).2
      rw [Real.ball_eq_Ioo]
      refine this.trans (le_of_eq (by ring))) k
  have hzero : ∀ y, y ∉ ball x₀ (2 ^ k * L) \ ball x₀ L → f₂ y = 0 := fun y hy => by
    by_cases h1 : y ∈ ball x₀ L
    · exact z2 y h1
    · have h2 : y ∉ ball x₀ (2 ^ k * L) := fun h => hy ⟨h, h1⟩
      have := hρ y fun h => h2 (ball_subset_ball hk h)
      simp [hf₂, this]
  have far : ∀ y ∈ Icc a (a + L), ‖hilbertTransform f₂ y - c‖ ≤ 3 * N := by
    intro y hy
    have hyx : |y - x₀| ≤ L / 2 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    have g1 : ∀ z, |y - z| < L / 2 → f₂ z = 0 := fun z hz => z2 z (by
      rw [mem_ball, Real.dist_eq, show z - x₀ = -(y - z) + (y - x₀) by ring]
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_neg]; linarith)
    have g2 : ∀ z, |x₀ - z| < L / 2 → f₂ z = 0 := fun z hz => z2 z (by
      rw [mem_ball, Real.dist_eq, abs_sub_comm]; linarith)
    have ker : ∀ w, |w - x₀| ≤ L / 2 → Integrable fun z => (w - z)⁻¹ • f₂ z := fun w hw => by
      have g3 : ∀ z, |w - z| < L / 2 → f₂ z = 0 := fun z hz => z2 z (by
        rw [mem_ball, Real.dist_eq, show z - x₀ = -(w - z) + (w - x₀) by ring]
        refine (abs_add_le _ _).trans_lt ?_
        rw [abs_neg]; linarith)
      have i0 : Integrable fun z => (2 / L) * ‖f₂ z‖ :=
        ((c2.continuous.integrable_of_hasCompactSupport s2).norm).const_mul _
      refine i0.mono' ?_ (ae_of_all _ fun z => ?_)
      · exact ((measurable_const.sub measurable_id).inv.aestronglyMeasurable).smul
          c2.continuous.aestronglyMeasurable
      · rcases lt_or_ge |w - z| (L / 2) with h | h
        · rw [g3 z h]; simp
        · rw [norm_smul, norm_inv, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [show 2 / L = (L / 2)⁻¹ by rw [inv_div]]
          exact inv_anti₀ (by positivity) h
    rw [hc, hilbert_eq_of_far t2 (half_pos hL) g1, hilbert_eq_of_far t2 (half_pos hL) g2, ← smul_sub,
      ← integral_sub (ker y hyx) (ker x₀ (by simp; linarith)), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 Real.pi_pos.le)]
    set S := ball x₀ (2 ^ k * L) \ ball x₀ L with hS
    have hSm : MeasurableSet S := measurableSet_ball.diff measurableSet_ball
    have i3 : IntegrableOn (fun z => L * (‖f z‖ / (z - x₀) ^ 2)) S := by
      have hcl : ContinuousOn (fun z => ‖f z‖ / (z - x₀) ^ 2) (closedBall x₀ (2 ^ k * L) \ ball x₀ L) :=
        hf.continuous.norm.continuousOn.div (by fun_prop) fun z hz => by
          have h1 := hz.2
          rw [mem_ball, Real.dist_eq, not_lt] at h1
          have h2 : z - x₀ ≠ 0 := fun h => by rw [h, abs_zero] at h1; linarith
          positivity
      exact ((hcl.integrableOn_compact ((isCompact_closedBall x₀ _).diff isOpen_ball)).mono_set
        (diff_subset_diff_left ball_subset_closedBall)).const_mul L
    have h1 : ‖∫ z, ((y - z)⁻¹ • f₂ z - (x₀ - z)⁻¹ • f₂ z)‖ ≤ ∫ z in S, L * (‖f z‖ / (z - x₀) ^ 2) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun z hz => by
        rw [hzero z hz]; simp]
      refine norm_integral_le_of_norm_le i3 ((ae_restrict_iff' hSm).2 (ae_of_all _ fun z hz => ?_))
      have h2 : L ≤ |z - x₀| := by have := hz.2; rwa [mem_ball, Real.dist_eq, not_lt] at this
      have h3 : |z - x₀| / 2 ≤ |y - z| := by
        have := abs_sub_abs_le_abs_sub (z - x₀) (y - x₀)
        rw [show z - x₀ - (y - x₀) = -(y - z) by ring, abs_neg] at this
        linarith
      have p1 : 0 < |z - x₀| := by linarith
      have p2 : 0 < |y - z| := by linarith
      have q1 : y - z ≠ 0 := abs_pos.1 p2
      have q2 : x₀ - z ≠ 0 := by
        rw [← neg_ne_zero, neg_sub]; exact abs_pos.1 p1
      rw [← sub_smul, norm_smul, show (y - z)⁻¹ - (x₀ - z)⁻¹ = (x₀ - y) / ((y - z) * (x₀ - z)) by
        field_simp; ring, Real.norm_eq_abs, abs_div, abs_mul]
      have h4 : |x₀ - y| / (|y - z| * |x₀ - z|) ≤ L / (z - x₀) ^ 2 := by
        rw [abs_sub_comm x₀ y, abs_sub_comm x₀ z, ← sq_abs (z - x₀),
          div_le_div_iff₀ (by positivity) (by positivity)]
        have h5 : |y - x₀| * |z - x₀| ^ 2 ≤ L / 2 * |z - x₀| ^ 2 :=
          mul_le_mul_of_nonneg_right hyx (by positivity)
        have h6 : |z - x₀| / 2 * |z - x₀| ≤ |y - z| * |z - x₀| :=
          mul_le_mul_of_nonneg_right h3 p1.le
        nlinarith
      calc _ ≤ L / (z - x₀) ^ 2 * ‖f z‖ :=
            mul_le_mul h4 (le2 z) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h2 : ∫ z in S, L * (‖f z‖ / (z - x₀) ^ 2) ≤ 8 * N := by
      rw [integral_const_mul]
      calc _ ≤ L * (8 * N / L * (1 - (1 / 2) ^ k)) := mul_le_mul_of_nonneg_left tail hL.le
        _ = 8 * N * (1 - (1 / 2) ^ k) := by field_simp
        _ ≤ 8 * N * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
            linarith
        _ = 8 * N := mul_one _
    have h3 := h1.trans h2
    rw [inv_mul_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  -- conclusion
  set h := hilbertTransform f with hh
  have hosc : mean (fun y => ‖h y - mean h a L‖) a L ≤ 2 * mean (fun y => ‖h y - c‖) a L := by
    have i1 : Continuous fun y => ‖h y - c‖ := (ch.sub continuous_const).norm
    have i2 : Continuous fun y => ‖h y - mean h a L‖ := (ch.sub continuous_const).norm
    have h1 : ‖mean h a L - c‖ ≤ mean (fun y => ‖h y - c‖) a L := by
      rw [← mean_sub_const ch hL]; exact norm_mean_le hL a
    have h2 : mean (fun y => ‖h y - mean h a L‖) a L ≤
        mean (fun y => ‖h y - c‖ + ‖mean h a L - c‖) a L := by
      refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith)
        (i2.intervalIntegrable _ _) ((i1.add continuous_const).intervalIntegrable _ _) fun y _ => ?_)
        (inv_nonneg.2 hL.le)
      rw [show h y - mean h a L = (h y - c) - (mean h a L - c) by abel]
      exact norm_sub_le _ _
    have h3 : mean (fun y => ‖h y - c‖ + ‖mean h a L - c‖) a L =
        mean (fun y => ‖h y - c‖) a L + ‖mean h a L - c‖ := by
      rw [mean, intervalIntegral.integral_add (i1.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_add, mean,
        add_sub_cancel_left]
      congr 1
      simp only [smul_eq_mul]; rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
    linarith
  have hfin : mean (fun y => ‖h y - c‖) a L ≤ (4 * A + 3) * N := by
    have h1 : ∫ y in a..(a + L), ‖h y - c‖ ≤ ∫ y in a..(a + L), (‖hilbertTransform f₁ y‖ + 3 * N) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((ch.sub continuous_const).norm.intervalIntegrable _ _)
        ((ch1.norm.add continuous_const).intervalIntegrable _ _) fun y hy => ?_
      rw [hadd, add_sub_assoc]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (far y hy))
    rw [intervalIntegral.integral_add (ch1.norm.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
      add_sub_cancel_left] at h1
    rw [mean, smul_eq_mul, inv_mul_le_iff₀ hL]
    linarith
  linarith

/-! ### The extrapolation theorem -/

/-- The constant of the extrapolation. -/
noncomputable def aboveConst (r q : ℝ) : ℝ := 2 * (8 * q) * strongConst (q / r) ^ (1 / q) * 8

theorem aboveConst_pos {r q : ℝ} (hr : 1 < r) (hq : r < q) : 0 < aboveConst r q := by
  have h1 : 0 < q := by linarith
  have h2 := strongConst_pos (r := q / r) (by rw [one_lt_div (by linarith)]; exact hq)
  have := Real.rpow_pos_of_pos h2 (1 / q)
  unfold aboveConst; positivity

/-- **Extrapolation to larger exponents.** -/
theorem _root_.HilbertUmdAllExponents.HilbertEstimate.above {r q A : ℝ} (hr : 1 < r) (hq : r < q) (hA : 0 ≤ A)
    (hE : HilbertEstimate (ENNReal.ofReal r) E (ENNReal.ofReal A)) :
    HilbertEstimate (ENNReal.ofReal q) E (ENNReal.ofReal (aboveConst r q * (A + 1))) := by
  intro f hf hs
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  have hqr : 1 < q / r := by rw [one_lt_div hr0]; exact hq
  obtain ⟨Λ, R, t⟩ := exists_tame hf hs
  have ch := continuous_hilbert t
  set h := hilbertTransform f with hh
  set K : ℝ := 8 * A + 6 with hK
  have K0 : 0 < K := by positivity
  -- the norm of `f`
  set F : ℝ := (∫⁻ x, ‖f x‖ₑ ^ q).toReal with hF
  have fin : ∀ s : ℝ, 0 < s → ∫⁻ x, ‖f x‖ₑ ^ s ≠ ∞ := fun s hs0 => by
    have := eLpNorm_lt_top_of_compact hf hs (ENNReal.ofReal s)
    rw [eLpNorm_ofReal hs0 hf.continuous.aestronglyMeasurable] at this
    intro h1; rw [h1, ENNReal.top_rpow_of_pos (by positivity)] at this
    exact absurd this (lt_irrefl _)
  have F0 : 0 ≤ F := ENNReal.toReal_nonneg
  have hFe : ∫⁻ x, ‖f x‖ₑ ^ q = ENNReal.ofReal F := (ENNReal.ofReal_toReal (fin q hq0)).symm
  -- the maximal function
  set M := uncMax volume fun y => ‖f y‖ₑ ^ r with hM
  set Φ : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal K ^ q * M x ^ (q / r) with hΦ
  set B : ℝ := K ^ q * (strongConst (q / r) * F) with hB
  have sc := strongConst_pos hqr
  have B0 : 0 ≤ B := by positivity
  have hΦi : ∫⁻ x, Φ x ≤ ENNReal.ofReal B := by
    have h1 := uncMax_strong volume hqr (h := fun y => ‖f y‖ₑ ^ r)
      (hf.continuous.eNorm.measurable.pow_const r)
    have e : ∀ y, (‖f y‖ₑ ^ r) ^ (q / r) = ‖f y‖ₑ ^ q := fun y => by
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr0.ne']
    simp only [e, hFe] at h1
    rw [hΦ, lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top), hB,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul sc.le,
      ENNReal.ofReal_rpow_of_nonneg K0.le hq0.le]
    gcongr
  have hosc : ∀ a L, 0 < L → ∀ x ∈ Ioo a (a + L),
      ENNReal.ofReal (mean (fun y => ‖h y - mean h a L‖) a L ^ q) ≤ Φ x := by
    intro a L hL x hx
    rcases eq_or_ne (M x) ∞ with hm | hm
    · simp only [hΦ, hm]
      rw [ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top]
      · exact le_top
      · simp only [ne_eq, ENNReal.rpow_eq_zero_iff, not_or, not_and]
        exact ⟨fun h => absurd h (by simpa using K0), fun h => absurd h ENNReal.ofReal_ne_top⟩
    · set N : ℝ := (M x ^ (1 / r)).toReal with hN
      have hNe : ENNReal.ofReal N = M x ^ (1 / r) :=
        ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hm)
      have N0 : 0 ≤ N := ENNReal.toReal_nonneg
      have h1 := oscillation_le hr hA hE hf hs hL hx N0 (by
        rw [hNe, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one])
      have h2 : Φ x = ENNReal.ofReal ((K * N) ^ q) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le, ENNReal.ofReal_mul K0.le,
          ENNReal.mul_rpow_of_nonneg _ _ hq0.le, hNe, ← ENNReal.rpow_mul]
        simp only [hΦ]; congr 2; ring
      rw [h2]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ?_ h1 hq0.le)
      exact mean_norm_nonneg _ hL a
  -- the mean over large intervals
  set H : ℝ≥0∞ := (∫⁻ x, ‖h x‖ₑ ^ r) ^ (1 / r) with hH
  have Hfin : H ≠ ∞ := by
    have h1 := hE f hf hs
    rw [eLpNorm_ofReal hr0 ch.aestronglyMeasurable] at h1
    exact (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (eLpNorm_lt_top_of_compact hf hs _))).ne
  have hmean : ∀ ρ : ℝ, 0 < ρ → 2 * ρ * ‖mean h (-ρ) (2 * ρ)‖ ^ q ≤ H.toReal ^ q * (2 * ρ) ^ (1 - q / r) := by
    intro ρ hρ
    have L0 : 0 < 2 * ρ := by positivity
    have hc := Real.HolderConjugate.conjExponent hr
    have h6 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (-ρ) (-ρ + 2 * ρ))) hc
      (f := fun y => ‖h y‖ₑ) (g := fun _ => 1) ch.eNorm.aemeasurable aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
      Measure.restrict_apply_univ, Real.volume_Ioc, add_sub_cancel_left] at h6
    have h7 : ∫⁻ y in Ioc (-ρ) (-ρ + 2 * ρ), ‖h y‖ₑ ≤
        ENNReal.ofReal (H.toReal * (2 * ρ) ^ (1 / Real.conjExponent r)) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal Hfin,
        ← ENNReal.ofReal_rpow_of_pos L0]
      exact h6.trans (mul_le_mul_left (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _)
        (by positivity)) _)
    have h8 : ‖mean h (-ρ) (2 * ρ)‖ ≤ (2 * ρ)⁻¹ * (H.toReal * (2 * ρ) ^ (1 / Real.conjExponent r)) := by
      refine (norm_mean_le L0 _).trans ?_
      rw [mean, smul_eq_mul, intervalIntegral.integral_of_le (by linarith),
        integral_norm_eq_lintegral_eNorm ch.aestronglyMeasurable]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) h7) (by positivity)
    have e : (2 * ρ)⁻¹ * (H.toReal * (2 * ρ) ^ (1 / Real.conjExponent r)) =
        H.toReal * (2 * ρ) ^ (-(1 / r)) := by
      have h9 : 1 / Real.conjExponent r = 1 - 1 / r := by
        have := hc.inv_add_inv_eq_one
        rw [one_div, one_div]; linarith
      rw [h9, ← Real.rpow_neg_one (2 * ρ), mul_left_comm, ← Real.rpow_add L0]; congr 2; ring
    rw [e] at h8
    calc _ ≤ 2 * ρ * (H.toReal * (2 * ρ) ^ (-(1 / r))) ^ q :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h8 hq0.le) L0.le
      _ = H.toReal ^ q * ((2 * ρ) ^ (1 : ℝ) * (2 * ρ) ^ (-(1 / r) * q)) := by
          rw [Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg L0.le _), ← Real.rpow_mul L0.le,
            Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add L0]; congr 2; ring
  -- the integral over the line
  set D : ℝ := 2 ^ (q - 1) * ((8 * q) ^ q * B) with hD
  have hloc : ∀ ρ : ℝ, 0 < ρ → ∫⁻ x in Ioc (-ρ) ρ, ‖h x‖ₑ ^ q ≤
      ENNReal.ofReal (D + 2 ^ (q - 1) * (H.toReal ^ q * (2 * ρ) ^ (1 - q / r))) := by
    intro ρ hρ
    have h1 := integral_rpow_le_of_oscillation ch (hr.trans hq) B0 hΦi hosc (-ρ) (L := 2 * ρ) (by positivity)
    rw [show -ρ + 2 * ρ = ρ by ring, intervalIntegral.integral_of_le (by linarith)] at h1
    have hcq : Continuous fun x => ‖h x‖ ^ q := ch.norm.rpow_const fun _ => Or.inr hq0.le
    have h2 : ∫⁻ x in Ioc (-ρ) ρ, ‖h x‖ₑ ^ q = ENNReal.ofReal (∫ x in Ioc (-ρ) ρ, ‖h x‖ ^ q) := by
      rw [ofReal_integral_eq_lintegral_ofReal hcq.integrableOn_Ioc
        (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun x => ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ofReal_norm]
    rw [h2]
    refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
    rw [hD, ← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hmean ρ hρ)) (by positivity)
  have hall : ∫⁻ x, ‖h x‖ₑ ^ q ≤ ENNReal.ofReal D := by
    have hun : ⋃ n : ℕ, Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1) = univ := by
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact ⟨n, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have hmono : Monotone fun n : ℕ => Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := fun m n hmn => by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact Ioc_subset_Ioc (by linarith) (by linarith)
    have hlim1 : Tendsto (fun n : ℕ => ∫⁻ x in Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1), ‖h x‖ₑ ^ q) atTop
        (𝓝 (∫⁻ x, ‖h x‖ₑ ^ q)) := by
      have h1 := setLIntegral_iUnion_of_directed (μ := volume) (fun x => ‖h x‖ₑ ^ q) hmono.directed_le
      rw [hun, setLIntegral_univ] at h1
      rw [h1]
      exact tendsto_atTop_iSup fun m n hmn => lintegral_mono_set (hmono hmn)
    have hlim2 : Tendsto (fun n : ℕ => ENNReal.ofReal (D + 2 ^ (q - 1) *
        (H.toReal ^ q * (2 * ((n : ℝ) + 1)) ^ (1 - q / r)))) atTop (𝓝 (ENNReal.ofReal
          (D + 2 ^ (q - 1) * (H.toReal ^ q * 0)))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_const_nhds.mul ?_)))
      have h1 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop :=
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop two_pos
      have h2 := (tendsto_rpow_neg_atTop (y := q / r - 1) (by linarith)).comp h1
      refine h2.congr fun n => ?_
      simp only [Function.comp_apply]; congr 1; ring
    rw [mul_zero, mul_zero, add_zero] at hlim2
    exact le_of_tendsto_of_tendsto' hlim1 hlim2 fun n => hloc _ (by positivity)
  -- the constant
  rw [eLpNorm_ofReal hq0 ch.aestronglyMeasurable, eLpNorm_ofReal hq0 hf.continuous.aestronglyMeasurable, hFe]
  refine (ENNReal.rpow_le_rpow hall (by positivity)).trans ?_
  have C0 := aboveConst_pos hr hq
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg F0 (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 : D ^ (1 / q) = 2 ^ ((q - 1) / q) * (8 * q) * K * strongConst (q / r) ^ (1 / q) * F ^ (1 / q) := by
    have B1 : 0 ≤ strongConst (q / r) * F := mul_nonneg sc.le F0
    have K1 : 0 ≤ K ^ q := Real.rpow_nonneg K0.le _
    have Q1 : 0 ≤ (8 * q) ^ q := Real.rpow_nonneg (by linarith) _
    rw [hD, hB, Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (mul_nonneg Q1 (mul_nonneg K1 B1)),
      Real.mul_rpow Q1 (mul_nonneg K1 B1), Real.mul_rpow K1 B1, Real.mul_rpow sc.le F0, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul K0.le, mul_one_div_cancel hq0.ne', Real.rpow_one,
      Real.rpow_one, mul_one_div]
    ring
  rw [e2]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg F0 _)
  have h1 : (2 : ℝ) ^ ((q - 1) / q) ≤ 2 := by
    calc (2 : ℝ) ^ ((q - 1) / q) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [div_le_one hq0]; linarith)
      _ = 2 := Real.rpow_one _
  have h2 : K ≤ 8 * (A + 1) := by rw [hK]; linarith
  have h3 : 0 ≤ strongConst (q / r) ^ (1 / q) := Real.rpow_nonneg sc.le _
  calc _ ≤ 2 * (8 * q) * (8 * (A + 1)) * strongConst (q / r) ^ (1 / q) := by gcongr
    _ = _ := by rw [aboveConst]; ring

end HilbertUmdAllExponents.Extrapolation
