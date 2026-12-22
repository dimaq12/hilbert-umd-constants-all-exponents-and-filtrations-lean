import HilbertUmdAllExponents.Line.HalfPlane

/-!
# The Hilbert transform of the indicator function of an interval

For `a < b` the function `(i/π) (log (z - a) - log (z - b))` on the upper half-plane has the boundary
values `1_[a,b) + i H 1_[a,b)` with `H 1_[a,b) (x) = (1/π) log (|x - a| / |x - b|)`.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace HilbertUmdAllExponents.Line

/-- The Hilbert transform of the indicator function of `[a, b)`. -/
noncomputable def intervalH (a b x : ℝ) : ℝ := (Real.log (x - a) - Real.log (x - b)) / Real.pi

/-- The holomorphic function with boundary values `1_[a,b) + i H 1_[a,b)`. -/
noncomputable def intervalF (a b : ℝ) (z : ℂ) : ℂ :=
  Complex.I / Real.pi * (Complex.log (z - a) - Complex.log (z - b))

lemma memLp_three_of_integrable {f : ℝ → ℝ} (hf : AEStronglyMeasurable f)
    (h : Integrable fun x => |f x| ^ 3) : MemLp f 3 := by
  rw [← integrable_norm_rpow_iff hf (by simp) (by simp)]
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  exact (Real.rpow_natCast _ 3).symm

lemma memLp_weight : MemLp (fun x : ℝ => (√(1 + x ^ 2))⁻¹) 2 ∧
    MemLp (fun x : ℝ => (√(1 + x ^ 2))⁻¹) 3 := by
  have hc : Continuous fun x : ℝ => (√(1 + x ^ 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x => by positivity
  have h2 : ∀ x : ℝ, (√(1 + x ^ 2))⁻¹ ^ 2 = (1 + x ^ 2)⁻¹ := fun x => by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
    simpa only [h2] using integrable_inv_one_add_sq
  · refine memLp_three_of_integrable hc.aestronglyMeasurable ?_
    refine integrable_inv_one_add_sq.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    have h0 : 0 ≤ (√(1 + x ^ 2))⁻¹ := by positivity
    have h1 : (√(1 + x ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      rw [Real.one_le_sqrt]; nlinarith [sq_nonneg x])
    rw [abs_of_nonneg h0, Real.norm_of_nonneg (by positivity), pow_succ, h2]
    exact mul_le_of_le_one_right (by positivity) h1

lemma abs_log_cube_le {S u : ℝ} (hS : 1 ≤ S) (hu : 0 < |u|) (huS : |u| < S) :
    |Real.log u| ^ 3 ≤ (216 + S ^ 4) * |u| ^ (-(1 / 2) : ℝ) := by
  rw [← Real.log_abs]
  have hp : 0 < |u| ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hu _
  rcases le_total |u| 1 with h | h
  · have h1 := Real.abs_log_mul_self_rpow_lt |u| (1 / 6) hu h (by norm_num)
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu _)] at h1
    have h2 : |Real.log (|u|)| ≤ 6 * |u| ^ (-(1 / 6) : ℝ) := by
      rw [Real.rpow_neg hu.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu _)]
      linarith
    have h3 : (|u| ^ (-(1 / 6) : ℝ)) ^ 3 = |u| ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
    calc _ ≤ (6 * |u| ^ (-(1 / 6) : ℝ)) ^ 3 := by gcongr
      _ = 216 * |u| ^ (-(1 / 2) : ℝ) := by rw [mul_pow, h3]; norm_num
      _ ≤ _ := by gcongr; linarith [pow_nonneg (zero_le_one.trans hS) 4]
  · have h1 : |Real.log (|u|)| ≤ S := by
      rw [abs_of_nonneg (Real.log_nonneg h)]
      linarith [Real.log_le_sub_one_of_pos hu]
    have h2 : 1 ≤ S * |u| ^ (-(1 / 2) : ℝ) := by
      rw [Real.rpow_neg hu.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu _), one_mul]
      calc |u| ^ (1 / 2 : ℝ) ≤ |u| ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
        _ ≤ S := by rw [Real.rpow_one]; exact huS.le
    calc _ ≤ S ^ 3 := by gcongr
      _ ≤ S ^ 3 * (S * |u| ^ (-(1 / 2) : ℝ)) := le_mul_of_one_le_right (by positivity) h2
      _ = S ^ 4 * |u| ^ (-(1 / 2) : ℝ) := by ring
      _ ≤ _ := by gcongr; linarith

/-- The logarithm belongs to `L² ∩ L³` on bounded sets. -/
lemma memLp_log (a R : ℝ) :
    MemLp ((Ioo (-R) R).indicator fun x => |Real.log (x - a)|) 2 ∧
    MemLp ((Ioo (-R) R).indicator fun x => |Real.log (x - a)|) 3 := by
  have hm : Measurable fun x : ℝ => |Real.log (x - a)| := by fun_prop
  have h3 : MemLp ((Ioo (-R) R).indicator fun x => |Real.log (x - a)|) 3 := by
    refine memLp_three_of_integrable (hm.indicator measurableSet_Ioo).aestronglyMeasurable ?_
    set S : ℝ := |R| + |a| + 1 with hS
    have hS1 : 1 ≤ S := by have := abs_nonneg R; have := abs_nonneg a; linarith
    have h1 : IntegrableOn (fun u : ℝ => |Real.log u| ^ 3) (Metric.ball 0 S) := by
      refine integrableOn_ball_of_norm_le_rpow (C := 216 + S ^ 4) (α := 1 / 2) (by simp)
        (by simp; norm_num) ?_ (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with u hu h0
      rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      exact abs_log_cube_le hS1 (abs_pos.2 h0) (by simpa using hu)
    have h2 := ((integrable_indicator_iff measurableSet_ball).2 h1).comp_sub_right a
    refine h2.mono' ((hm.indicator measurableSet_Ioo).abs.pow_const 3).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hx : x ∈ Ioo (-R) R
    · have : x - a ∈ Metric.ball (0 : ℝ) S := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
        have h1 : |x| < |R| := (abs_lt.2 hx).trans_le (le_abs_self R)
        have := abs_sub x a
        linarith
      rw [indicator_of_mem hx, indicator_of_mem this, abs_abs]
    · rw [indicator_of_notMem hx]
      simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact indicator_nonneg (fun _ _ => by positivity) _
  refine ⟨?_, h3⟩
  rw [memLp_indicator_iff_restrict
    (measurableSet_Ioo : MeasurableSet (Ioo (-R) R)).nullMeasurableSet] at h3 ⊢
  exact h3.mono_exponent (by norm_num)

lemma log_ofReal_eq (r : ℝ) :
    Complex.log r = Real.log r + (if r < 0 then Real.pi else 0 : ℝ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp only [Complex.log_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    split_ifs with h
    · exact Complex.arg_ofReal_of_neg h
    · exact Complex.arg_ofReal_of_nonneg (not_lt.1 h)

lemma tendsto_log_line {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun y : ℝ => Complex.log (r + y * Complex.I)) (𝓝[>] 0) (𝓝 (Complex.log r)) := by
  have hc : Tendsto (fun y : ℝ => (r + y * Complex.I : ℂ)) (𝓝[>] 0) (𝓝 (r : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun y : ℝ => (r + y * Complex.I : ℂ) := by fun_prop
    simpa using this.tendsto 0
  rcases lt_or_gt_of_ne hr with h | h
  · have h1 := Complex.continuousWithinAt_log_of_re_neg_of_im_zero (z := (r : ℂ)) (by simpa using h)
      (by simp)
    refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hc, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa using (show (0 : ℝ) < y from hy).le
  · exact ((continuousAt_clog (by simp [Complex.slitPlane, h])).tendsto).comp hc

lemma abs_log_norm_le {u y S : ℝ} (hu : u ≠ 0) (hy : 0 ≤ y) (hS : |u| + y ≤ S) (hS1 : 1 ≤ S) :
    ‖Complex.log (u + y * Complex.I)‖ ≤ |Real.log u| + S + Real.pi := by
  have h1 : |u| ≤ ‖(u + y * Complex.I : ℂ)‖ := by
    simpa using Complex.abs_re_le_norm (u + y * Complex.I : ℂ)
  have h2 : ‖(u + y * Complex.I : ℂ)‖ ≤ S := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hy]
    exact hS
  have h0 : 0 < |u| := abs_pos.2 hu
  have h3 : |Real.log ‖(u + y * Complex.I : ℂ)‖| ≤ |Real.log u| + S := by
    have a1 := Real.log_le_log h0 h1
    have a2 := Real.log_le_sub_one_of_pos (h0.trans_le h1)
    rw [Real.log_abs] at a1
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log u)]
    · linarith [abs_nonneg (Real.log u)]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  exact add_le_add h3 (Complex.abs_arg_le_pi _)

lemma intervalF_decay (a b : ℝ) : ∀ z : ℂ, 0 < z.im → 2 * (|a| + |b| + 1) ≤ ‖z‖ →
    ‖intervalF a b z‖ ≤ (2 * |b - a|) / ‖z‖ := by
  intro z hz hR
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hR
  have hs : ∀ w ∈ segment ℝ (z - b) (z - a), 0 < w.im ∧ ‖z‖ / 2 ≤ ‖w‖ := by
    rintro w ⟨s, t, hs, ht, hst, rfl⟩
    have e : s • (z - b) + t • (z - a) = z - ((s * b + t * a : ℝ) : ℂ) := by
      have : (s : ℂ) + t = 1 := by exact_mod_cast hst
      rw [Complex.real_smul, Complex.real_smul]; push_cast
      linear_combination z * this
    rw [e]
    constructor
    · simpa using hz
    · have h1 := norm_sub_norm_le z ((s * b + t * a : ℝ) : ℂ)
      have h2 : ‖((s * b + t * a : ℝ) : ℂ)‖ ≤ |a| + |b| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
        nlinarith [abs_nonneg a, abs_nonneg b]
      linarith
  have h := (convex_segment (𝕜 := ℝ) (z - b) (z - a)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.log) (f' := fun w => w⁻¹) (C := 2 / ‖z‖) (fun w hw =>
      (Complex.hasDerivAt_log (Or.inr (hs w hw).1.ne')).hasDerivWithinAt) (fun w hw => by
        rw [norm_inv, inv_le_comm₀ (lt_of_lt_of_le (by positivity) (hs w hw).2) (by positivity),
          inv_div]
        exact (hs w hw).2) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  have e : ‖(z - a) - (z - b)‖ = |b - a| := by
    rw [show (z - a) - (z - b) = ((b - a : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]
  rw [e] at h
  rw [intervalF, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hpi : 1 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  calc _ ≤ 1 * (2 / ‖z‖ * |b - a|) := mul_le_mul hpi h (norm_nonneg _) zero_le_one
    _ = _ := by ring

/-- `1_[a,b) + i H 1_[a,b)` is a boundary value. -/
theorem isBoundaryValue_interval {a b : ℝ} (hab : a < b) :
    IsBoundaryValue (intervalF a b)
      (fun x => (((Ico a b).indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) + (intervalH a b x : ℂ) * Complex.I) where
  diff := by
    intro z hz
    have hz : 0 < z.im := hz
    have h1 : ∀ c : ℝ, z - c ∈ Complex.slitPlane := fun c => Or.inr (by simpa using hz.ne')
    exact (((differentiableAt_id.sub_const _).clog (h1 a)).sub
      ((differentiableAt_id.sub_const _).clog (h1 b))).const_mul _ |>.differentiableWithinAt
  decay := ⟨_, _, intervalF_decay a b⟩
  major := by
    set R : ℝ := 2 * (|a| + |b| + 1) with hR
    have hR1 : 1 ≤ R := by have := abs_nonneg a; have := abs_nonneg b; linarith
    set A : ℝ := 2 * |b - a| * 2 + (4 * R + 2 * Real.pi) * √(1 + R ^ 2) with hA
    have hpi := Real.pi_pos
    refine ⟨fun x => A * (√(1 + x ^ 2))⁻¹ + ((Ioo (-R) R).indicator (fun x => |Real.log (x - a)|) x +
      (Ioo (-R) R).indicator (fun x => |Real.log (x - b)|) x),
      (memLp_weight.1.const_mul A).add ((memLp_log a R).1.add (memLp_log b R).1),
      (memLp_weight.2.const_mul A).add ((memLp_log a R).2.add (memLp_log b R).2), ?_⟩
    filter_upwards [Measure.ae_ne volume a, Measure.ae_ne volume b] with x hxa hxb y hy
    have hw : 0 < √(1 + x ^ 2) := by positivity
    have hxn : |x| ≤ ‖(x + y * Complex.I : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (x + y * Complex.I : ℂ)
    by_cases hx : x ∈ Ioo (-R) R
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      have hx' : |x| < R := abs_lt.2 hx
      have e : ∀ c : ℝ, (x + y * Complex.I : ℂ) - c = ((x - c : ℝ) : ℂ) + y * Complex.I := fun c => by
        push_cast; ring
      have l : ∀ c : ℝ, x ≠ c → |c| ≤ |a| + |b| →
          ‖Complex.log ((x + y * Complex.I : ℂ) - c)‖ ≤ |Real.log (x - c)| + 2 * R + Real.pi := by
        intro c hc hcab
        rw [e]
        refine abs_log_norm_le (sub_ne_zero.2 hc) hy.1.le ?_ (by linarith)
        have := abs_sub x c
        linarith [hy.2]
      have l1 := l a hxa (by linarith [abs_nonneg b])
      have l2 := l b hxb (by linarith [abs_nonneg a])
      have l3 : 4 * R + 2 * Real.pi ≤ A * (√(1 + x ^ 2))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hw]
        have : √(1 + x ^ 2) ≤ √(1 + R ^ 2) := Real.sqrt_le_sqrt (by
          have := sq_le_sq' (by linarith [hx.1]) hx.2.le; linarith)
        calc _ ≤ (4 * R + 2 * Real.pi) * √(1 + R ^ 2) := by gcongr
          _ ≤ A := by have := abs_nonneg (b - a); linarith
      rw [intervalF, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg hpi.le]
      have hpi1 : 1 / Real.pi ≤ 1 := by
        rw [div_le_one hpi]; linarith [Real.pi_gt_three]
      calc _ ≤ 1 * ‖Complex.log ((x + y * Complex.I : ℂ) - a) -
            Complex.log ((x + y * Complex.I : ℂ) - b)‖ := by gcongr
        _ ≤ ‖Complex.log ((x + y * Complex.I : ℂ) - a)‖ +
            ‖Complex.log ((x + y * Complex.I : ℂ) - b)‖ := by rw [one_mul]; exact norm_sub_le _ _
        _ ≤ _ := by linarith
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, add_zero, add_zero]
      have hx' : R ≤ |x| := by
        by_contra h; push Not at h; exact hx (abs_lt.1 h)
      have h1 := intervalF_decay a b (x + y * Complex.I) (by simpa using hy.1) (hx'.trans hxn)
      refine h1.trans ?_
      have hx0 : 0 < |x| := by linarith
      calc _ ≤ 2 * |b - a| / |x| := by gcongr
        _ ≤ 2 * |b - a| * 2 * (√(1 + x ^ 2))⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ hx0 hw]
          have : √(1 + x ^ 2) ≤ 2 * |x| := by
            rw [Real.sqrt_le_left (by positivity), mul_pow, sq_abs]
            have : 1 ≤ |x| := hR1.trans hx'
            nlinarith [sq_abs x]
          calc _ ≤ 2 * |b - a| * (2 * |x|) := by gcongr
            _ = _ := by ring
        _ ≤ _ := by
          gcongr
          rw [hA]
          have : 0 ≤ (4 * R + 2 * Real.pi) * √(1 + R ^ 2) := by positivity
          linarith
  lim := by
    filter_upwards [Measure.ae_ne volume a, Measure.ae_ne volume b] with x hxa hxb
    have e : ∀ c : ℝ, (fun y : ℝ => Complex.log ((x + y * Complex.I : ℂ) - c)) =
        fun y : ℝ => Complex.log (((x - c : ℝ) : ℂ) + y * Complex.I) := fun c => by
      ext y; congr 1; push_cast; ring
    have h1 : ∀ c : ℝ, x ≠ c → Tendsto (fun y : ℝ => Complex.log ((x + y * Complex.I : ℂ) - c))
        (𝓝[>] 0) (𝓝 (Complex.log ((x - c : ℝ) : ℂ))) := fun c hc => by
      rw [e]; exact tendsto_log_line (sub_ne_zero.2 hc)
    have h2 := ((h1 a hxa).sub (h1 b hxb)).const_mul (Complex.I / Real.pi)
    refine h2.trans (le_of_eq (congrArg 𝓝 ?_))
    rw [log_ofReal_eq, log_ofReal_eq, intervalH, indicator_apply]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI := Complex.I_mul_I
    by_cases h1 : x < a
    · rw [ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_right (fun h => by linarith [h.1])]
      push_cast; field_simp; ring
    · by_cases h2 : x < b
      · rw [ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_left ⟨not_lt.1 h1, h2⟩]
        push_cast; field_simp
        linear_combination (-(Real.pi : ℂ)) * hI
      · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (fun h => h2 h.2)]
        push_cast; field_simp; ring

end HilbertUmdAllExponents.Line
