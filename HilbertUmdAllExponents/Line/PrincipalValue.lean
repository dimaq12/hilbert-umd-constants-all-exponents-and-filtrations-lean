import HilbertUmdAllExponents.Line.StepModel

/-!
# The Hilbert transform on `C¹` functions with compact support

The Hilbert transform is defined as a principal value for functions with values in a normed space.
For `C¹` functions with compact support the limit exists at every point.  For real-valued functions
of this kind it is shown to satisfy `∫_c^d Hf = -∫ f H1_[c,d)`, which characterises it in `L²`.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace HilbertUmdAllExponents.Line

section Vector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The truncated integral `(1/π) ∫_{|x-y|>ε} f(y)/(x-y) dy`. -/
noncomputable def truncatedH (f : ℝ → E) (ε x : ℝ) : E :=
  Real.pi⁻¹ • ∫ y in {y : ℝ | ε < |x - y|}, (x - y)⁻¹ • f y

/-- The Hilbert transform, `Hf(x) = lim_{ε → 0+} (1/π) ∫_{|x-y|>ε} f(y)/(x-y) dy`. -/
noncomputable def hilbertTransform (f : ℝ → E) (x : ℝ) : E :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε => truncatedH f ε x

/-- The symmetrised integrand. -/
noncomputable def oddQuotient (f : ℝ → E) (x t : ℝ) : E := t⁻¹ • (f (x - t) - f (x + t))

/-- A constant which bounds a function and its difference quotients, and a radius of its support. -/
structure Tame (f : ℝ → E) (L R : ℝ) : Prop where
  cont : Continuous f
  L_nonneg : 0 ≤ L
  one_le_R : 1 ≤ R
  bound : ∀ x, ‖f x‖ ≤ L
  lip : ∀ x y, ‖f x - f y‖ ≤ L * |x - y|
  supp : ∀ x, R ≤ |x| → f x = 0

lemma exists_tame {f : ℝ → E} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    ∃ L R, Tame f L R := by
  obtain ⟨K, hK⟩ := hf.lipschitzWith_of_hasCompactSupport hs (by simp)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hf.continuous
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_ball 0
  refine ⟨max K C, max R 1, hf.continuous, le_max_of_le_left K.2, le_max_right _ _, fun x =>
    (hC x).trans (le_max_right _ _), fun x y => ?_, fun x hx => ?_⟩
  · have := hK.dist_le_mul x y
    rw [dist_eq_norm, Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · by_contra h
    have := hR (subset_tsupport f h)
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at this
    exact absurd ((le_max_left _ _).trans hx) (not_le.2 this)

namespace Tame

variable {f : ℝ → E} {L R : ℝ} (hf : Tame f L R)
include hf

lemma quot_zero {x t : ℝ} (ht : |x| + R ≤ t) : oddQuotient f x t = 0 := by
  have h1 := abs_nonneg x
  have h2 := hf.one_le_R
  have h3 := neg_abs_le x
  have h4 := le_abs_self x
  rw [oddQuotient, hf.supp (x - t) (by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)),
    hf.supp (x + t) (le_trans (by linarith) (le_abs_self _)), sub_zero, smul_zero]

lemma quot_le {x t : ℝ} (ht : 0 < t) : ‖oddQuotient f x t‖ ≤ 2 * L := by
  have := hf.lip (x - t) (x + t)
  rw [show x - t - (x + t) = -(2 * t) by ring, abs_neg, abs_of_pos (by linarith)] at this
  rw [oddQuotient, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_le_iff₀ ht]
  linarith

lemma quot_measurable (x : ℝ) : AEStronglyMeasurable (oddQuotient f x) (volume.restrict (Ioi 0)) := by
  have := hf.cont
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine ContinuousOn.smul (continuousOn_id.inv₀ fun t ht => (ne_of_gt ht)) ?_
  exact Continuous.continuousOn (by fun_prop)

lemma quot_integrable (x : ℝ) : IntegrableOn (oddQuotient f x) (Ioi 0) := by
  have h : IntegrableOn (fun t => (Ioo 0 (|x| + R)).indicator (fun _ => 2 * L) t) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))).integrableOn
  refine h.mono' (hf.quot_measurable x) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  by_cases h : t < |x| + R
  · rw [indicator_of_mem (show t ∈ Ioo 0 (|x| + R) from ⟨ht, h⟩)]
    exact hf.quot_le ht
  · rw [hf.quot_zero (not_lt.1 h), norm_zero]
    exact indicator_nonneg (fun _ _ => by linarith [hf.L_nonneg]) _

lemma truncated_eq {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    truncatedH f ε x = Real.pi⁻¹ • ∫ t in Ioi ε, oddQuotient f x t := by
  have hc := hf.cont
  have key : ∀ s : ℝ, (∀ t, |s * t| = |t|) → IntegrableOn (fun t => t⁻¹ • f (x + s * t)) (Ioi ε) := by
    intro s hs
    have h : IntegrableOn (fun t => (Ioo 0 (|x| + R)).indicator (fun _ => ε⁻¹ * L) t) (Ioi ε) :=
      ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))).integrableOn
    refine h.mono' (ContinuousOn.aestronglyMeasurable (ContinuousOn.smul (continuousOn_id.inv₀
      fun t ht => (hε.trans ht).ne') (Continuous.continuousOn (by fun_prop))) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hε.trans ht
    by_cases h : t < |x| + R
    · rw [indicator_of_mem (show t ∈ Ioo 0 (|x| + R) from ⟨ht0, h⟩), norm_smul, norm_inv,
        Real.norm_of_nonneg ht0.le]
      have : t⁻¹ ≤ ε⁻¹ := inv_anti₀ hε (le_of_lt ht)
      exact mul_le_mul this (hf.bound _) (norm_nonneg _) (by positivity)
    · rw [hf.supp, smul_zero, norm_zero]
      · exact indicator_nonneg (fun _ _ => by have := hf.L_nonneg; positivity) _
      · have h1 := abs_sub_abs_le_abs_sub (s * t) (-x)
        rw [hs, abs_neg, abs_of_pos ht0, sub_neg_eq_add, add_comm] at h1
        linarith
  have k1 := key (-1) (fun t => by simp)
  have k2 := key 1 (fun t => by simp)
  rw [truncatedH]
  congr 1
  have e1 : ∫ y in {y : ℝ | ε < |x - y|}, (x - y)⁻¹ • f y =
      ∫ t in {t : ℝ | ε < |t|}, t⁻¹ • f (x - t) := by
    have hm1 : MeasurableSet {y : ℝ | ε < |x - y|} := measurableSet_lt (by fun_prop) (by fun_prop)
    have hm2 : MeasurableSet {t : ℝ | ε < |t|} := measurableSet_lt (by fun_prop) (by fun_prop)
    rw [← integral_indicator hm1, ← integral_indicator hm2, ← integral_sub_left_eq_self _ volume x]
    congr 1; ext t
    by_cases h : ε < |t|
    · rw [indicator_of_mem (by simpa using h), indicator_of_mem (by simpa using h)]; simp
    · rw [indicator_of_notMem (by simpa using h), indicator_of_notMem (by simpa using h)]
  have e2 : {t : ℝ | ε < |t|} = Ioi ε ∪ Iio (-ε) := by
    ext t; simp only [mem_ofPred_eq, lt_abs, mem_union, mem_Ioi, mem_Iio]
    exact or_congr Iff.rfl ⟨fun h => by linarith, fun h => by linarith⟩
  have e3 : ∀ g : ℝ → E, ∫ t in Iio (-ε), g t = ∫ t in Ioi ε, g (-t) := fun g => by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
  have i2 : IntegrableOn (fun t => t⁻¹ • f (x - t)) (Iio (-ε)) := by
    have h : IntegrableOn (fun t => -(t⁻¹ • f (x + 1 * t))) (Ioi (- -ε)) := by
      rw [neg_neg]; exact k2.neg
    refine h.comp_neg_Iio.congr_fun (fun t _ => ?_) measurableSet_Iio
    simp [inv_neg, sub_eq_add_neg]
  rw [e1, e2, setIntegral_union (disjoint_left.2 fun t h1 h2 => by
      simp only [mem_Ioi, mem_Iio] at h1 h2; linarith) measurableSet_Iio
    (k1.congr_fun (fun t _ => by simp [sub_eq_add_neg]) measurableSet_Ioi) i2, e3,
    ← integral_add (k1.congr_fun (fun t _ => by simp [sub_eq_add_neg]) measurableSet_Ioi)
      ((k2.neg).congr_fun (fun t _ => by simp [inv_neg]) measurableSet_Ioi)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [oddQuotient, inv_neg, neg_smul, sub_neg_eq_add, smul_sub]
  exact (sub_eq_add_neg _ _).symm

/-- The principal value exists at every point. -/
theorem tendsto (x : ℝ) : Tendsto (fun ε => truncatedH f ε x) (𝓝[>] 0)
    (𝓝 (Real.pi⁻¹ • ∫ t in Ioi 0, oddQuotient f x t)) := by
  have h : Tendsto (fun ε => ∫ t in Ioi (0 : ℝ), (Ioi ε).indicator (oddQuotient f x) t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi 0, oddQuotient f x t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖oddQuotient f x t‖)
      (Eventually.of_forall fun ε => (hf.quot_measurable x).indicator measurableSet_Ioi)
      (Eventually.of_forall fun ε => ae_of_all _ fun t => norm_indicator_le_norm_self _ _)
      (hf.quot_integrable x).norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < t from ht))] with ε hε
    rw [indicator_of_mem (show t ∈ Ioi ε from hε)]
  refine (h.const_smul Real.pi⁻¹).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  rw [hf.truncated_eq hε, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
    sup_eq_right.2 hε.le]

lemma hilbert_eq (x : ℝ) : hilbertTransform f x = Real.pi⁻¹ • ∫ t in Ioi 0, oddQuotient f x t :=
  (hf.tendsto x).limUnder_eq

lemma quot_measurable_pair : StronglyMeasurable (Function.uncurry (oddQuotient f)) := by
  have hc := hf.cont
  have h1 : Continuous fun p : ℝ × ℝ => f (p.1 - p.2) - f (p.1 + p.2) := by fun_prop
  exact (measurable_snd.inv.stronglyMeasurable).smul h1.stronglyMeasurable

lemma hilbert_measurable : StronglyMeasurable (hilbertTransform f) := by
  have h := (hf.quot_measurable_pair.integral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))).const_smul
    Real.pi⁻¹
  refine (congrArg StronglyMeasurable ?_).mp h
  ext x
  rw [hf.hilbert_eq]; rfl

/-- The Hilbert transform is bounded by a multiple of `(1 + x²)^{-1/2}`. -/
lemma hilbert_decay (x : ℝ) : ‖hilbertTransform f x‖ ≤ 24 * L * R ^ 2 * (√(1 + x ^ 2))⁻¹ := by
  have hL := hf.L_nonneg
  have hR := hf.one_le_R
  have hw : 0 < √(1 + x ^ 2) := by positivity
  have hpi : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hint : ∀ (s : Set ℝ) (M ℓ : ℝ), MeasurableSet s → 0 ≤ M → volume s ≤ ENNReal.ofReal ℓ → 0 ≤ ℓ →
      (∀ t ∈ Ioi (0 : ℝ), t ∉ s → oddQuotient f x t = 0) →
      (∀ t ∈ s, 0 < t → ‖oddQuotient f x t‖ ≤ M) → ‖hilbertTransform f x‖ ≤ M * ℓ := by
    intro s M ℓ hs hM hsv hℓ h0 h1
    rw [hf.hilbert_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (norm_nonneg _) hpi).trans ?_
    have hfin : volume s < ∞ := hsv.trans_lt ENNReal.ofReal_lt_top
    have : ‖∫ t in Ioi 0, oddQuotient f x t‖ ≤ ∫ t in Ioi (0 : ℝ), s.indicator (fun _ => M) t := by
      refine norm_integral_le_of_norm_le ((integrable_indicator_iff hs).2
        (integrableOn_const hfin.ne)).integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      by_cases hts : t ∈ s
      · rw [indicator_of_mem hts]; exact h1 t hts ht
      · rw [indicator_of_notMem hts, h0 t ht hts, norm_zero]
    refine this.trans ?_
    refine (setIntegral_le_integral ((integrable_indicator_iff hs).2 (integrableOn_const hfin.ne))
      (ae_of_all _ fun t => indicator_nonneg (fun _ _ => hM) t)).trans ?_
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hℓ hsv) hM
  rcases le_total |x| (2 * R) with hx | hx
  · have h1 := hint (Ioo 0 (3 * R)) (2 * L) (3 * R) measurableSet_Ioo (by positivity) (by simp)
      (by positivity) (fun t ht hts => hf.quot_zero (by
        by_contra h; push Not at h; exact hts ⟨ht, by linarith⟩)) (fun t _ ht => hf.quot_le ht)
    refine h1.trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ hw]
    have h2 : √(1 + x ^ 2) ≤ 4 * R := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_abs x, abs_nonneg x]
    calc _ ≤ 2 * L * (3 * R) * (4 * R) := by gcongr
      _ = _ := by ring
  · have hx0 : 0 < |x| := by linarith
    have h1 := hint (Icc (|x| - R) (|x| + R)) (4 * L / |x|) (2 * R) measurableSet_Icc (by positivity)
      (by rw [Real.volume_Icc]; apply le_of_eq; congr 1; ring) (by positivity) (fun t ht hts => by
        have ht : 0 < t := ht
        by_cases h : |x| + R ≤ t
        · exact hf.quot_zero h
        · have h2 : t < |x| - R := by
            by_contra h3; push Not at h h3; exact hts ⟨h3, h.le⟩
          have a1 : R ≤ |x - t| := by
            have := abs_sub_abs_le_abs_sub x t; rw [abs_of_pos ht] at this; linarith
          have a2 : R ≤ |x + t| := by
            have := abs_sub_abs_le_abs_sub x (-t)
            rw [abs_neg, abs_of_pos ht, sub_neg_eq_add] at this; linarith
          rw [oddQuotient, hf.supp _ a1, hf.supp _ a2, sub_zero, smul_zero])
      (fun t hts ht => by
        rw [oddQuotient, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_le_iff₀ ht]
        have a1 : ‖f (x - t) - f (x + t)‖ ≤ 2 * L :=
          (norm_sub_le _ _).trans (by linarith [hf.bound (x - t), hf.bound (x + t)])
        refine a1.trans ?_
        have a2 : |x| / 2 ≤ t := by linarith [hts.1]
        calc 2 * L = |x| / 2 * (4 * L / |x|) := by field_simp; ring
          _ ≤ _ := by gcongr)
    refine h1.trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ hw]
    have h2 : √(1 + x ^ 2) ≤ 2 * |x| := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_abs x]
    calc _ ≤ 4 * L / |x| * (2 * R) * (2 * |x|) := by gcongr
      _ = 16 * L * R := by field_simp; ring
      _ ≤ _ := by nlinarith [mul_nonneg hL (by linarith : 0 ≤ R), mul_nonneg hL (sq_nonneg R),
          mul_nonneg (mul_nonneg hL (by linarith : 0 ≤ R)) (by linarith : 0 ≤ R - 1)]

lemma memLp_self : MemLp f 2 := by
  have hs : HasCompactSupport f := HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
    fun x hx => hf.supp x (by
      by_contra h; push Not at h; exact hx ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩)
  exact hf.cont.memLp_of_hasCompactSupport hs

lemma hilbert_memLp : MemLp (hilbertTransform f) 2 :=
  (memLp_weight.1.const_mul _).mono' hf.hilbert_measurable.aestronglyMeasurable
    (ae_of_all _ hf.hilbert_decay)

/-- The Hilbert transform commutes with continuous linear maps. -/
lemma hilbert_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]
    [CompleteSpace F] (T : E →L[ℝ] F) {L' R' : ℝ} (hT : Tame (fun x => T (f x)) L' R') (x : ℝ) :
    hilbertTransform (fun x => T (f x)) x = T (hilbertTransform f x) := by
  rw [hT.hilbert_eq, hf.hilbert_eq, map_smul, ← T.integral_comp_comm (hf.quot_integrable x)]
  congr 2; ext t; simp [oddQuotient]

end Tame

end Vector

/-- The integral of the symmetrised indicator function is a logarithm. -/
lemma integral_indicator_quot {c d y : ℝ} (hcd : c < d) (hc : y ≠ c) (hd : y ≠ d) :
    ∫ t in Ioi (0 : ℝ), t⁻¹ * ((Ico c d).indicator (fun _ => (1 : ℝ)) (y + t) -
      (Ico c d).indicator (fun _ => (1 : ℝ)) (y - t)) = -(Real.pi * intervalH c d y) := by
  have hR : ∀ u v : ℝ, 0 < u → u ≤ v → ∫ t in Ico u v, t⁻¹ = Real.log v - Real.log u := by
    intro u v hu huv
    rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le huv,
      integral_inv_of_pos hu (hu.trans_le huv), Real.log_div (hu.trans_le huv).ne' hu.ne']
  have hgoal : -(Real.pi * intervalH c d y) = Real.log (y - d) - Real.log (y - c) := by
    rw [intervalH, mul_div_cancel₀ _ Real.pi_ne_zero]; ring
  have l1 : Real.log (y - d) = Real.log (d - y) := by rw [← Real.log_neg_eq_log, neg_sub]
  have l2 : Real.log (y - c) = Real.log (c - y) := by rw [← Real.log_neg_eq_log, neg_sub]
  have red : ∀ (s : ℝ) (u v : ℝ), 0 < u → u ≤ v → (∀ t ∈ Ioi (0 : ℝ),
      t ≠ v → t ≠ u → t⁻¹ * ((Ico c d).indicator (fun _ => (1 : ℝ)) (y + t) -
      (Ico c d).indicator (fun _ => (1 : ℝ)) (y - t)) =
      s * (Ico u v).indicator (fun t => t⁻¹) t) →
      ∫ t in Ioi (0 : ℝ), t⁻¹ * ((Ico c d).indicator (fun _ => (1 : ℝ)) (y + t) -
      (Ico c d).indicator (fun _ => (1 : ℝ)) (y - t)) = s * (Real.log v - Real.log u) := by
    intro s u v hu huv h
    rw [setIntegral_congr_ae measurableSet_Ioi (g := fun t => s * (Ico u v).indicator (fun t => t⁻¹) t)
      (by filter_upwards [Measure.ae_ne volume v, Measure.ae_ne volume u] with t h1 h2 ht
          using h t ht h1 h2), integral_const_mul, setIntegral_indicator measurableSet_Ico,
      inter_eq_right.2 (fun t (ht : t ∈ Ico u v) => show (0 : ℝ) < t from lt_of_lt_of_le hu ht.1), hR u v hu huv]
  rw [hgoal]
  have ind : ∀ z : ℝ, (Ico c d).indicator (fun _ => (1 : ℝ)) z = if c ≤ z ∧ z < d then 1 else 0 :=
    fun z => by rw [indicator_apply]; rfl
  rcases lt_or_gt_of_ne hc with h1 | h1
  · rw [l1, l2, red 1 (c - y) (d - y) (by linarith) (by linarith), one_mul]
    intro t ht _ _
    have ht : 0 < t := ht
    rw [ind, ind, indicator_apply]
    simp only [mem_Ico]
    split_ifs <;> first | simp; done | (exfalso; grind)
  · rcases lt_or_gt_of_ne hd with h2 | h2
    · rw [l1]
      rcases le_total (y - c) (d - y) with h3 | h3
      · rw [red 1 (y - c) (d - y) (by linarith) h3, one_mul]
        intro t ht _ _
        have ht : 0 < t := ht
        rw [ind, ind, indicator_apply]
        simp only [mem_Ico]
        split_ifs <;> first | simp; done | (exfalso; grind)
      · rw [red (-1) (d - y) (y - c) (by linarith) h3]
        · ring
        intro t ht _ _
        have ht : 0 < t := ht
        rw [ind, ind, indicator_apply]
        simp only [mem_Ico]
        split_ifs <;> first | simp; done | (exfalso; grind)
    · rw [red (-1) (y - d) (y - c) (by linarith) (by linarith)]
      · ring
      intro t ht _ _
      have ht : 0 < t := ht
      rw [ind, ind, indicator_apply]
      simp only [mem_Ico]
      split_ifs <;> first | simp; done | (exfalso; grind)

/-- The integral of `Hf` over an interval. -/
theorem Tame.integral_interval {f : ℝ → ℝ} {L R : ℝ} (hf : Tame f L R) {c d : ℝ} (hcd : c < d) :
    ∫ x in Ico c d, hilbertTransform f x = -∫ y, f y * intervalH c d y := by
  have hL := hf.L_nonneg
  have hR1 := hf.one_le_R
  have hpi := Real.pi_ne_zero
  set χ : ℝ → ℝ := (Ico c d).indicator (fun _ => (1 : ℝ)) with hχ
  have hχm : Measurable χ := measurable_const.indicator measurableSet_Ico
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  have hχ1 : ∀ x, χ x ≤ 1 := fun x => indicator_le_self' (fun _ _ => zero_le_one) x
  have hχi : Integrable χ := (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
  have hfi : Integrable f := by
    have hs : HasCompactSupport f := HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
      fun x hx => hf.supp x (by
        by_contra h; push Not at h; exact hx ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩)
    exact hf.cont.integrable_of_hasCompactSupport hs
  -- first exchange of integrals
  set M : ℝ := |c| + |d| + R with hM
  have hG1 : Integrable (Function.uncurry fun (x t : ℝ) => χ x * oddQuotient f x t)
      (volume.prod (volume.restrict (Ioi 0))) := by
    have hdom : Integrable (fun p : ℝ × ℝ => χ p.1 * (Ioo 0 M).indicator (fun _ => 2 * L) p.2)
        (volume.prod (volume.restrict (Ioi 0))) :=
      hχi.mul_prod (((integrable_indicator_iff measurableSet_Ioo).2
        (integrableOn_const (by simp))).integrableOn)
    refine hdom.mono' (((hχm.comp measurable_fst).stronglyMeasurable.mul
      hf.quot_measurable_pair).aestronglyMeasurable) ?_
    have hpos : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioi 0))), 0 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hpos] with p hp
    simp only [Function.uncurry]
    rw [norm_mul, Real.norm_of_nonneg (hχ0 _)]
    by_cases hx : p.1 ∈ Ico c d
    · refine mul_le_mul_of_nonneg_left ?_ (hχ0 _)
      by_cases ht : p.2 < M
      · rw [indicator_of_mem (show p.2 ∈ Ioo 0 M from ⟨hp, ht⟩)]; exact hf.quot_le hp
      · have : |p.1| ≤ |c| + |d| := by
          rw [abs_le]
          constructor
          · linarith [hx.1, neg_abs_le c, abs_nonneg d]
          · linarith [hx.2, le_abs_self d, abs_nonneg c]
        rw [hf.quot_zero (by linarith [not_lt.1 ht]), norm_zero]
        exact indicator_nonneg (fun _ _ => by linarith) _
    · have : χ p.1 = 0 := indicator_of_notMem hx _
      rw [this, zero_mul, zero_mul]
  -- second exchange
  have hG2 : Integrable (Function.uncurry fun (t y : ℝ) => f y * (t⁻¹ * (χ (y + t) - χ (y - t))))
      ((volume.restrict (Ioi 0)).prod volume) := by
    have hm : Measurable (Function.uncurry fun (t y : ℝ) => f y * (t⁻¹ * (χ (y + t) - χ (y - t)))) := by
      have := hf.cont.measurable
      simp only [Function.uncurry_def]; fun_prop
    have hsec : ∀ t : ℝ, Integrable fun y => f y * (t⁻¹ * (χ (y + t) - χ (y - t))) := fun t => by
      refine (((hχi.comp_add_right t).sub (hχi.comp_sub_right t)).const_mul t⁻¹).bdd_mul
        (c := L) hf.cont.aestronglyMeasurable (ae_of_all _ hf.bound)
    have habs : ∀ t : ℝ, 0 < t → ∫ y, |χ (y + t) - χ (y - t)| ≤ 4 * t := by
      intro t ht
      have h1 : ∀ y, |χ (y + t) - χ (y - t)| ≤ (Icc (c - t) (c + t)).indicator (fun _ => (1 : ℝ)) y +
          (Icc (d - t) (d + t)).indicator (fun _ => (1 : ℝ)) y := by
        intro y
        simp only [hχ, indicator_apply, mem_Ico, mem_Icc]
        split_ifs <;> first | (norm_num; done) | (exfalso; grind)
      have i1 : ∀ u v : ℝ, Integrable ((Icc u v).indicator fun _ => (1 : ℝ)) := fun u v =>
        (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
      have i2 : ∀ u : ℝ, ∫ y, (Icc (u - t) (u + t)).indicator (fun _ => (1 : ℝ)) y = 2 * t := fun u => by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
      refine (integral_mono ((hχi.comp_add_right t).sub (hχi.comp_sub_right t)).abs
        ((i1 _ _).add (i1 _ _)) h1).trans (le_of_eq ?_)
      simp only [Pi.add_apply]
      rw [integral_add (i1 _ _) (i1 _ _), i2, i2]; ring
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun t => hsec t, ?_⟩
    have hdom : IntegrableOn (fun t => (Ioo 0 (M + 1)).indicator (fun _ => 4 * L) t) (Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))).integrableOn
    refine hdom.mono' (hm.norm.stronglyMeasurable.integral_prod_right (ν := volume)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : 0 < t := ht
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    simp only [Function.uncurry]
    by_cases htM : t < M + 1
    · rw [indicator_of_mem (show t ∈ Ioo 0 (M + 1) from ⟨ht, htM⟩)]
      calc ∫ y, ‖f y * (t⁻¹ * (χ (y + t) - χ (y - t)))‖
          ≤ ∫ y, L * t⁻¹ * |χ (y + t) - χ (y - t)| := by
            refine integral_mono (hsec t).norm (((hχi.comp_add_right t).sub
              (hχi.comp_sub_right t)).abs.const_mul _) fun y => ?_
            simp only [norm_mul, norm_inv, Real.norm_of_nonneg ht.le, Real.norm_eq_abs]
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (hf.bound y) (by positivity)
        _ ≤ L * t⁻¹ * (4 * t) := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (habs t ht) (by positivity)
        _ = 4 * L := by field_simp
    · rw [indicator_of_notMem (fun h : t ∈ Ioo 0 (M + 1) => htM h.2)]
      refine le_of_eq (integral_eq_zero_of_ae (ae_of_all _ fun y => ?_))
      simp only [Pi.zero_apply, norm_eq_zero]
      by_cases hy : R ≤ |y|
      · rw [hf.supp y hy, zero_mul]
      · have hy := abs_lt.1 (not_le.1 hy)
        have e1 : χ (y + t) = 0 := indicator_of_notMem (fun h : y + t ∈ Ico c d => by
          have := h.2; linarith [le_abs_self d, abs_nonneg c, not_lt.1 htM]) _
        have e2 : χ (y - t) = 0 := indicator_of_notMem (fun h : y - t ∈ Ico c d => by
          have := h.1; linarith [neg_abs_le c, abs_nonneg d, not_lt.1 htM]) _
        rw [e1, e2, sub_zero, mul_zero, mul_zero]
  have s1 : ∫ x in Ico c d, hilbertTransform f x =
      Real.pi⁻¹ * ∫ x, ∫ t in Ioi (0 : ℝ), χ x * oddQuotient f x t := by
    rw [← integral_indicator measurableSet_Ico, ← integral_const_mul]
    congr 1; ext x
    rw [integral_const_mul]
    by_cases hx : x ∈ Ico c d
    · rw [indicator_of_mem hx, hf.hilbert_eq, hχ, indicator_of_mem hx, one_mul, smul_eq_mul]
    · rw [indicator_of_notMem hx, hχ, indicator_of_notMem hx, zero_mul, mul_zero]
  have s2 : ∀ t : ℝ, ∫ x, χ x * oddQuotient f x t =
      ∫ y, f y * (t⁻¹ * (χ (y + t) - χ (y - t))) := fun t => by
    have j1 : Integrable fun x => χ x * f (x - t) :=
      hχi.mul_bdd (c := L) (by have := hf.cont; fun_prop) (ae_of_all _ fun x => hf.bound _)
    have j2 : Integrable fun x => χ x * f (x + t) :=
      hχi.mul_bdd (c := L) (by have := hf.cont; fun_prop) (ae_of_all _ fun x => hf.bound _)
    have j3 : Integrable fun y => χ (y + t) * f y := by simpa using j1.comp_add_right t
    have j4 : Integrable fun y => χ (y - t) * f y := by simpa using j2.comp_sub_right t
    have k1 : ∫ x, χ x * f (x - t) = ∫ y, χ (y + t) * f y := by
      rw [← integral_add_right_eq_self _ t]; simp
    have k2 : ∫ x, χ x * f (x + t) = ∫ y, χ (y - t) * f y := by
      rw [← integral_sub_right_eq_self _ t]; simp
    calc _ = t⁻¹ * ((∫ x, χ x * f (x - t)) - ∫ x, χ x * f (x + t)) := by
          rw [← integral_sub j1 j2, ← integral_const_mul]
          congr 1; ext x; simp only [oddQuotient, smul_eq_mul]; ring
      _ = _ := by
          rw [k1, k2, ← integral_sub j3 j4, ← integral_const_mul]
          congr 1; ext y; ring
  rw [s1, integral_integral_swap hG1]
  simp only [s2]
  rw [integral_integral_swap hG2, ← integral_neg, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume c, Measure.ae_ne volume d] with y h1 h2
  rw [integral_const_mul, integral_indicator_quot hcd h1 h2]
  field_simp

end HilbertUmdAllExponents.Line
