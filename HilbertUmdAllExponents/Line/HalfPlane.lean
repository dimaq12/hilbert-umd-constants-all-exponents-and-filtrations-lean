import Mathlib

/-!
# Integrals of products of boundary values of holomorphic functions

A function on the upper half-plane that is holomorphic and decays like `1/|z|`, and whose traces on
horizontal lines are dominated by a function in `L² ∩ L³`, has boundary values with the property that
the integral over the line of the product of any two and of any three such functions vanishes.
-/

open MeasureTheory Filter Set Complex
open scoped Topology ENNReal

namespace HilbertUmdAllExponents.Line

/-- The integral over a horizontal line of a holomorphic function with quadratic decay vanishes. -/
lemma integral_line_eq_zero {G : ℂ → ℂ} (hd : DifferentiableOn ℂ G {z | 0 < z.im}) {C R₀ : ℝ}
    (hC : ∀ z : ℂ, 0 < z.im → R₀ ≤ ‖z‖ → ‖G z‖ ≤ C / ‖z‖ ^ 2) {y : ℝ} (hy : 0 < y)
    (hi : Integrable fun x : ℝ => G (x + y * I)) : ∫ x : ℝ, G (x + y * I) = 0 := by
  have h1 := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have hC0 : 0 ≤ C := by
    have h := hC ((max R₀ 1 : ℝ) * I) (by simp) (by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
      exact (le_max_left _ _).trans (le_abs_self _))
    have h2 := (norm_nonneg _).trans h
    by_contra hneg
    push Not at hneg
    have : C / ‖((max R₀ 1 : ℝ) : ℂ) * I‖ ^ 2 < 0 := div_neg_of_neg_of_pos hneg (by
      have : (max R₀ 1 : ℝ) ≠ 0 := by positivity
      have : ((max R₀ 1 : ℝ) : ℂ) * I ≠ 0 := by
        simpa using this
      positivity)
    linarith
  have h2 : ∀ᶠ R : ℝ in atTop, ‖∫ x : ℝ in (-R)..R, G (x + y * I)‖ ≤ 4 * C / R := by
    filter_upwards [eventually_ge_atTop (max R₀ 1)] with R hR
    have hR0 : R₀ ≤ R := (le_max_left _ _).trans hR
    have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
    have hRp : 0 < R := by linarith
    have key : ∀ z : ℂ, 0 < z.im → R ≤ ‖z‖ → ‖G z‖ ≤ C / R ^ 2 := fun z hz hzR =>
      (hC z hz (hR0.trans hzR)).trans (by gcongr)
    have hrect := integral_boundary_rect_eq_zero_of_differentiableOn G
      ((-R : ℝ) + y * I) ((R : ℝ) + (y + R : ℝ) * I) (hd.mono fun z hz => by
        have : z.im ∈ uIcc y (y + R) := by simpa using hz.2
        rw [uIcc_of_le (by linarith)] at this
        exact lt_of_lt_of_le hy this.1)
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one,
      zero_add, add_zero, sub_zero, zero_mul] at hrect
    have t1 : ‖∫ x : ℝ in (-R)..R, G (x + (y + R : ℝ) * I)‖ ≤ C / R ^ 2 * |R - -R| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => key _ (by simp; linarith) (by
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, mul_one, mul_zero, add_zero,
          zero_add]
        rw [abs_of_pos (by linarith)]; linarith)
    have t2 : ‖∫ s : ℝ in y..(y + R), G ((R : ℝ) + s * I)‖ ≤ C / R ^ 2 * |y + R - y| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
        rw [uIoc_of_le (by linarith)] at hx
        exact key _ (by simp; linarith [hx.1]) (by
          refine le_trans ?_ (Complex.abs_re_le_norm _)
          simp [abs_of_pos hRp])
    have t3 : ‖∫ s : ℝ in y..(y + R), G ((-R : ℝ) + s * I)‖ ≤ C / R ^ 2 * |y + R - y| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
        rw [uIoc_of_le (by linarith)] at hx
        exact key _ (by simp; linarith [hx.1]) (by
          refine le_trans ?_ (Complex.abs_re_le_norm _)
          simp [abs_of_pos hRp])
    have e : ∫ x : ℝ in (-R)..R, G (x + y * I) =
        (∫ x : ℝ in (-R)..R, G (x + (y + R : ℝ) * I)) -
        I • (∫ s : ℝ in y..(y + R), G ((R : ℝ) + s * I)) +
        I • (∫ s : ℝ in y..(y + R), G ((-R : ℝ) + s * I)) := by
      linear_combination hrect
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
    have a1 : |R - -R| = 2 * R := by rw [abs_of_pos] <;> linarith
    have a2 : |y + R - y| = R := by rw [abs_of_pos] <;> linarith
    rw [a1] at t1; rw [a2] at t2 t3
    have a3 : 4 * C / R = C / R ^ 2 * (2 * R) + C / R ^ 2 * R + C / R ^ 2 * R := by
      field_simp; ring
    rw [a3]
    exact add_le_add (add_le_add t1 t2) t3
  have h3 : Tendsto (fun R : ℝ => 4 * C / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h4 : Tendsto (fun R : ℝ => ∫ x : ℝ in (-R)..R, G (x + y * I)) atTop (𝓝 0) :=
    squeeze_zero_norm' h2 h3
  exact tendsto_nhds_unique h1 h4

/-- The product of three functions in `L³` is integrable. -/
lemma integrable_mul_three {u v w : ℝ → ℝ} (hu : MemLp u 3) (hv : MemLp v 3) (hw : MemLp w 3) :
    Integrable fun x => u x * v x * w x := by
  have hi : ∀ {u : ℝ → ℝ}, MemLp u 3 → Integrable fun x => |u x| ^ 3 := fun {u} hu => by
    have h := (integrable_norm_rpow_iff hu.aestronglyMeasurable (by simp) (by simp)).2 hu
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
    exact Real.rpow_natCast _ 3
  refine (((hi hu).add (hi hv)).add (hi hw)).mono' ((hu.aestronglyMeasurable.mul
    hv.aestronglyMeasurable).mul hw.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  simp only [Pi.add_apply]
  have ha := abs_nonneg (u x)
  have hb := abs_nonneg (v x)
  have hc := abs_nonneg (w x)
  generalize |u x| = a at *
  generalize |v x| = b at *
  generalize |w x| = c at *
  have h1 := mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
    (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a)))
  have h2 := mul_nonneg (mul_nonneg ha hb) hc
  nlinarith

/-- Holomorphic functions on the upper half-plane with decay, a majorant in `L² ∩ L³` on horizontal
lines, and boundary values `f`. -/
structure IsBoundaryValue (F : ℂ → ℂ) (f : ℝ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F {z | 0 < z.im}
  decay : ∃ C R₀ : ℝ, ∀ z : ℂ, 0 < z.im → R₀ ≤ ‖z‖ → ‖F z‖ ≤ C / ‖z‖
  major : ∃ m : ℝ → ℝ, MemLp m 2 ∧ MemLp m 3 ∧
    ∀ᵐ x : ℝ, ∀ y ∈ Ioc (0 : ℝ) 1, ‖F (x + y * I)‖ ≤ m x
  lim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ => F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))

namespace IsBoundaryValue

variable {F G K : ℂ → ℂ} {f g k : ℝ → ℂ}

lemma decay' (hF : IsBoundaryValue F f) :
    ∃ C R₀ : ℝ, 0 ≤ C ∧ 1 ≤ R₀ ∧ ∀ z : ℂ, 0 < z.im → R₀ ≤ ‖z‖ → ‖F z‖ ≤ C / ‖z‖ := by
  obtain ⟨C, R₀, h⟩ := hF.decay
  refine ⟨|C|, max R₀ 1, abs_nonneg _, le_max_right _ _, fun z hz hR =>
    (h z hz ((le_max_left _ _).trans hR)).trans ?_⟩
  gcongr; exact le_abs_self _

lemma zero : IsBoundaryValue 0 0 where
  diff := differentiableOn_const _
  decay := ⟨0, 0, fun z _ _ => by simp⟩
  major := ⟨0, MemLp.zero, MemLp.zero, by simp⟩
  lim := by simp

lemma add (hF : IsBoundaryValue F f) (hG : IsBoundaryValue G g) :
    IsBoundaryValue (F + G) (f + g) where
  diff := hF.diff.add hG.diff
  decay := by
    obtain ⟨C, R, _, _, h⟩ := hF.decay'
    obtain ⟨C', R', _, _, h'⟩ := hG.decay'
    refine ⟨C + C', max R R', fun z hz hR => (norm_add_le _ _).trans ?_⟩
    rw [add_div]
    exact add_le_add (h z hz ((le_max_left _ _).trans hR)) (h' z hz ((le_max_right _ _).trans hR))
  major := by
    obtain ⟨m, h2, h3, h⟩ := hF.major
    obtain ⟨m', h2', h3', h'⟩ := hG.major
    refine ⟨m + m', h2.add h2', h3.add h3', ?_⟩
    filter_upwards [h, h'] with x hx hx' y hy
    exact (norm_add_le _ _).trans (add_le_add (hx y hy) (hx' y hy))
  lim := by
    filter_upwards [hF.lim, hG.lim] with x hx hx' using hx.add hx'

lemma smul (c : ℝ) (hF : IsBoundaryValue F f) : IsBoundaryValue (c • F) (c • f) where
  diff := hF.diff.const_smul c
  decay := by
    obtain ⟨C, R, _, _, h⟩ := hF.decay'
    refine ⟨|c| * C, R, fun z hz hR => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h z hz hR) (abs_nonneg _)
  major := by
    obtain ⟨m, h2, h3, h⟩ := hF.major
    refine ⟨|c| • m, h2.const_smul _, h3.const_smul _, ?_⟩
    filter_upwards [h] with x hx y hy
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hx y hy) (abs_nonneg _)
  lim := by
    filter_upwards [hF.lim] with x hx using hx.const_smul c

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {f : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, IsBoundaryValue (F i) (f i)) :
    IsBoundaryValue (∑ i ∈ s, F i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma continuous_line (hF : IsBoundaryValue F f) {y : ℝ} (hy : 0 < y) :
    Continuous fun x : ℝ => F (x + y * I) := by
  refine hF.diff.continuousOn.comp_continuous (by fun_prop) fun x => by simpa using hy

lemma norm_le (hF : IsBoundaryValue F f) :
    ∃ m : ℝ → ℝ, MemLp m 2 ∧ MemLp m 3 ∧ ∀ᵐ x : ℝ, ‖f x‖ ≤ m x := by
  obtain ⟨m, h2, h3, h⟩ := hF.major
  refine ⟨m, h2, h3, ?_⟩
  filter_upwards [h, hF.lim] with x hx hl
  refine le_of_tendsto hl.norm ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with y hy using hx y hy

/-- The integral of the product of two boundary values vanishes. -/
theorem integral_mul (hF : IsBoundaryValue F f) (hG : IsBoundaryValue G g) :
    ∫ x, f x * g x = 0 := by
  obtain ⟨C, R, hC, hR, h⟩ := hF.decay'
  obtain ⟨C', R', hC', hR', h'⟩ := hG.decay'
  obtain ⟨m, m2, m3, hm⟩ := hF.major
  obtain ⟨m', m2', m3', hm'⟩ := hG.major
  have hmi : Integrable fun x => m x * m' x := m2.integrable_mul m2'
  have hbd : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ᵐ x : ℝ, ‖F (x + y * I) * G (x + y * I)‖ ≤ m x * m' x := by
    intro y hy
    filter_upwards [hm, hm'] with x hx hx'
    rw [norm_mul]
    exact mul_le_mul (hx y hy) (hx' y hy) (norm_nonneg _) ((norm_nonneg _).trans (hx y hy))
  have hmeas : ∀ y : ℝ, 0 < y → AEStronglyMeasurable
      (fun x : ℝ => F (x + y * I) * G (x + y * I)) volume := fun y hy =>
    ((hF.continuous_line hy).mul (hG.continuous_line hy)).aestronglyMeasurable
  have hz : ∀ y ∈ Ioc (0 : ℝ) 1, ∫ x : ℝ, F (x + y * I) * G (x + y * I) = 0 := fun y hy =>
    integral_line_eq_zero (G := fun z => F z * G z) (C := C * C') (R₀ := max R R')
      (hF.diff.mul hG.diff) (fun z hz hzR => by
        rw [norm_mul]
        refine (mul_le_mul (h z hz ((le_max_left _ _).trans hzR))
          (h' z hz ((le_max_right _ _).trans hzR)) (norm_nonneg _) (by positivity)).trans
          (le_of_eq (by ring))) hy.1
      (hmi.mono' (hmeas y hy.1) (hbd y hy))
  have hlim : Tendsto (fun y : ℝ => ∫ x : ℝ, F (x + y * I) * G (x + y * I)) (𝓝[>] 0)
      (𝓝 (∫ x, f x * g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => m x * m' x) ?_ ?_ hmi ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy using hmeas y hy
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with y hy using hbd y hy
    · filter_upwards [hF.lim, hG.lim] with x hx hx' using hx.mul hx'
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with y hy using (hz y hy).symm

/-- The integral of the product of three boundary values vanishes. -/
theorem integral_mul_mul (hF : IsBoundaryValue F f) (hG : IsBoundaryValue G g)
    (hK : IsBoundaryValue K k) : ∫ x, f x * g x * k x = 0 := by
  obtain ⟨C, R, hC, hR, h⟩ := hF.decay'
  obtain ⟨C', R', hC', hR', h'⟩ := hG.decay'
  obtain ⟨C₂, R₂, hC₂, hR₂, h₂⟩ := hK.decay'
  obtain ⟨m, m2, m3, hm⟩ := hF.major
  obtain ⟨m', m2', m3', hm'⟩ := hG.major
  obtain ⟨m₂, m2₂, m3₂, hm₂⟩ := hK.major
  have hmi : Integrable fun x => m x * m' x * m₂ x :=
    integrable_mul_three m3 m3' m3₂
  have hbd : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ᵐ x : ℝ,
      ‖F (x + y * I) * G (x + y * I) * K (x + y * I)‖ ≤ m x * m' x * m₂ x := by
    intro y hy
    filter_upwards [hm, hm', hm₂] with x hx hx' hx₂
    rw [norm_mul, norm_mul]
    have a := (norm_nonneg _).trans (hx y hy)
    have a' := (norm_nonneg _).trans (hx' y hy)
    exact mul_le_mul (mul_le_mul (hx y hy) (hx' y hy) (norm_nonneg _) a) (hx₂ y hy)
      (norm_nonneg _) (mul_nonneg a a')
  have hmeas : ∀ y : ℝ, 0 < y → AEStronglyMeasurable
      (fun x : ℝ => F (x + y * I) * G (x + y * I) * K (x + y * I)) volume := fun y hy =>
    (((hF.continuous_line hy).mul (hG.continuous_line hy)).mul
      (hK.continuous_line hy)).aestronglyMeasurable
  have hz : ∀ y ∈ Ioc (0 : ℝ) 1, ∫ x : ℝ, F (x + y * I) * G (x + y * I) * K (x + y * I) = 0 :=
    fun y hy => integral_line_eq_zero (G := fun z => F z * G z * K z) (C := C * C' * C₂)
      (R₀ := max (max R R') R₂) ((hF.diff.mul hG.diff).mul hK.diff) (fun z hz hzR => by
        have b1 : R ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hzR
        have b2 : R' ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hzR
        have b3 : R₂ ≤ ‖z‖ := (le_max_right _ _).trans hzR
        have b4 : 1 ≤ ‖z‖ := hR.trans b1
        rw [norm_mul, norm_mul]
        have c1 := h z hz b1
        have c2 := h' z hz b2
        have c3 : ‖K z‖ ≤ C₂ := (h₂ z hz b3).trans (div_le_self hC₂ b4)
        refine (mul_le_mul (mul_le_mul c1 c2 (norm_nonneg _) (by positivity)) c3 (norm_nonneg _)
          (by positivity)).trans (le_of_eq (by ring))) hy.1
      (hmi.mono' (hmeas y hy.1) (hbd y hy))
  have hlim : Tendsto (fun y : ℝ => ∫ x : ℝ, F (x + y * I) * G (x + y * I) * K (x + y * I))
      (𝓝[>] 0) (𝓝 (∫ x, f x * g x * k x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => m x * m' x * m₂ x) ?_ ?_ hmi ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy using hmeas y hy
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with y hy using hbd y hy
    · filter_upwards [hF.lim, hG.lim, hK.lim] with x hx hx' hx₂ using (hx.mul hx').mul hx₂
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with y hy using (hz y hy).symm

end IsBoundaryValue

end HilbertUmdAllExponents.Line
