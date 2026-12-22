import HilbertUmdAllExponents.Line.Interpolation
import HilbertUmdAllExponents.Line.Interval

/-!
# Step functions and their Hilbert transforms

The real and imaginary parts of the vanishing integrals give the isometry, the skew-symmetry and the
trilinear identity.  They hold in particular for step functions, which therefore form a model in the
sense of `TransformModel`.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace HilbertUmdAllExponents.Line

/-- `f + i g` is a boundary value. -/
def IsConjugate (f g : ℝ → ℝ) : Prop :=
  ∃ F, IsBoundaryValue F (fun x => (f x : ℂ) + (g x : ℂ) * Complex.I)

lemma IsBoundaryValue.aestronglyMeasurable {F : ℂ → ℂ} {f : ℝ → ℂ} (hF : IsBoundaryValue F f) :
    AEStronglyMeasurable f := by
  have hy : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) (x : ℝ) => F (x + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
    (fun n => (hF.continuous_line (by positivity)).aestronglyMeasurable) ?_
  filter_upwards [hF.lim] with x hx using hx.comp hy

namespace IsConjugate

variable {f g f' g' f'' g'' : ℝ → ℝ}

lemma aesm (h : IsConjugate f g) : AEStronglyMeasurable f ∧ AEStronglyMeasurable g := by
  obtain ⟨F, hF⟩ := h
  have := hF.aestronglyMeasurable
  exact ⟨by simpa using Complex.continuous_re.comp_aestronglyMeasurable this,
    by simpa using Complex.continuous_im.comp_aestronglyMeasurable this⟩

lemma memLp (h : IsConjugate f g) : MemLp f 2 ∧ MemLp f 3 ∧ MemLp g 2 ∧ MemLp g 3 := by
  obtain ⟨m1, m2⟩ := h.aesm
  obtain ⟨F, hF⟩ := h
  obtain ⟨m, h2, h3, hm⟩ := hF.norm_le
  have a1 : ∀ᵐ x : ℝ, ‖f x‖ ≤ m x := by
    filter_upwards [hm] with x hx
    refine le_trans ?_ hx
    simpa using Complex.abs_re_le_norm ((f x : ℂ) + (g x : ℂ) * Complex.I)
  have a2 : ∀ᵐ x : ℝ, ‖g x‖ ≤ m x := by
    filter_upwards [hm] with x hx
    refine le_trans ?_ hx
    simpa using Complex.abs_im_le_norm ((f x : ℂ) + (g x : ℂ) * Complex.I)
  exact ⟨h2.mono' m1 a1, h3.mono' m1 a1, h2.mono' m2 a2, h3.mono' m2 a2⟩

/-- The real and the imaginary part of a vanishing integral. -/
lemma _root_.HilbertUmdAllExponents.Line.integral_parts {u v : ℝ → ℝ} (hu : Integrable u) (hv : Integrable v)
    (h : ∫ x, ((u x : ℂ) + (v x : ℂ) * Complex.I) = 0) : (∫ x, u x = 0) ∧ ∫ x, v x = 0 := by
  have h1 : Integrable fun x => (u x : ℂ) := hu.ofReal
  have h2 : Integrable fun x => (v x : ℂ) * Complex.I := hv.ofReal.mul_const _
  rw [integral_add h1 h2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal] at h
  exact ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩

/-- The Hilbert transform is an isometry and is skew-symmetric. -/
theorem integral_two (h : IsConjugate f g) (h' : IsConjugate f' g') :
    (∫ x, g x * g' x = ∫ x, f x * f' x) ∧ (∫ x, f x * g' x = -∫ x, f' x * g x) := by
  obtain ⟨p1, -, p2, -⟩ := h.memLp
  obtain ⟨p1', -, p2', -⟩ := h'.memLp
  obtain ⟨F, hF⟩ := h
  obtain ⟨F', hF'⟩ := h'
  have h0 := hF.integral_mul hF'
  have i1 : Integrable fun x => f x * f' x := p1.integrable_mul p1'
  have i2 : Integrable fun x => g x * g' x := p2.integrable_mul p2'
  have i3 : Integrable fun x => f x * g' x := p1.integrable_mul p2'
  have i4 : Integrable fun x => f' x * g x := p1'.integrable_mul p2
  obtain ⟨hr, hi⟩ := integral_parts (i1.sub i2) (i3.add i4)
    ((integral_congr_ae (ae_of_all _ fun x => by
      simp only [Pi.sub_apply, Pi.add_apply]; push_cast
      linear_combination (-(g x * g' x : ℂ)) * Complex.I_mul_I)).trans h0)
  have hr' := (integral_sub i1 i2).symm.trans hr
  have hi' := (integral_add i3 i4).symm.trans hi
  constructor <;> linarith

/-- The trilinear identity `∫ (f Hf' Hf'' + f' Hf Hf'' + f'' Hf Hf') = ∫ f f' f''`. -/
theorem integral_three (h : IsConjugate f g) (h' : IsConjugate f' g') (h'' : IsConjugate f'' g'') :
    (∫ x, f x * g' x * g'' x) + (∫ x, f' x * g x * g'' x) + (∫ x, f'' x * g x * g' x) =
      ∫ x, f x * f' x * f'' x := by
  obtain ⟨-, p1, -, p2⟩ := h.memLp
  obtain ⟨-, p1', -, p2'⟩ := h'.memLp
  obtain ⟨-, p1'', -, p2''⟩ := h''.memLp
  obtain ⟨F, hF⟩ := h
  obtain ⟨F', hF'⟩ := h'
  obtain ⟨F'', hF''⟩ := h''
  have h0 := hF.integral_mul_mul hF' hF''
  have i0 := integrable_mul_three p1 p1' p1''
  have i1 := integrable_mul_three p1 p2' p2''
  have i2 := integrable_mul_three p1' p2 p2''
  have i3 := integrable_mul_three p1'' p2 p2'
  have j0 := integrable_mul_three p1 p1' p2''
  have j1 := integrable_mul_three p1 p2' p1''
  have j2 := integrable_mul_three p2 p1' p1''
  have j3 := integrable_mul_three p2 p2' p2''
  have hr := (integral_parts (i0.sub ((i1.add i2).add i3)) (((j0.add j1).add j2).sub j3)
    ((integral_congr_ae (ae_of_all _ fun x => by
      simp only [Pi.sub_apply, Pi.add_apply]; push_cast
      linear_combination (-(f x * g' x * g'' x + f' x * g x * g'' x + f'' x * g x * g' x +
        g x * g' x * g'' x * Complex.I) : ℂ) * Complex.I_mul_I)).trans h0)).1
  have h1 := (integral_sub i0 ((i1.add i2).add i3)).symm.trans hr
  have h2 := integral_add (i1.add i2) i3
  have h3 := integral_add i1 i2
  simp only [Pi.add_apply] at h1 h2 h3
  linarith

end IsConjugate

section Step

variable {κ : Type*} [Fintype κ] (a b : κ → ℝ)

/-- The step function with values `c k` on `[a k, b k)`. -/
noncomputable def stepFun (c : κ → ℝ) (x : ℝ) : ℝ :=
  ∑ k, c k * (Ico (a k) (b k)).indicator (fun _ => (1 : ℝ)) x

/-- The Hilbert transform of a step function. -/
noncomputable def stepH (c : κ → ℝ) (x : ℝ) : ℝ := ∑ k, c k * intervalH (a k) (b k) x

variable {a b}

lemma stepFun_add (c d : κ → ℝ) (x : ℝ) : stepFun a b (c + d) x = stepFun a b c x + stepFun a b d x := by
  simp [stepFun, add_mul, Finset.sum_add_distrib]

lemma stepFun_smul (r : ℝ) (c : κ → ℝ) (x : ℝ) : stepFun a b (r • c) x = r * stepFun a b c x := by
  simp [stepFun, Finset.mul_sum, mul_assoc]

lemma stepH_add (c d : κ → ℝ) (x : ℝ) : stepH a b (c + d) x = stepH a b c x + stepH a b d x := by
  simp [stepH, add_mul, Finset.sum_add_distrib]

lemma stepH_smul (r : ℝ) (c : κ → ℝ) (x : ℝ) : stepH a b (r • c) x = r * stepH a b c x := by
  simp [stepH, Finset.mul_sum, mul_assoc]

lemma isConjugate_step (hab : ∀ k, a k < b k) (c : κ → ℝ) :
    IsConjugate (stepFun a b c) (stepH a b c) := by
  refine ⟨∑ k, c k • intervalF (a k) (b k), ?_⟩
  have := IsBoundaryValue.sum Finset.univ fun k _ =>
    (isBoundaryValue_interval (hab k)).smul (c k)
  refine (congrArg (IsBoundaryValue _) ?_).mp this
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, stepFun, stepH, Complex.real_smul, mul_add,
    Finset.sum_add_distrib]
  push_cast
  rw [Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

lemma isConjugate_interval {a b : ℝ} (hab : a < b) :
    IsConjugate ((Ico a b).indicator fun _ => (1 : ℝ)) (intervalH a b) :=
  ⟨_, isBoundaryValue_interval hab⟩

/-- Every point lies in one cell or outside all of them. -/
lemma cell_cases (hd : Pairwise fun k l => Disjoint (Ico (a k) (b k)) (Ico (a l) (b l))) (x : ℝ) :
    (∃ k, ∀ c, stepFun a b c x = c k) ∨ ∀ c, stepFun a b c x = 0 := by
  classical
  by_cases h : ∃ k, x ∈ Ico (a k) (b k)
  · obtain ⟨k, hk⟩ := h
    refine Or.inl ⟨k, fun c => ?_⟩
    rw [stepFun, Finset.sum_eq_single k, indicator_of_mem hk, mul_one]
    · intro l _ hl
      rw [indicator_of_notMem (fun hx => (disjoint_left.1 (hd hl)) hx hk), mul_zero]
    · simp
  · push Not at h
    exact Or.inr fun c => Finset.sum_eq_zero fun k _ => by rw [indicator_of_notMem (h k), mul_zero]

lemma integrable_stepFun (c : κ → ℝ) : Integrable (stepFun a b c) :=
  integrable_finsetSum _ fun k _ => ((integrable_indicator_iff measurableSet_Ico).2
    (integrableOn_const (by simp))).const_mul _

lemma integral_stepFun (hab : ∀ k, a k < b k) (c : κ → ℝ) :
    ∫ x, stepFun a b c x = ∑ k, (b k - a k) * c k := by
  have hi : ∀ k, Integrable ((Ico (a k) (b k)).indicator fun _ => (1 : ℝ)) := fun k =>
    (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
  simp only [stepFun]
  rw [integral_finsetSum _ fun k _ => (hi k).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_indicator measurableSet_Ico]
  simp [(hab k).le, mul_comm]

/-- The model given by the step functions on a finite family of disjoint intervals. -/
noncomputable def stepModel (hab : ∀ k, a k < b k)
    (hd : Pairwise fun k l => Disjoint (Ico (a k) (b k)) (Ico (a l) (b l))) : TransformModel κ :=
  have hc := isConjugate_step hab
  have i2 : ∀ c d : κ → ℝ, Integrable fun x => stepFun a b c x * stepH a b d x := fun c d =>
    (hc c).memLp.1.integrable_mul (hc d).memLp.2.2.1
  have i3 : ∀ c d e : κ → ℝ, Integrable fun x => stepFun a b c x * stepH a b d x * stepH a b e x :=
    fun c d e => integrable_mul_three (hc c).memLp.2.1 (hc d).memLp.2.2.2 (hc e).memLp.2.2.2
  { δ := fun k => b k - a k
    B := LinearMap.mk₂ ℝ (fun c d => ∫ x, stepFun a b c x * stepH a b d x)
      (fun c c' d => by
        rw [← integral_add (i2 _ _) (i2 _ _)]; simp only [stepFun_add, add_mul])
      (fun r c d => by
        rw [smul_eq_mul, ← integral_const_mul]; simp only [stepFun_smul, mul_assoc])
      (fun c d d' => by
        rw [← integral_add (i2 _ _) (i2 _ _)]; simp only [stepH_add, mul_add])
      (fun r c d => by
        rw [smul_eq_mul, ← integral_const_mul]
        simp only [stepH_smul]; congr 1; ext x; ring)
    Λ :=
      { toFun := fun c => LinearMap.mk₂ ℝ
          (fun d e => ∫ x, stepFun a b c x * stepH a b d x * stepH a b e x)
          (fun d d' e => by
            rw [← integral_add (i3 _ _ _) (i3 _ _ _)]; simp only [stepH_add, mul_add, add_mul])
          (fun r d e => by
            rw [smul_eq_mul, ← integral_const_mul]
            simp only [stepH_smul]; congr 1; ext x; ring)
          (fun d e e' => by
            rw [← integral_add (i3 _ _ _) (i3 _ _ _)]; simp only [stepH_add, mul_add])
          (fun r d e => by
            rw [smul_eq_mul, ← integral_const_mul]
            simp only [stepH_smul]; congr 1; ext x; ring)
        map_add' := fun c c' => by
          refine LinearMap.ext₂ fun d e => ?_
          simp only [LinearMap.mk₂_apply, LinearMap.add_apply]
          rw [← integral_add (i3 _ _ _) (i3 _ _ _)]; simp only [stepFun_add, add_mul]
        map_smul' := fun r c => by
          refine LinearMap.ext₂ fun d e => ?_
          simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, RingHom.id_apply]
          rw [smul_eq_mul, ← integral_const_mul]; simp only [stepFun_smul, mul_assoc] }
    δ_nonneg := fun k => sub_nonneg.2 (hab k).le
    symm := fun c d e => by
      change ∫ x, _ = ∫ x, _
      congr 1; ext x; ring
    nonneg := fun c d h => by
      change 0 ≤ ∫ x, _
      refine integral_nonneg fun x => ?_
      have : 0 ≤ stepFun a b c x := by
        rcases cell_cases hd x with ⟨k, hk⟩ | h0
        · rw [hk]; exact h k
        · rw [h0]
      change 0 ≤ stepFun a b c x * stepH a b d x * stepH a b d x
      rw [mul_assoc]
      exact mul_nonneg this (mul_self_nonneg _)
    skew := fun c d => ((hc c).integral_two (hc d)).2
    cubic := fun c d e => by
      have h1 := (hc c).integral_three (hc d) (hc e)
      refine h1.trans ?_
      rw [← integral_stepFun hab]
      congr 1; ext x
      rcases cell_cases hd x with ⟨k, hk⟩ | h0
      · rw [hk, hk, hk, hk]
      · rw [h0, h0, h0, h0]; ring
    young := fun r s g p hs hg h => by
      rw [← integral_stepFun hab]
      change 2 * ∫ x, stepFun a b r x * stepH a b p x ≤
        (∫ x, stepFun a b s x) + ∫ x, stepFun a b g x * stepH a b p x * stepH a b p x
      have i1 : Integrable (stepFun a b s) := integrable_stepFun s
      rw [← integral_const_mul, ← integral_add i1 (i3 _ _ _)]
      refine integral_mono ((i2 _ _).const_mul _) (i1.add (i3 _ _ _)) fun x => ?_
      simp only
      rcases cell_cases hd x with ⟨k, hk⟩ | h0
      · rw [hk, hk, hk]
        have h1 := h k
        have h2 : 0 ≤ s k := hs k
        have h3 : 0 ≤ g k := hg k
        generalize stepH a b p x = y
        have h4 : 0 ≤ s k + g k * y * y := by nlinarith [mul_nonneg h3 (mul_self_nonneg y)]
        refine abs_le_of_sq_le_sq' ?_ h4 |>.2
        nlinarith [sq_nonneg (s k - g k * y * y), mul_le_mul_of_nonneg_right h1 (sq_nonneg y)]
      · rw [h0, h0, h0]; simp }

lemma stepModel_B (hab : ∀ k, a k < b k)
    (hd : Pairwise fun k l => Disjoint (Ico (a k) (b k)) (Ico (a l) (b l))) (c d : κ → ℝ) :
    (stepModel hab hd).B c d = ∫ x, stepFun a b c x * stepH a b d x := rfl

end Step

end HilbertUmdAllExponents.Line
