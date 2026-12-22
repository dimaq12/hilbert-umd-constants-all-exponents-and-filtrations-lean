import HilbertUmdAllExponents.Line.Cubic

/-!
# From the cubic estimate to the bound in `L²`

The cubic estimate for nonnegative inputs is polarised, which gives weighted estimates for signed
inputs and for inputs with a common phase.  These are the boundary estimates in an application of the
three lines theorem, whose result is the bound from `L²(ℓ¹)` to `L²(ℓ^∞)`.
-/

open Finset

namespace HilbertUmdAllExponents.Line

variable {κ ι : Type*} [Fintype κ] [Fintype ι] (𝓜 : TransformModel κ) (T : ι → ι → ℝ)

/-- A matrix applied to a family of functions. -/
def matApply {W : Type*} [AddCommMonoid W] [Module ℝ W] (f : ι → W) (i : ι) : W := ∑ j, T i j • f j

/-- The cubic estimate with constant `β`. -/
def CubicBound (β : ℝ) : Prop :=
  ∀ f : ι → κ → ℝ, (∀ i, 0 ≤ f i) →
    ∑ i, 𝓜.Λ (f i) (matApply T f i) (matApply T f i) ≤ β * 𝓜.I (fun k => (∑ i, f i k) ^ 3)

variable {𝓜 T}

/-- Polarisation of the cubic estimate: a nonnegative weight and a signed input. -/
lemma CubicBound.signed {β : ℝ} (h : CubicBound 𝓜 T β) (hβ : 0 ≤ β) (g p : ι → κ → ℝ)
    (hg : ∀ i, 0 ≤ g i) :
    ∑ i, 𝓜.Λ (g i) (matApply T p i) (matApply T p i) ≤
      4 * β * 𝓜.I (fun k => (∑ i, |p i k| + (∑ i, g i k) / 2) ^ 3 + ((∑ i, g i k) / 2) ^ 3) := by
  set a : ι → κ → ℝ := fun i k => max (p i k) 0 + g i k / 2 with ha
  set b : ι → κ → ℝ := fun i k => max (-p i k) 0 + g i k / 2 with hb
  have ha0 : ∀ i, 0 ≤ a i := fun i k => by
    have := hg i k; have : 0 ≤ g i k := this
    simp only [ha, Pi.zero_apply]; positivity
  have hb0 : ∀ i, 0 ≤ b i := fun i k => by
    have := hg i k; have : 0 ≤ g i k := this
    simp only [hb, Pi.zero_apply]; positivity
  have hV : ∀ i, matApply T p i = matApply T a i - matApply T b i := fun i => by
    rw [matApply, matApply, matApply, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← smul_sub]; congr 1; ext k
    simp only [ha, hb, Pi.sub_apply]
    rcases le_total 0 (p j k) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have h1 : ∀ i, 𝓜.Λ (g i) (matApply T p i) (matApply T p i) ≤
      4 * 𝓜.Λ (a i) (matApply T a i) (matApply T a i) +
      4 * 𝓜.Λ (b i) (matApply T b i) (matApply T b i) := fun i => by
    have e1 := 𝓜.nonneg (g i) (matApply T a i + matApply T b i) (hg i)
    have e2 := 𝓜.Λ_mono (a := g i) (a' := (2 : ℝ) • a i) (fun k => by
      simp only [ha, Pi.smul_apply, smul_eq_mul]; linarith [le_max_right (p i k) 0]) (matApply T a i)
    have e3 := 𝓜.Λ_mono (a := g i) (a' := (2 : ℝ) • b i) (fun k => by
      simp only [hb, Pi.smul_apply, smul_eq_mul]; linarith [le_max_right (-p i k) 0]) (matApply T b i)
    rw [hV]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul] at e1 e2 e3 ⊢
    linarith
  have h2 : 𝓜.I (fun k => (∑ i, a i k) ^ 3) + 𝓜.I (fun k => (∑ i, b i k) ^ 3) ≤
      𝓜.I (fun k => (∑ i, |p i k| + (∑ i, g i k) / 2) ^ 3 + ((∑ i, g i k) / 2) ^ 3) := by
    rw [← 𝓜.I_add]
    refine 𝓜.I_mono fun k => ?_
    simp only [ha, hb, Pi.add_apply, sum_add_distrib, ← sum_div]
    have e : ∑ i, |p i k| = ∑ i, max (p i k) 0 + ∑ i, max (-p i k) 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases le_total 0 (p i k) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    rw [e]
    have hA : 0 ≤ ∑ i, max (p i k) 0 := sum_nonneg fun i _ => le_max_right _ _
    have hB : 0 ≤ ∑ i, max (-p i k) 0 := sum_nonneg fun i _ => le_max_right _ _
    have hG : 0 ≤ (∑ i, g i k) / 2 := div_nonneg (sum_nonneg fun i _ => hg i k) two_pos.le
    generalize ∑ i, max (p i k) 0 = A at *
    generalize ∑ i, max (-p i k) 0 = B at *
    generalize (∑ i, g i k) / 2 = x at *
    have := mul_nonneg hA hB
    nlinarith [mul_nonneg this hA, mul_nonneg this hB, mul_nonneg this hG]
  calc _ ≤ ∑ i, (4 * 𝓜.Λ (a i) (matApply T a i) (matApply T a i) +
      4 * 𝓜.Λ (b i) (matApply T b i) (matApply T b i)) := sum_le_sum fun i _ => h1 i
    _ ≤ 4 * (β * 𝓜.I (fun k => (∑ i, a i k) ^ 3)) + 4 * (β * 𝓜.I (fun k => (∑ i, b i k) ^ 3)) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        linarith [h a ha0, h b hb0]
    _ = 4 * β * (𝓜.I (fun k => (∑ i, a i k) ^ 3) + 𝓜.I (fun k => (∑ i, b i k) ^ 3)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)

/-- The elementary inequality behind the constant `33/2`. -/
lemma cubic_scalar {P Q F G : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h : P ^ 2 + Q ^ 2 ≤ F ^ 2) :
    ((P + G / 2) ^ 3 + (G / 2) ^ 3) + ((Q + G / 2) ^ 3 + (G / 2) ^ 3) ≤
      19 / 8 * F ^ 3 + 7 / 4 * G ^ 3 := by
  have h1 : P ≤ F := by nlinarith [sq_nonneg Q]
  have h2 : Q ≤ F := by nlinarith [sq_nonneg P]
  have h3 : P ^ 3 + Q ^ 3 ≤ F ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg P), mul_le_mul_of_nonneg_left h2 (sq_nonneg Q),
      mul_le_mul_of_nonneg_right h hF]
  have h4 : P + Q ≤ 3 / 2 * F := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    nlinarith [sq_nonneg (P - Q), sq_nonneg F]
  have h5 : F ^ 2 * G ≤ (2 * F ^ 3 + G ^ 3) / 3 := by
    nlinarith [mul_nonneg (add_nonneg (add_nonneg hF hF) hG) (sq_nonneg (F - G))]
  have h6 : F * G ^ 2 ≤ (F ^ 3 + 2 * G ^ 3) / 3 := by
    nlinarith [mul_nonneg (add_nonneg (add_nonneg hG hG) hF) (sq_nonneg (F - G))]
  nlinarith [mul_le_mul_of_nonneg_right h hG, mul_le_mul_of_nonneg_right h4 (sq_nonneg G)]

/-- The weighted estimate for the real and imaginary parts of an input with a common phase. -/
lemma CubicBound.phase {β : ℝ} (h : CubicBound 𝓜 T β) (hβ : 0 ≤ β) (g p q : ι → κ → ℝ)
    (hg : ∀ i, 0 ≤ g i) (F : κ → ℝ) (hF : 0 ≤ F)
    (hpq : ∀ k, (∑ i, |p i k|) ^ 2 + (∑ i, |q i k|) ^ 2 ≤ F k ^ 2)
    (hF1 : 𝓜.I (fun k => F k ^ 3) ≤ 1) (hG1 : 𝓜.I (fun k => (∑ i, g i k) ^ 3) ≤ 1) :
    ∑ i, 𝓜.Λ (g i) (matApply T p i) (matApply T p i) +
      ∑ i, 𝓜.Λ (g i) (matApply T q i) (matApply T q i) ≤ 33 / 2 * β := by
  have h1 := h.signed hβ g p hg
  have h2 := h.signed hβ g q hg
  have h3 : 𝓜.I (fun k => (∑ i, |p i k| + (∑ i, g i k) / 2) ^ 3 + ((∑ i, g i k) / 2) ^ 3) +
      𝓜.I (fun k => (∑ i, |q i k| + (∑ i, g i k) / 2) ^ 3 + ((∑ i, g i k) / 2) ^ 3) ≤
      19 / 8 * 𝓜.I (fun k => F k ^ 3) + 7 / 4 * 𝓜.I (fun k => (∑ i, g i k) ^ 3) := by
    rw [← 𝓜.I_smul, ← 𝓜.I_smul, ← 𝓜.I_add, ← 𝓜.I_add]
    refine 𝓜.I_mono fun k => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact cubic_scalar (sum_nonneg fun i _ => abs_nonneg _) (sum_nonneg fun i _ => abs_nonneg _)
      (hF k) (sum_nonneg fun i _ => hg i k) (hpq k)
  have := mul_le_mul_of_nonneg_left (h3.trans (b := _) (c := 33 / 8) (by linarith))
    (show 0 ≤ 4 * β by linarith)
  linarith

variable (𝓜)

/-- The complex bilinear extension of the form `B`. -/
noncomputable def TransformModel.Bc [DecidableEq κ] (u v : κ → ℂ) : ℂ :=
  ∑ m, ∑ l, (𝓜.B (Pi.single m 1) (Pi.single l 1) : ℂ) * (u m * v l)

variable [DecidableEq κ]

lemma TransformModel.B_eq (a b : κ → ℝ) :
    𝓜.B a b = ∑ m, ∑ l, 𝓜.B (Pi.single m 1) (Pi.single l 1) * (a m * b l) := by
  have e : ∀ c : κ → ℝ, c = ∑ m, c m • Pi.single m (1 : ℝ) := fun c => by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e a, e b]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun l _ => by ring

lemma TransformModel.Bc_re (u v : κ → ℂ) :
    (𝓜.Bc u v).re = 𝓜.B (fun k => (u k).re) (fun k => (v k).re) -
      𝓜.B (fun k => (u k).im) (fun k => (v k).im) := by
  rw [𝓜.B_eq (fun k => (u k).re), 𝓜.B_eq (fun k => (u k).im), Bc, Complex.re_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [Complex.re_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp; ring

lemma TransformModel.Bc_ofReal (a b : κ → ℝ) :
    𝓜.Bc (fun k => (a k : ℂ)) (fun k => (b k : ℂ)) = (𝓜.B a b : ℂ) := by
  rw [𝓜.B_eq a b, Bc]; push_cast; rfl

lemma TransformModel.Bc_skew (u v : κ → ℂ) : 𝓜.Bc u v = -𝓜.Bc v u := by
  rw [Bc, Bc, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [𝓜.skew]; push_cast; ring

lemma TransformModel.Bc_smul_left (c : ℂ) (u v : κ → ℂ) :
    𝓜.Bc (fun k => c * u k) v = c * 𝓜.Bc u v := by
  simp only [Bc, mul_sum]
  exact sum_congr rfl fun m _ => sum_congr rfl fun l _ => by ring

variable (T)

/-- The form `∑ T_ij B(u_i, v_j)`. -/
noncomputable def TransformModel.form (u v : ι → κ → ℂ) : ℂ := ∑ i, ∑ j, (T i j : ℂ) * 𝓜.Bc (u i) (v j)

variable {𝓜 T}

lemma TransformModel.form_re (u v : ι → κ → ℂ) :
    (𝓜.form T u v).re = ∑ i, (𝓜.B (fun k => (u i k).re) (matApply T (fun j k => (v j k).re) i) -
      𝓜.B (fun k => (u i k).im) (matApply T (fun j k => (v j k).im) i)) := by
  rw [form, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, matApply, matApply, map_sum, map_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.re_ofReal_mul, 𝓜.Bc_re, map_smul, map_smul]
  simp only [smul_eq_mul]; ring

/-- The boundary estimate. -/
lemma CubicBound.form_le {β C : ℝ} (h : CubicBound 𝓜 T β) (hβ : 0 ≤ β) (hC : 0 < C)
    (hC2 : 33 / 2 * β ≤ C ^ 2) (u v : ι → κ → ℂ) (g s : ι → κ → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hs : ∀ i, 0 ≤ s i) (hu : ∀ i k, ‖u i k‖ ^ 2 ≤ g i k * s i k)
    (hs1 : 𝓜.I (fun k => ∑ i, s i k) ≤ 1) (hG1 : 𝓜.I (fun k => (∑ i, g i k) ^ 3) ≤ 1)
    (F : κ → ℝ) (hF : 0 ≤ F)
    (hv : ∀ k, (∑ i, |(v i k).re|) ^ 2 + (∑ i, |(v i k).im|) ^ 2 ≤ F k ^ 2)
    (hF1 : 𝓜.I (fun k => F k ^ 3) ≤ 1) : ‖𝓜.form T u v‖ ≤ C := by
  obtain ⟨ω, hω, hω2⟩ : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω * 𝓜.form T u v = ‖𝓜.form T u v‖ := by
    rcases eq_or_ne (𝓜.form T u v) 0 with h0 | h0
    · exact ⟨1, by simp, by simp [h0]⟩
    · refine ⟨‖𝓜.form T u v‖ / 𝓜.form T u v, ?_, by field_simp⟩
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
  set w : ι → κ → ℂ := fun i k => ω * u i k with hw
  have hw2 : ∀ i k, ‖w i k‖ = ‖u i k‖ := fun i k => by simp [hw, hω]
  have e0 : 𝓜.form T w v = ‖𝓜.form T u v‖ := by
    rw [← hω2, TransformModel.form, TransformModel.form, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hw, 𝓜.Bc_smul_left]; ring
  have key : ∀ (ρ : ℂ → ℝ), (∀ z, ρ z ^ 2 ≤ ‖z‖ ^ 2) → ∀ (i : ι) (y : κ → ℝ),
      2 * 𝓜.B (fun k => ρ (w i k)) y ≤
        C * 𝓜.I (fun k => s i k * (ρ (w i k) ^ 2 / ‖w i k‖ ^ 2)) + C⁻¹ * 𝓜.Λ (g i) y y := by
    intro ρ hρ i y
    have := 𝓜.young (fun k => ρ (w i k)) (fun k => C * (s i k * (ρ (w i k) ^ 2 / ‖w i k‖ ^ 2)))
      (C⁻¹ • g i) y (fun k => by have : 0 ≤ s i k := hs i k
                                 simp only [Pi.zero_apply]; positivity)
      (fun k => by have : 0 ≤ g i k := hg i k
                   simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]; positivity) (fun k => by
        rcases eq_or_ne (‖w i k‖) 0 with h0 | h0
        · have := hρ (w i k); rw [h0] at this ⊢
          have h1 : ρ (w i k) ^ 2 = 0 := le_antisymm (by simpa using this) (sq_nonneg _)
          simp [h1]
        · have h1 := hu i k
          rw [← hw2] at h1
          have h2 : 0 < ‖w i k‖ ^ 2 := by positivity
          simp only [Pi.smul_apply, smul_eq_mul]
          have h3 : C⁻¹ * g i k * (C * (s i k * (ρ (w i k) ^ 2 / ‖w i k‖ ^ 2))) =
            g i k * s i k * ρ (w i k) ^ 2 / ‖w i k‖ ^ 2 := by field_simp
          rw [h3, le_div_iff₀ h2, mul_comm]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    refine this.trans (le_of_eq ?_)
    rw [TransformModel.I, mul_sum]; congr 1
    exact sum_congr rfl fun k _ => by ring
  have hre : ‖𝓜.form T u v‖ = ∑ i, (𝓜.B (fun k => (w i k).re) (matApply T (fun j k => (v j k).re) i)
      - 𝓜.B (fun k => (w i k).im) (matApply T (fun j k => (v j k).im) i)) := by
    rw [← TransformModel.form_re, e0, Complex.ofReal_re]
  have k1 := fun i => key Complex.re (fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [mul_self_nonneg z.im]) i
      (matApply T (fun j k => (v j k).re) i)
  have k2 := fun i => key (fun z => -z.im) (fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [mul_self_nonneg z.re]) i
      (matApply T (fun j k => (v j k).im) i)
  have k3 : ∀ i, 𝓜.B (fun k => -(w i k).im) (matApply T (fun j k => (v j k).im) i) =
      -𝓜.B (fun k => (w i k).im) (matApply T (fun j k => (v j k).im) i) := fun i => by
    have : (fun k => -(w i k).im) = -(fun k => (w i k).im) := rfl
    rw [this, map_neg]; rfl
  have k4 : ∑ i, (𝓜.I (fun k => s i k * ((w i k).re ^ 2 / ‖w i k‖ ^ 2)) +
      𝓜.I (fun k => s i k * ((-(w i k).im) ^ 2 / ‖w i k‖ ^ 2))) ≤ 1 := by
    refine le_trans ?_ hs1
    have : 𝓜.I (fun k => ∑ i, s i k) = ∑ i, 𝓜.I (s i) := by
      simp only [TransformModel.I, mul_sum]; rw [sum_comm]
    rw [this]
    refine sum_le_sum fun i _ => ?_
    rw [← 𝓜.I_add]
    refine 𝓜.I_mono fun k => ?_
    simp only [Pi.add_apply]
    rw [← mul_add, ← add_div]
    refine mul_le_of_le_one_right (hs i k) (div_le_one_of_le₀ ?_ (sq_nonneg _))
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    exact le_of_eq (by ring)
  have k5 := h.phase hβ g (fun j k => (v j k).re) (fun j k => (v j k).im) hg F hF hv hF1 hG1
  have k6 : 2 * ‖𝓜.form T u v‖ ≤ C * 1 + C⁻¹ * (33 / 2 * β) := by
    rw [hre, mul_sum]
    calc _ ≤ ∑ i, (C * (𝓜.I (fun k => s i k * ((w i k).re ^ 2 / ‖w i k‖ ^ 2)) +
          𝓜.I (fun k => s i k * ((-(w i k).im) ^ 2 / ‖w i k‖ ^ 2))) +
          C⁻¹ * (𝓜.Λ (g i) (matApply T (fun j k => (v j k).re) i) (matApply T (fun j k => (v j k).re) i)
          + 𝓜.Λ (g i) (matApply T (fun j k => (v j k).im) i) (matApply T (fun j k => (v j k).im) i))) :=
          sum_le_sum fun i _ => by have := k1 i; have := k2 i; rw [k3] at this; linarith
      _ ≤ _ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib (f := fun i => 𝓜.Λ (g i) _ _)]
          exact add_le_add (mul_le_mul_of_nonneg_left k4 hC.le)
            (mul_le_mul_of_nonneg_left k5 (inv_pos.2 hC).le)
  have k7 : C⁻¹ * (33 / 2 * β) ≤ C := by
    rw [inv_mul_le_iff₀ hC]; linarith [sq C]
  linarith

/-- The boundary estimate for the analytic families used in the interpolation. -/
lemma CubicBound.boundary {β C : ℝ} (h : CubicBound 𝓜 T β) (hβ : 0 ≤ β) (hC : 0 < C)
    (hC2 : 33 / 2 * β ≤ C ^ 2) (k f : ι → κ → ℝ) (hk : 𝓜.I (fun m => (∑ i, |k i m|) ^ 2) ≤ 1)
    (hf : 𝓜.I (fun m => (∑ i, |f i m|) ^ 2) ≤ 1) (z w : ℂ) (hz : z.re = 1 / 3) (hw : w.re = -(1 / 3)) :
    ‖𝓜.form T (fun i m => k i m * Complex.exp (z * Real.log (∑ i, |k i m|)))
      (fun i m => f i m * Complex.exp (w * Real.log (∑ i, |f i m|)))‖ ≤ C := by
  have e1 : ∀ (x : ℝ), 0 ≤ x → (x * Real.exp (-(1 / 3) * Real.log x)) ^ 3 = x ^ 2 := fun x hx => by
    rcases hx.eq_or_lt with rfl | hx
    · simp
    · rw [mul_pow, ← Real.exp_nat_mul,
        show ((3 : ℕ) : ℝ) * (-(1 / 3) * Real.log x) = -Real.log x by push_cast; ring,
        Real.exp_neg, Real.exp_log hx]
      field_simp
  have e2 : ∀ (x : ℝ), 0 ≤ x → x * Real.exp (Real.log x) = x ^ 2 := fun x hx => by
    rcases hx.eq_or_lt with rfl | hx
    · simp
    · rw [Real.exp_log hx, sq]
  have n1 : ∀ (z : ℂ) (x : ℝ), ‖Complex.exp (z * x)‖ = Real.exp (z.re * x) := fun z x => by
    rw [Complex.norm_exp]; simp
  refine h.form_le hβ hC hC2 _ _ (fun i m => |k i m| * Real.exp (-(1 / 3) * Real.log (∑ i, |k i m|)))
    (fun i m => |k i m| * Real.exp (Real.log (∑ i, |k i m|)))
    (fun i m => by simp only [Pi.zero_apply]; positivity)
    (fun i m => by simp only [Pi.zero_apply]; positivity) (fun i m => ?_) ?_ ?_
    (fun m => (∑ i, |f i m|) * Real.exp (-(1 / 3) * Real.log (∑ i, |f i m|)))
    (fun m => by simp only [Pi.zero_apply]; positivity) (fun m => ?_) ?_
  · rw [norm_mul, n1, hz, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← Real.exp_nat_mul,
      mul_mul_mul_comm, ← Real.exp_add, ← sq]
    refine le_of_eq ?_
    congr 2; push_cast; ring
  · simp only [← sum_mul]
    refine le_trans (le_of_eq ?_) hk
    congr 1; ext m; exact e2 _ (sum_nonneg fun i _ => abs_nonneg _)
  · simp only [← sum_mul]
    refine le_trans (le_of_eq ?_) hk
    congr 1; ext m; exact e1 _ (sum_nonneg fun i _ => abs_nonneg _)
  · simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, ← sum_mul]
    rw [← hw, ← n1, mul_pow, mul_pow, mul_pow, ← mul_add, sq_abs, sq_abs,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    exact le_of_eq (by ring)
  · refine le_trans (le_of_eq ?_) hf
    congr 1; ext m; exact e1 _ (sum_nonneg fun i _ => abs_nonneg _)

lemma TransformModel.form_skew (hT : ∀ i j, T i j = T j i) (u v : ι → κ → ℂ) :
    𝓜.form T u v = -𝓜.form T v u := by
  rw [form, form, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [hT, 𝓜.Bc_skew]; ring

/-- The interpolated estimate, for normalised inputs. -/
lemma CubicBound.bilinear_one {β C : ℝ} (h : CubicBound 𝓜 T β) (hβ : 0 ≤ β) (hC : 0 < C)
    (hC2 : 33 / 2 * β ≤ C ^ 2) (hT : ∀ i j, T i j = T j i) (k f : ι → κ → ℝ)
    (hk : 𝓜.I (fun m => (∑ i, |k i m|) ^ 2) ≤ 1) (hf : 𝓜.I (fun m => (∑ i, |f i m|) ^ 2) ≤ 1) :
    |∑ i, 𝓜.B (k i) (matApply T f i)| ≤ C := by
  set a : ℂ → ℂ := fun z => 1 / 3 - 2 / 3 * z with ha
  set Φ : ℂ → ℂ := fun z => 𝓜.form T
    (fun i m => k i m * Complex.exp (-a z * Real.log (∑ i, |k i m|)))
    (fun i m => f i m * Complex.exp (a z * Real.log (∑ i, |f i m|))) with hΦ
  have hd : Differentiable ℂ Φ := by
    simp only [hΦ, ha, TransformModel.form, TransformModel.Bc]
    fun_prop
  have hare : ∀ z, (a z).re = 1 / 3 - 2 / 3 * z.re := fun z => by
    simp only [ha, Complex.sub_re]
    have h1 : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; rfl
    have h2 : (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, h2, Complex.ofReal_re, Complex.re_ofReal_mul]
  have hexp : ∀ (z w : ℂ), z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 →
      (w = a z ∨ w = -a z) → ∀ x : ℝ, ‖Complex.exp (w * x)‖ ≤ Real.exp |x| := fun z w hz hw x => by
    obtain ⟨h0, h1⟩ : 0 ≤ z.re ∧ z.re ≤ 1 := hz
    have : |w.re| ≤ 1 := by
      have := hare z
      rcases hw with rfl | rfl
      · rw [this, abs_le]; constructor <;> linarith
      · rw [Complex.neg_re, abs_neg, this, abs_le]; constructor <;> linarith
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.re_mul_ofReal]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) this
  have hb : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ i, ∑ j, ‖(T i j : ℂ)‖ * ∑ m, ∑ l, ‖(𝓜.B (Pi.single m 1) (Pi.single l 1) : ℂ)‖ *
      ((‖(k i m : ℂ)‖ * Real.exp |Real.log (∑ i, |k i m|)|) *
        (‖(f j l : ℂ)‖ * Real.exp |Real.log (∑ i, |f i l|)|)), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [hΦ, Function.comp, TransformModel.form, TransformModel.Bc]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    gcongr
    · exact hexp z _ hz (Or.inr rfl) _
    · exact hexp z _ hz (Or.inl rfl) _
  have h0 : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ C := fun z hz => by
    have hz : z.re = 0 := hz
    simp only [hΦ]
    rw [𝓜.form_skew hT, norm_neg]
    exact h.boundary hβ hC hC2 f k hf hk _ _ (by rw [hare, hz]; norm_num)
      (by rw [Complex.neg_re, hare, hz]; norm_num)
  have h1 : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖Φ z‖ ≤ C := fun z hz => by
    have hz : z.re = 1 := hz
    exact h.boundary hβ hC hC2 k f hk hf _ _ (by rw [Complex.neg_re, hare, hz]; norm_num)
      (by rw [hare, hz]; norm_num)
  have h2 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' Φ
    (z := 1 / 2) (a := C) (b := C)
    (by constructor <;> norm_num) hd.diffContOnCl hb h0 h1
  have h3 : a (1 / 2) = 0 := by simp only [ha]; norm_num
  have h4 : Φ (1 / 2) = ((∑ i, 𝓜.B (k i) (matApply T f i) : ℝ) : ℂ) := by
    simp only [hΦ, h3, neg_zero, zero_mul, Complex.exp_zero, mul_one, TransformModel.form]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [matApply, map_sum]; push_cast
    refine sum_congr rfl fun j _ => ?_
    rw [𝓜.Bc_ofReal, map_smul, smul_eq_mul, Complex.ofReal_mul]
  rw [h4, Complex.norm_real, Real.norm_eq_abs, ← Real.rpow_add hC] at h2
  simpa using h2

/-- **The bound from `L²(ℓ¹)` to `L²(ℓ^∞)`** in bilinear form. -/
theorem CubicBound.bilinear {β C : ℝ} (h : CubicBound 𝓜 T β) (hβ : 0 ≤ β) (hC : 0 < C)
    (hC2 : 33 / 2 * β ≤ C ^ 2) (hT : ∀ i j, T i j = T j i) (k f : ι → κ → ℝ) :
    |∑ i, 𝓜.B (k i) (matApply T f i)| ≤
      C * (√(𝓜.I (fun m => (∑ i, |k i m|) ^ 2)) * √(𝓜.I (fun m => (∑ i, |f i m|) ^ 2))) := by
  have hn : ∀ f : ι → κ → ℝ, 0 ≤ 𝓜.I (fun m => (∑ i, |f i m|) ^ 2) :=
    fun f => 𝓜.I_nonneg fun m => sq_nonneg _
  have key : ∀ ε : ℝ, 0 < ε → |∑ i, 𝓜.B (k i) (matApply T f i)| ≤
      C * ((√(𝓜.I (fun m => (∑ i, |k i m|) ^ 2)) + ε) *
        (√(𝓜.I (fun m => (∑ i, |f i m|) ^ 2)) + ε)) := by
    intro ε hε
    set x := √(𝓜.I (fun m => (∑ i, |k i m|) ^ 2)) + ε with hx
    set y := √(𝓜.I (fun m => (∑ i, |f i m|) ^ 2)) + ε with hy
    have hx0 : 0 < x := by positivity
    have hy0 : 0 < y := by positivity
    have sc : ∀ (f : ι → κ → ℝ) (y : ℝ), 0 < y → √(𝓜.I (fun m => (∑ i, |f i m|) ^ 2)) ≤ y →
        𝓜.I (fun m => (∑ i, |(y⁻¹ • f) i m|) ^ 2) ≤ 1 := by
      intro f y hy0 hy
      have : (fun m => (∑ i, |(y⁻¹ • f) i m|) ^ 2) =
          (y⁻¹ ^ 2) • (fun m => (∑ i, |f i m|) ^ 2) := by
        ext m
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_sum, mul_pow, sq_abs]
      rw [this, 𝓜.I_smul, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
      exact (Real.sqrt_le_left hy0.le).1 hy
    have h1 := h.bilinear_one hβ hC hC2 hT (x⁻¹ • k) (y⁻¹ • f) (sc k x hx0 (by simp [hx, hε.le]))
      (sc f y hy0 (by simp [hy, hε.le]))
    have h2 : ∑ i, 𝓜.B ((x⁻¹ • k) i) (matApply T (y⁻¹ • f) i) =
        x⁻¹ * y⁻¹ * ∑ i, 𝓜.B (k i) (matApply T f i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have : matApply T (y⁻¹ • f) i = y⁻¹ • matApply T f i := by
        rw [matApply, matApply, smul_sum]
        exact sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_comm]
      rw [this, Pi.smul_apply, map_smul, map_smul, LinearMap.smul_apply]
      simp only [smul_eq_mul]; ring
    rw [h2, abs_mul, abs_of_pos (by positivity), ← mul_inv, inv_mul_le_iff₀ (by positivity)] at h1
    linarith
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds (x := |∑ i, 𝓜.B (k i) (matApply T f i)|))
    (b := nhdsWithin (0 : ℝ) (Set.Ioi 0)) (g := fun ε => C * ((√(𝓜.I (fun m => (∑ i, |k i m|) ^ 2)) + ε) *
        (√(𝓜.I (fun m => (∑ i, |f i m|) ^ 2)) + ε))) ?_ ?_
  · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun ε : ℝ => C * ((√(𝓜.I (fun m => (∑ i, |k i m|) ^ 2)) + ε) *
        (√(𝓜.I (fun m => (∑ i, |f i m|) ^ 2)) + ε)) := by fun_prop
    simpa using this.tendsto 0
  · filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε

/-- The matrix `D_n - I` satisfies the bound with constant `√(22 n)`. -/
theorem offSign_bilinear (𝓜 : TransformModel κ) (n : ℕ) (k f : Fin (2 ^ n) → κ → ℝ) :
    |∑ i, 𝓜.B (k i) (matApply (fun i j : Fin (2 ^ n) => offSign n i j) f i)| ≤
      √(22 * n) * (√(𝓜.I (fun m => (∑ i, |k i m|) ^ 2)) * √(𝓜.I (fun m => (∑ i, |f i m|) ^ 2))) := by
  have hE : CubicBound 𝓜 (fun i j : Fin (2 ^ n) => offSign n i j) (4 * n / 3) := by
    intro f hf
    set f' : ℕ → κ → ℝ := fun i => if h : i < 2 ^ n then f ⟨i, h⟩ else 0 with hf'
    have e : ∀ i : Fin (2 ^ n), f' i = f i := fun i => by simp [hf']
    have := cubic_estimate 𝓜 n f' (fun i hi => by simp [hf', hi, hf])
    simpa only [Finset.sum_range, e, matApply] using this
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : ∀ i, matApply (fun i j : Fin (2 ^ 0) => offSign 0 i j) f i = 0 := fun i => by
      refine sum_eq_zero fun j _ => ?_
      have h1 : (i : ℕ) < 1 := lt_of_lt_of_eq i.2 (pow_zero 2)
      have h2 : (j : ℕ) < 1 := lt_of_lt_of_eq j.2 (pow_zero 2)
      have h3 : (i : ℕ) = j := by omega
      have h4 : offSign 0 i j = 0 := ite_eq_left h3
      exact (congrArg (· • f j) h4).trans (zero_smul ℝ _)
    rw [sum_eq_zero fun i _ => by rw [this i, map_zero], abs_zero]
    positivity
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact hE.bilinear (by positivity) (Real.sqrt_pos.2 (by positivity))
      (by rw [Real.sq_sqrt (by positivity)]; linarith) (fun i j => offSign_comm n i j) k f

end HilbertUmdAllExponents.Line
