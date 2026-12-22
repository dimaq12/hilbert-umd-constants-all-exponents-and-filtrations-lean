import HilbertUmdAllExponents.Line.Operator
import HilbertUmdAllExponents.Line.Spaces

/-!
# The Hilbert transform constants of `X_n` and `Y_n`

The matrix estimate is written as a strong estimate from `L²(ℓ¹)` to `L²(ℓ^∞)` over both scalar
fields and is then transferred to the spaces with the graph norms.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace HilbertUmdAllExponents.Line

/-- The least constant `C` with `‖Hf‖_{L^p(ℝ;E)} ≤ C ‖f‖_{L^p(ℝ;E)}` for all `f ∈ C¹_c(ℝ;E)`. -/
noncomputable def hilbertConstant (p : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℝ≥0∞ :=
  sInf {C | ∀ f : ℝ → E, ContDiff ℝ 1 f → HasCompactSupport f →
    eLpNorm (hilbertTransform f) p volume ≤ C * eLpNorm f p volume}

/-! ### Real families -/

section RealFamilies

variable {ι : Type*} [Fintype ι]

lemma normL1_sq (F : ι → L2) : normL1 F ^ 2 = ∫ x, (∑ i, |F i x|) ^ 2 := by
  have hae : (∑ i, |F i| : L2) =ᵐ[volume] fun x => ∑ i, |F i x| := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.2 fun i => Lp.coeFn_abs (F i)] with x hx
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hx i
  have h2 := inner_eq_integral hae hae
  rw [real_inner_self_eq_norm_sq] at h2
  rw [normL1, h2]
  congr 1; ext x; ring

lemma normL1_nonneg (F : ι → L2) : 0 ≤ normL1 F := norm_nonneg _

lemma integrable_sum_abs_sq (F : ι → L2) : Integrable fun x => (∑ i, |F i x|) ^ 2 := by
  have : MemLp (fun x => ∑ i, |F i x|) 2 := memLp_finsetSum _ fun i _ => (Lp.memLp (F i)).abs
  exact this.integrable_sq

lemma sum_norm_sq_le (F : ι → L2) : ∑ i, ‖F i‖ ^ 2 ≤ normL1 F ^ 2 := by
  have h : ∀ i, ‖F i‖ ^ 2 = ∫ x, F i x * F i x := fun i => by
    rw [← real_inner_self_eq_norm_sq]
    exact inner_eq_integral (ae_eq_refl _) (ae_eq_refl _)
  have hi : ∀ i, Integrable fun x => F i x * F i x := fun i =>
    (Lp.memLp (F i)).integrable_mul (Lp.memLp (F i))
  simp only [h]
  rw [← integral_finsetSum _ fun i _ => hi i, normL1_sq]
  refine integral_mono (integrable_finsetSum _ fun i _ => hi i) (integrable_sum_abs_sq F) fun x => ?_
  simp only
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg (F i x))
  rw [sq_abs, sq]

/-- The matrix estimate for `D_n`, in bilinear form. -/
lemma dyadic_L2 (n : ℕ) (K F : Fin (2 ^ n) → L2) :
    |∑ i, ⟪K i, ∑ j : Fin (2 ^ n), dyadicSign n i j • hilbertL2 (F j)⟫_ℝ| ≤
      (√(22 * n) + 1) * (normL1 K * normL1 F) := by
  have e : ∀ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n), dyadicSign n i j • hilbertL2 (F j) =
      ∑ j : Fin (2 ^ n), offSign n i j • hilbertL2 (F j) + hilbertL2 (F i) := by
    intro i
    have h : ∀ j : Fin (2 ^ n), dyadicSign n i j • hilbertL2 (F j) =
        offSign n i j • hilbertL2 (F j) + if i = j then hilbertL2 (F j) else 0 := fun j => by
      by_cases h : i = j
      · subst h; simp [offSign, dyadicSign_self]
      · have : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
        simp [offSign, h, this]
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib]
    simp
  have h1 : |∑ i, ⟪K i, hilbertL2 (F i)⟫_ℝ| ≤ normL1 K * normL1 F := by
    have a1 : |∑ i, ⟪K i, hilbertL2 (F i)⟫_ℝ| ≤ ∑ i, ‖K i‖ * ‖F i‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
        simpa using abs_real_inner_le_norm (K i) (hilbertL2 (F i)))
    refine a1.trans ?_
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (normL1_nonneg K) (normL1_nonneg F)) |>.2
    rw [mul_pow]
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul (sum_norm_sq_le K)
      (sum_norm_sq_le F) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  simp only [e, inner_add_right, Finset.sum_add_distrib]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul, one_mul]
  exact add_le_add (offSign_L2 n K F) h1

/-- A bilinear estimate implies the strong estimate in `L²(ℓ^∞)`. -/
lemma strong_of_bilinear [Nonempty ι] (W : ι → L2) {C A : ℝ} (hC : 0 ≤ C * A)
    (h : ∀ K : ι → L2, |∑ i, ⟪K i, W i⟫_ℝ| ≤ C * (normL1 K * A)) :
    ∫ x, ‖fun i => W i x‖ ^ 2 ≤ (C * A) ^ 2 := by
  classical
  set S : ℝ → ℝ := fun x => ‖fun i => W i x‖ with hS
  have hWm : ∀ i, Measurable (W i) := fun i => (Lp.stronglyMeasurable (W i)).measurable
  have hSm : Measurable S := (measurable_pi_iff.2 hWm).norm
  set A' : ι → Set ℝ := fun i => {x | |W i x| = S x} with hA
  have hAm : ∀ i, MeasurableSet (A' i) := fun i => measurableSet_eq_fun (hWm i).abs hSm
  set c : ℝ → ℝ := fun x => ∑ i, (A' i).indicator (fun _ => (1 : ℝ)) x with hc
  have hcm : Measurable c := Finset.measurable_sum _ fun i _ => measurable_const.indicator (hAm i)
  have hc1 : ∀ x, 1 ≤ c x := by
    intro x
    obtain ⟨i, hi⟩ : ∃ i, x ∈ A' i := by
      obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |W i x|) Finset.univ_nonempty
      refine ⟨i, le_antisymm (norm_le_pi_norm (fun i => W i x) i) ?_⟩
      exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => hi j (Finset.mem_univ j)
    calc (1 : ℝ) = (A' i).indicator (fun _ => (1 : ℝ)) x := by rw [indicator_of_mem hi]
      _ ≤ _ := Finset.single_le_sum (f := fun i => (A' i).indicator (fun _ => (1 : ℝ)) x)
          (fun j _ => indicator_nonneg (fun _ _ => zero_le_one) x) (Finset.mem_univ i)
  set k : ι → ℝ → ℝ := fun i x => (A' i).indicator (fun _ => (1 : ℝ)) x * W i x / c x with hk
  have hkm : ∀ i, MemLp (k i) 2 := fun i => by
    refine (Lp.memLp (W i)).mono (((measurable_const.indicator (hAm i)).mul (hWm i)).div
      hcm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h0 := hc1 x
    simp only [hk, norm_div, norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith : 0 ≤ c x)]
    refine (div_le_self (by positivity) h0).trans (mul_le_of_le_one_left (abs_nonneg _) ?_)
    rw [abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) x)]
    exact indicator_le_self' (fun _ _ => zero_le_one) x
  have hsum1 : ∀ x, ∑ i, |k i x| = S x := fun x => by
    have h0 : 0 < c x := by linarith [hc1 x]
    have : ∀ i, |k i x| = (A' i).indicator (fun _ => (1 : ℝ)) x * (S x / c x) := fun i => by
      simp only [hk]
      by_cases hx : x ∈ A' i
      · rw [indicator_of_mem hx, one_mul, one_mul, abs_div, abs_of_pos h0, show |W i x| = S x from hx]
      · rw [indicator_of_notMem hx]; simp
    simp only [this]
    rw [← Finset.sum_mul, mul_div_cancel₀ _ h0.ne']
  have hsum2 : ∀ x, ∑ i, k i x * W i x = S x ^ 2 := fun x => by
    have h0 : 0 < c x := by linarith [hc1 x]
    have : ∀ i, k i x * W i x = (A' i).indicator (fun _ => (1 : ℝ)) x * (S x ^ 2 / c x) := fun i => by
      simp only [hk]
      by_cases hx : x ∈ A' i
      · rw [indicator_of_mem hx, one_mul, one_mul, ← show |W i x| = S x from hx, sq_abs]; ring
      · rw [indicator_of_notMem hx]; simp
    simp only [this]
    rw [← Finset.sum_mul, mul_div_cancel₀ _ h0.ne']
  set K : ι → L2 := fun i => (hkm i).toLp with hK
  have hKk : ∀ᵐ x : ℝ, ∀ i, K i x = k i x := ae_all_iff.2 fun i => MemLp.coeFn_toLp (hkm i)
  have e1 : normL1 K ^ 2 = ∫ x, S x ^ 2 := by
    rw [normL1_sq]
    refine integral_congr_ae ?_
    filter_upwards [hKk] with x hx
    simp only [hx, hsum1]
  have e2 : ∑ i, ⟪K i, W i⟫_ℝ = ∫ x, S x ^ 2 := by
    have : ∀ i, ⟪K i, W i⟫_ℝ = ∫ x, k i x * W i x := fun i =>
      inner_eq_integral (MemLp.coeFn_toLp (hkm i)) (ae_eq_refl _)
    simp only [this]
    have hi : ∀ i, Integrable fun x => k i x * W i x := fun i =>
      (hkm i).integrable_mul (Lp.memLp (W i))
    rw [← integral_finsetSum _ fun i _ => hi i]
    simp only [hsum2]
  have h1 := h K
  rw [e2, ← e1, abs_of_nonneg (sq_nonneg _)] at h1
  have h2 := normL1_nonneg K
  change ∫ x, S x ^ 2 ≤ _
  rw [← e1]
  refine pow_le_pow_left₀ h2 ?_ 2
  rcases h2.eq_or_lt with h3 | h3
  · rw [← h3]; exact hC
  · nlinarith

end RealFamilies

/-! ### Scalar functions over `ℝ` and `ℂ` -/

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `v` is the Hilbert transform of `u` in `L²(ℝ;𝕜)`: the operator acts on the real and imaginary
parts. -/
structure IsTransform (u v : ℝ → 𝕜) : Prop where
  left : MemLp u 2
  right : MemLp v 2
  re : ∀ᵐ x : ℝ, RCLike.re (v x) = hilbertL2 (left.re.toLp _) x
  im : ∀ᵐ x : ℝ, RCLike.im (v x) = hilbertL2 (left.im.toLp _) x

namespace IsTransform

variable {u v u' v' : ℝ → 𝕜}

lemma exists_right (hu : MemLp u 2) : ∃ v, IsTransform u v := by
  set a := hilbertL2 (hu.re.toLp _) with ha
  set b := hilbertL2 (hu.im.toLp _) with hb
  have hm : MemLp (fun x => (a x : 𝕜) + (b x : 𝕜) * RCLike.I) 2 :=
    (Lp.memLp a).ofReal.add ((Lp.memLp b).ofReal.mul_const _)
  refine ⟨fun x => (a x : 𝕜) + (b x : 𝕜) * RCLike.I, hu, hm, ae_of_all _ fun x => ?_, ?_⟩
  · simp [ha]
  · rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h
    · have h0 : ∀ z : 𝕜, RCLike.im z = 0 := fun z => by
        rw [← RCLike.re_add_im z, h]; simp
      have : hu.im.toLp _ = (0 : L2) := by
        rw [← MemLp.toLp_zero (MemLp.zero' (p := 2) (μ := (volume : Measure ℝ)))]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => h0 _)
      have hb0 : b = 0 := by rw [hb, this, map_zero]
      rw [← hb, hb0]
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
      rw [hx, h0]; rfl
    · refine ae_of_all _ fun x => ?_
      simp [h, hb]

lemma zero : IsTransform (fun _ => (0 : 𝕜)) (fun _ => 0) := by
  have h : MemLp (fun _ : ℝ => (0 : 𝕜)) 2 := MemLp.zero'
  have h1 : ∀ h' : MemLp (fun _ : ℝ => (0 : ℝ)) 2, hilbertL2 (h'.toLp _) = 0 := fun h' => by
    have : h'.toLp _ = (0 : L2) := MemLp.toLp_zero h'
    rw [this, map_zero]
  refine ⟨h, h, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
    have : h.re.toLp _ = (0 : L2) := by
      rw [← MemLp.toLp_zero (MemLp.zero' (p := 2) (μ := (volume : Measure ℝ)))]
      exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => map_zero _)
    rw [this, hilbertL2.map_zero, hx]; simp
  · filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
    have : h.im.toLp _ = (0 : L2) := by
      rw [← MemLp.toLp_zero (MemLp.zero' (p := 2) (μ := (volume : Measure ℝ)))]
      exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => map_zero _)
    rw [this, hilbertL2.map_zero, hx]; simp

lemma add (h : IsTransform u v) (h' : IsTransform u' v') :
    IsTransform (fun x => u x + u' x) (fun x => v x + v' x) := by
  have hm : MemLp (fun x => u x + u' x) 2 := h.left.add h'.left
  refine ⟨hm, h.right.add h'.right, ?_, ?_⟩
  · have e : hm.re.toLp _ = h.left.re.toLp _ + h'.left.re.toLp _ := by
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => map_add _ _ _)
    rw [e, map_add]
    filter_upwards [h.re, h'.re, Lp.coeFn_add (hilbertL2 (h.left.re.toLp _))
      (hilbertL2 (h'.left.re.toLp _))] with x h1 h2 h3
    rw [h3, map_add, h1, h2]; rfl
  · have e : hm.im.toLp _ = h.left.im.toLp _ + h'.left.im.toLp _ := by
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => map_add _ _ _)
    rw [e, map_add]
    filter_upwards [h.im, h'.im, Lp.coeFn_add (hilbertL2 (h.left.im.toLp _))
      (hilbertL2 (h'.left.im.toLp _))] with x h1 h2 h3
    rw [h3, map_add, h1, h2]; rfl

lemma smul (r : ℝ) (h : IsTransform u v) : IsTransform (fun x => r • u x) (fun x => r • v x) := by
  have hm : MemLp (fun x => r • u x) 2 := h.left.const_smul r
  refine ⟨hm, h.right.const_smul r, ?_, ?_⟩
  · have e : hm.re.toLp _ = r • h.left.re.toLp _ := by
      rw [← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by simp [RCLike.smul_re])
    rw [e, map_smul]
    filter_upwards [h.re, Lp.coeFn_smul r (hilbertL2 (h.left.re.toLp _))] with x h1 h2
    rw [h2, RCLike.smul_re, h1]; rfl
  · have e : hm.im.toLp _ = r • h.left.im.toLp _ := by
      rw [← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by simp [RCLike.smul_im])
    rw [e, map_smul]
    filter_upwards [h.im, Lp.coeFn_smul r (hilbertL2 (h.left.im.toLp _))] with x h1 h2
    rw [h2, RCLike.smul_im, h1]; rfl

lemma sub (h : IsTransform u v) (h' : IsTransform u' v') :
    IsTransform (fun x => u x - u' x) (fun x => v x - v' x) := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

lemma sum {ι : Type*} (s : Finset ι) {u v : ι → ℝ → 𝕜} (h : ∀ i ∈ s, IsTransform (u i) (v i)) :
    IsTransform (fun x => ∑ i ∈ s, u i x) (fun x => ∑ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma norm_sq_eq (z : 𝕜) : ‖z‖ ^ 2 = RCLike.re z ^ 2 + RCLike.im z ^ 2 := by
  rw [RCLike.norm_sq_eq_def]; ring

lemma integral_re_sq (h : IsTransform u v) :
    ∫ x, RCLike.re (v x) ^ 2 = ∫ x, RCLike.re (u x) ^ 2 := by
  have e1 := inner_eq_integral (MemLp.coeFn_toLp h.left.re) (MemLp.coeFn_toLp h.left.re)
  have e2 := inner_eq_integral (F := hilbertL2 (h.left.re.toLp _)) (G := hilbertL2 (h.left.re.toLp _))
    (h.re.mono fun x hx => hx.symm) (h.re.mono fun x hx => hx.symm)
  rw [hilbertL2.inner_map_map, e1] at e2
  simpa only [sq] using e2.symm

lemma integral_im_sq (h : IsTransform u v) :
    ∫ x, RCLike.im (v x) ^ 2 = ∫ x, RCLike.im (u x) ^ 2 := by
  have e1 := inner_eq_integral (MemLp.coeFn_toLp h.left.im) (MemLp.coeFn_toLp h.left.im)
  have e2 := inner_eq_integral (F := hilbertL2 (h.left.im.toLp _)) (G := hilbertL2 (h.left.im.toLp _))
    (h.im.mono fun x hx => hx.symm) (h.im.mono fun x hx => hx.symm)
  rw [hilbertL2.inner_map_map, e1] at e2
  simpa only [sq] using e2.symm

/-- The Hilbert transform is an isometry of `L²(ℝ;𝕜)`. -/
lemma integral_norm_sq (h : IsTransform u v) : ∫ x, ‖v x‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  simp only [norm_sq_eq]
  rw [integral_add h.right.re.integrable_sq h.right.im.integrable_sq,
    integral_add h.left.re.integrable_sq h.left.im.integrable_sq, h.integral_re_sq, h.integral_im_sq]

end IsTransform

/-! ### Vector-valued functions -/

variable {n : ℕ}

/-- The Hilbert transform acts on every coordinate. -/
def IsTransformV (f g : ℝ → Fin (2 ^ n) → 𝕜) : Prop :=
  ∀ i, IsTransform (fun x => f x i) (fun x => g x i)

namespace IsTransformV

variable {f g f' g' : ℝ → Fin (2 ^ n) → 𝕜}

lemma sub (h : IsTransformV f g) (h' : IsTransformV f' g') :
    IsTransformV (fun x => f x - f' x) (fun x => g x - g' x) := fun i => (h i).sub (h' i)

lemma block (h : IsTransformV f g) (s b : ℕ) :
    IsTransform (fun x => blockSum (f x) s b) (fun x => blockSum (g x) s b) :=
  IsTransform.sum Finset.univ fun j _ => by
    split_ifs
    · exact h j
    · exact IsTransform.zero

lemma hNorm_integrable (h : ∀ i, MemLp (fun x => f x i) 2) :
    Integrable fun x => hNorm (f x) ^ 2 := by
  simp only [hNorm_sq]
  refine integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun b _ => ?_
  have : MemLp (fun x => blockSum (f x) s b) 2 := memLp_finsetSum _ fun j _ => by
    split_ifs
    · exact h j
    · exact MemLp.zero'
  exact this.norm.integrable_sq

lemma l1Norm_integrable (h : ∀ i, MemLp (fun x => f x i) 2) :
    Integrable fun x => l1Norm (f x) ^ 2 := by
  have : MemLp (fun x => l1Norm (f x)) 2 := memLp_finsetSum _ fun i _ => (h i).norm
  exact this.integrable_sq

/-- The Hilbert transform is an isometry of `L²(ℝ;H_n)`. -/
lemma integral_hNorm (h : IsTransformV f g) : ∫ x, hNorm (g x) ^ 2 = ∫ x, hNorm (f x) ^ 2 := by
  simp only [hNorm_sq]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun b _ =>
      (h.block s b).right.norm.integrable_sq,
    integral_finsetSum _ fun s _ => integrable_finsetSum _ fun b _ =>
      (h.block s b).left.norm.integrable_sq]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun b _ => (h.block s b).right.norm.integrable_sq,
    integral_finsetSum _ fun b _ => (h.block s b).left.norm.integrable_sq]
  exact Finset.sum_congr rfl fun b _ => (h.block s b).integral_norm_sq

lemma sum_abs_sq_add_le {ι : Type*} (s : Finset ι) (z : ι → 𝕜) :
    (∑ i ∈ s, |RCLike.re (z i)|) ^ 2 + (∑ i ∈ s, |RCLike.im (z i)|) ^ 2 ≤ (∑ i ∈ s, ‖z i‖) ^ 2 := by
  have h := norm_sum_le s fun i => ((|RCLike.re (z i)| : ℝ) : ℂ) + ((|RCLike.im (z i)| : ℝ) : ℂ) * Complex.I
  have e : ∀ i, ‖((|RCLike.re (z i)| : ℝ) : ℂ) + ((|RCLike.im (z i)| : ℝ) : ℂ) * Complex.I‖ = ‖z i‖ := by
    intro i
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), IsTransform.norm_sq_eq (z i),
      ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, sq_abs, sq_abs]
  simp only [e] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I] at h2
  exact h2

/-- The matrix `D_n` applied to the Hilbert transforms of the members of a real family. -/
noncomputable def dyadicH (F : Fin (2 ^ n) → L2) (x : ℝ) : Fin (2 ^ n) → ℝ := fun i =>
  ∑ j : Fin (2 ^ n), dyadicSign n i j * hilbertL2 (F j) x

/-- The strong matrix estimate for real families. -/
lemma dyadicH_estimate (F : Fin (2 ^ n) → L2) : Integrable (fun x => ‖dyadicH F x‖ ^ 2) ∧
    ∫ x, ‖dyadicH F x‖ ^ 2 ≤ (√(22 * n) + 1) ^ 2 * normL1 F ^ 2 := by
  have : Nonempty (Fin (2 ^ n)) := ⟨⟨0, Nat.two_pow_pos n⟩⟩
  obtain ⟨W, hW⟩ : ∃ W : Fin (2 ^ n) → L2, ∀ i, W i =
    ∑ j : Fin (2 ^ n), dyadicSign n i j • hilbertL2 (F j) := ⟨_, fun _ => rfl⟩
  have h1 : ∫ x, ‖fun i => W i x‖ ^ 2 ≤ ((√(22 * n) + 1) * normL1 F) ^ 2 := by
    refine strong_of_bilinear W (mul_nonneg (by positivity) (normL1_nonneg F)) fun K => ?_
    simp only [hW]
    exact dyadic_L2 n K F
  have h2 : ∀ i, ∀ᵐ x : ℝ, W i x = dyadicH F x i := fun i => by
    have a1 := Lp.coeFn_finsetSum (μ := (volume : Measure ℝ)) Finset.univ
      fun j : Fin (2 ^ n) => dyadicSign n i j • hilbertL2 (F j)
    rw [← hW i] at a1
    filter_upwards [a1, ae_all_iff.2 fun j : Fin (2 ^ n) =>
      Lp.coeFn_smul (dyadicSign n i j) (hilbertL2 (F j))] with x a2 a3
    rw [a2, Finset.sum_apply, dyadicH]
    exact Finset.sum_congr rfl fun j _ => by rw [a3, Pi.smul_apply, smul_eq_mul]
  have h3 : ∀ᵐ x : ℝ, ‖fun i => W i x‖ ^ 2 = ‖dyadicH F x‖ ^ 2 := by
    filter_upwards [ae_all_iff.2 h2] with x hx
    rw [show (fun i => W i x) = dyadicH F x from funext hx]
  have h4 : Integrable fun x => ‖fun i => W i x‖ ^ 2 := by
    have hm : Measurable fun x => ‖fun i => W i x‖ :=
      (measurable_pi_iff.2 fun i => (Lp.stronglyMeasurable (W i)).measurable).norm
    refine (integrable_sum_abs_sq W).mono' (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i =>
      Finset.single_le_sum (f := fun i => |W i x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  refine ⟨h4.congr h3, ?_⟩
  rw [← integral_congr_ae h3, ← mul_pow]
  exact h1

lemma re_dyadicMatrix (z : Fin (2 ^ n) → 𝕜) (i : Fin (2 ^ n)) :
    RCLike.re (dyadicMatrix 𝕜 n z i) = ∑ j : Fin (2 ^ n), dyadicSign n i j * RCLike.re (z j) := by
  simp only [dyadicMatrix, LinearMap.coe_mk, AddHom.coe_mk, map_sum, RCLike.smul_re]

lemma im_dyadicMatrix (z : Fin (2 ^ n) → 𝕜) (i : Fin (2 ^ n)) :
    RCLike.im (dyadicMatrix 𝕜 n z i) = ∑ j : Fin (2 ^ n), dyadicSign n i j * RCLike.im (z j) := by
  simp only [dyadicMatrix, LinearMap.coe_mk, AddHom.coe_mk, map_sum, RCLike.smul_im]

/-- The maximum norm of `D_n Hf` in terms of the real and the imaginary part. -/
lemma norm_dyadicMatrix_le {Fr Fi : Fin (2 ^ n) → L2}
    (hr : ∀ i, ∀ᵐ x : ℝ, RCLike.re (g x i) = hilbertL2 (Fr i) x)
    (hi : ∀ i, ∀ᵐ x : ℝ, RCLike.im (g x i) = hilbertL2 (Fi i) x) :
    ∀ᵐ x : ℝ, ‖dyadicMatrix 𝕜 n (g x)‖ ^ 2 ≤ ‖dyadicH Fr x‖ ^ 2 + ‖dyadicH Fi x‖ ^ 2 := by
  filter_upwards [ae_all_iff.2 hr, ae_all_iff.2 hi] with x h3 h4
  have hR : 0 ≤ ‖dyadicH Fr x‖ ^ 2 + ‖dyadicH Fi x‖ ^ 2 := by positivity
  refine (Real.le_sqrt (norm_nonneg _) hR).1 ?_
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  refine Real.le_sqrt_of_sq_le ?_
  have r1 : RCLike.re (dyadicMatrix 𝕜 n (g x) i) = dyadicH Fr x i := by
    rw [re_dyadicMatrix, dyadicH]
    exact Finset.sum_congr rfl fun j _ => by rw [h3 j]
  have r2 : RCLike.im (dyadicMatrix 𝕜 n (g x) i) = dyadicH Fi x i := by
    rw [im_dyadicMatrix, dyadicH]
    exact Finset.sum_congr rfl fun j _ => by rw [h4 j]
  rw [IsTransform.norm_sq_eq, r1, r2]
  refine add_le_add ?_ ?_
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (dyadicH Fr x) i) 2
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (dyadicH Fi x) i) 2

/-- The norms in `L²(ℓ¹)` of the real and the imaginary part. -/
lemma normL1_parts_le {Fr Fi : Fin (2 ^ n) → L2} (hf : ∀ i, MemLp (fun x => f x i) 2)
    (hr : ∀ i, ∀ᵐ x : ℝ, Fr i x = RCLike.re (f x i)) (hi : ∀ i, ∀ᵐ x : ℝ, Fi i x = RCLike.im (f x i)) :
    normL1 Fr ^ 2 + normL1 Fi ^ 2 ≤ ∫ x, l1Norm (f x) ^ 2 := by
  rw [normL1_sq, normL1_sq, ← integral_add (integrable_sum_abs_sq Fr) (integrable_sum_abs_sq Fi)]
  refine integral_mono_ae ((integrable_sum_abs_sq Fr).add (integrable_sum_abs_sq Fi))
    (l1Norm_integrable hf) ?_
  filter_upwards [ae_all_iff.2 hr, ae_all_iff.2 hi] with x h1 h2
  simp only [h1, h2]
  exact sum_abs_sq_add_le Finset.univ (f x)

/-- **The strong matrix estimate** over `ℝ` and `ℂ`. -/
theorem dyadic_strong (h : IsTransformV f g) :
    ∫ x, ‖dyadicMatrix 𝕜 n (g x)‖ ^ 2 ≤ (√(22 * n) + 1) ^ 2 * ∫ x, l1Norm (f x) ^ 2 := by
  have key : ∃ Fr Fi : Fin (2 ^ n) → L2,
      (∀ i, ∀ᵐ x : ℝ, RCLike.re (g x i) = hilbertL2 (Fr i) x) ∧
      (∀ i, ∀ᵐ x : ℝ, RCLike.im (g x i) = hilbertL2 (Fi i) x) ∧
      (∀ i, ∀ᵐ x : ℝ, Fr i x = RCLike.re (f x i)) ∧ ∀ i, ∀ᵐ x : ℝ, Fi i x = RCLike.im (f x i) :=
    ⟨fun i => (h i).left.re.toLp _, fun i => (h i).left.im.toLp _, fun i => (h i).re, fun i => (h i).im,
      fun i => (h i).left.re.coeFn_toLp, fun i => (h i).left.im.coeFn_toLp⟩
  obtain ⟨Fr, Fi, h1, h2, h3, h4⟩ := key
  have hpt := norm_dyadicMatrix_le h1 h2
  have hsum := normL1_parts_le (fun i => (h i).left) h3 h4
  obtain ⟨i1, e1⟩ := dyadicH_estimate Fr
  obtain ⟨i2, e2⟩ := dyadicH_estimate Fi
  have e3 : ∫ x, ‖dyadicMatrix 𝕜 n (g x)‖ ^ 2 ≤ ∫ x, (‖dyadicH Fr x‖ ^ 2 + ‖dyadicH Fi x‖ ^ 2) :=
    integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (i1.add i2) hpt
  rw [integral_add i1 i2] at e3
  have e4 := mul_le_mul_of_nonneg_left hsum (sq_nonneg (√(22 * n) + 1))
  linarith

end IsTransformV

/-! ### Transfer to the graph norms -/

section Graph

variable {T : (Fin (2 ^ n) → 𝕜) →ₗ[𝕜] (Fin (2 ^ n) → 𝕜)}

/-- The coordinates of a vector of the graph space. -/
def coords (x : GraphSpace T) : Fin (2 ^ n) → 𝕜 := x

lemma eLpNorm_two_eq {E α : Type*} [NormedAddCommGroup E] [MeasurableSpace α] {μ : Measure α}
    {f : α → E} (hf : MemLp f 2 μ) : eLpNorm f 2 μ = ENNReal.ofReal √(∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp) (by simp), Real.sqrt_eq_rpow]
  simp

/-- The coordinate functionals are continuous. -/
noncomputable def coordCLM (hT : BoundedOnH T) (i : Fin (2 ^ n)) : GraphSpace T →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun x => coords x i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    √(n + 1) fun x => (norm_coord_le_hNorm _ i).trans (by have := hT; exact hNorm_le_graph x)

lemma memLp_coord (hT : BoundedOnH T) {f : ℝ → GraphSpace T} (hf : MemLp f 2) (i : Fin (2 ^ n)) :
    MemLp (fun x => coords (f x) i) 2 := (coordCLM hT i).comp_memLp' hf

lemma memLp_of_coord {f : ℝ → GraphSpace T} (hf : ∀ i, MemLp (fun x => coords (f x) i) 2) :
    MemLp f 2 := by
  classical
  have h : ∀ i, MemLp (fun x => ContinuousLinearMap.toSpanSingleton 𝕜
      (show GraphSpace T from (Pi.single i 1 : Fin (2 ^ n) → 𝕜)) (coords (f x) i)) 2 :=
    fun i => (ContinuousLinearMap.toSpanSingleton 𝕜 _).comp_memLp' (hf i)
  refine (congrArg (MemLp · 2 volume) ?_).mp (memLp_finsetSum Finset.univ fun i _ => h i)
  ext1 x
  have e : coords (f x) = ∑ i, coords (f x) i • (Pi.single i 1 : Fin (2 ^ n) → 𝕜) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  exact e.symm

/-- The bound `n + 1`, valid for all graph norms. -/
lemma transform_trivial (hT : BoundedOnH T) {f g : ℝ → GraphSpace T} (hf : MemLp f 2) (hg : MemLp g 2)
    (h : IsTransformV (fun x => coords (f x)) (fun x => coords (g x))) :
    ∫ x, ‖g x‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * ∫ x, ‖f x‖ ^ 2 := by
  have hs : √((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  have h1 : ∫ x, ‖g x‖ ^ 2 ≤ ((n : ℝ) + 1) * ∫ x, hNorm (coords (g x)) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono hg.norm.integrable_sq ((IsTransformV.hNorm_integrable
      fun i => (h i).right).const_mul _) fun x => ?_
    have := pow_le_pow_left₀ (norm_nonneg _) (graph_le_hNorm hT (g x)) 2
    rwa [mul_pow, hs] at this
  have h2 : ∫ x, hNorm (coords (f x)) ^ 2 ≤ ((n : ℝ) + 1) * ∫ x, ‖f x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono (IsTransformV.hNorm_integrable fun i => (h i).left)
      (hf.norm.integrable_sq.const_mul _) fun x => ?_
    have := pow_le_pow_left₀ (hNorm_nonneg _) (hNorm_le_graph (f x)) 2
    rwa [mul_pow, hs] at this
  rw [h.integral_hNorm] at h1
  calc _ ≤ _ := h1
    _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * ∫ x, ‖f x‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- The estimate for simple functions, with an approximately optimal decomposition in `ℓ¹ + H_n`. -/
lemma transform_simple (hT : BoundedOnH T) {M : ℝ} (hM : 0 < M)
    (hTM : ∀ f g : ℝ → Fin (2 ^ n) → 𝕜, IsTransformV f g →
      ∫ x, ‖T (g x)‖ ^ 2 ≤ M ^ 2 * ∫ x, l1Norm (f x) ^ 2)
    (s : SimpleFunc ℝ (GraphSpace T)) {g : ℝ → GraphSpace T} (hs : MemLp s 2) (hg : MemLp g 2)
    (h : IsTransformV (fun x => coords (s x)) (fun x => coords (g x))) :
    ∫ x, ‖g x‖ ^ 2 ≤ (M ^ 2 + 2 * (n + 1)) * ∫ x, ‖s x‖ ^ 2 := by
  have hsq : √((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have key : ∀ δ : ℝ, 0 < δ → ∫ x, ‖g x‖ ^ 2 ≤
      ((M ^ 2 + (n + 1)) * (1 + δ) ^ 2 + (n + 1)) * ∫ x, ‖s x‖ ^ 2 := by
    intro δ hδ
    have hU : ∀ y : GraphSpace T, ∃ u : GraphSpace T,
        l1Norm (coords u) + hNorm (coords y - coords u) ≤ (1 + δ) * ‖y‖ := by
      intro y
      by_cases hy : y = 0
      · refine ⟨0, ?_⟩
        have e1 : l1Norm (coords (0 : GraphSpace T)) = 0 := by
          simp only [l1Norm]
          exact Finset.sum_eq_zero fun i _ => norm_zero
        have e2 : hNorm (coords (0 : GraphSpace T) - coords (0 : GraphSpace T)) = 0 := by
          rw [sub_self, hNorm, map_zero, norm_zero]
        rw [hy, e1, e2, norm_zero]; simp
      · have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
        obtain ⟨u, hu⟩ := eNorm_exists_lt (coords y) (mul_pos hδ hy0)
        refine ⟨u, hu.le.trans ?_⟩
        have : eNorm (coords y) ≤ ‖y‖ := le_max_right _ _
        linarith
    choose U hU using hU
    set us : SimpleFunc ℝ (GraphSpace T) := s.map U with hus
    have husx : ∀ x, us x = U (s x) := fun x => rfl
    have hum : MemLp us 2 := by
      refine hs.of_le_mul (c := √(n + 1) * (√(n + 1) * (1 + δ))) us.aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [husx, mul_assoc]
      refine (graph_le_hNorm hT _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      rw [mul_assoc]
      refine (hNorm_le_l1Norm _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      exact (le_add_of_nonneg_right (hNorm_nonneg _)).trans (hU (s x))
    have hex : ∀ i, ∃ v, IsTransform (fun x => coords (us x) i) v := fun i =>
      IsTransform.exists_right (memLp_coord hT hum i)
    choose gu hgu using hex
    set G : ℝ → Fin (2 ^ n) → 𝕜 := fun x i => gu i x with hG
    have hut : IsTransformV (fun x => coords (us x)) G := hgu
    have hvt := h.sub hut
    have a1 := hTM _ _ hut
    have a2 := hvt.integral_hNorm
    have a3 := h.integral_hNorm
    have iu := IsTransformV.l1Norm_integrable fun i => (hut i).left
    have iv := IsTransformV.hNorm_integrable fun i => (hvt i).left
    have iGv := IsTransformV.hNorm_integrable fun i => (hvt i).right
    have iG := IsTransformV.hNorm_integrable fun i => (h i).right
    have iS := IsTransformV.hNorm_integrable fun i => (h i).left
    have isn := hs.norm.integrable_sq
    have iTG : Integrable fun x => ‖T (G x)‖ ^ 2 := by
      have hm : AEStronglyMeasurable (fun x => ‖T (G x)‖) volume := by
        have h1 : AEStronglyMeasurable G volume :=
          (aemeasurable_pi_iff.2 fun i =>
            (hgu i).right.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
        exact ((LinearMap.continuous_of_finiteDimensional T).comp_aestronglyMeasurable h1).norm
      refine ((IsTransformV.hNorm_integrable fun i => (hut i).right).const_mul ((n : ℝ) + 1)).mono'
        (hm.pow 2) (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have := pow_le_pow_left₀ (norm_nonneg _) (hT (G x)) 2
      rwa [mul_pow, hsq] at this
    have hpt : ∀ x, ‖g x‖ ^ 2 ≤ (M ^ 2 + (n + 1)) * ((M ^ 2)⁻¹ * ‖T (G x)‖ ^ 2 +
        hNorm (coords (g x) - G x) ^ 2) + hNorm (coords (g x)) ^ 2 := by
      intro x
      have b1 : ‖T (coords (g x))‖ ≤ ‖T (G x)‖ + √(n + 1) * hNorm (coords (g x) - G x) := by
        have : T (coords (g x)) = T (G x) + T (coords (g x) - G x) := by rw [← map_add]; congr 1; abel
        rw [this]
        exact (norm_add_le _ _).trans (add_le_add_right (hT _) _)
      have b2 : ‖T (coords (g x))‖ ^ 2 ≤ (M ^ 2 + (n + 1)) * ((M ^ 2)⁻¹ * ‖T (G x)‖ ^ 2 +
          hNorm (coords (g x) - G x) ^ 2) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) b1 2).trans ?_
        set p := ‖T (G x)‖
        set q := hNorm (coords (g x) - G x)
        set r := √((n : ℝ) + 1)
        have hM2 : M ^ 2 ≠ 0 := by positivity
        have : (M ^ 2 + (n + 1)) * ((M ^ 2)⁻¹ * p ^ 2 + q ^ 2) - (p + r * q) ^ 2 =
            (r * p / M - M * q) ^ 2 := by
          rw [← hsq]; field_simp; ring
        nlinarith [sq_nonneg (r * p / M - M * q)]
      have b3 : ‖g x‖ ^ 2 ≤ ‖T (coords (g x))‖ ^ 2 + hNorm (coords (g x)) ^ 2 := by
        have e : ‖g x‖ = max ‖T (coords (g x))‖ (eNorm (coords (g x))) := rfl
        have h1 := eNorm_le_hNorm (coords (g x))
        have h2 := eNorm_nonneg (coords (g x))
        rcases max_cases ‖T (coords (g x))‖ (eNorm (coords (g x))) with ⟨h3, _⟩ | ⟨h3, _⟩
        · rw [e, h3]; exact le_add_of_nonneg_right (sq_nonneg _)
        · rw [e, h3]
          exact (pow_le_pow_left₀ h2 h1 2).trans (le_add_of_nonneg_left (sq_nonneg _))
      linarith
    have hpt2 : ∀ x, l1Norm (coords (us x)) ^ 2 + hNorm (coords (s x) - coords (us x)) ^ 2 ≤
        (1 + δ) ^ 2 * ‖s x‖ ^ 2 := by
      intro x
      have := hU (s x)
      have h1 := l1Norm_nonneg (coords (U (s x)))
      have h2 := hNorm_nonneg (coords (s x) - coords (U (s x)))
      rw [husx, ← mul_pow]
      refine le_trans ?_ (pow_le_pow_left₀ (add_nonneg h1 h2) this 2)
      nlinarith [mul_nonneg h1 h2]
    have j1 : Integrable fun x => (M ^ 2)⁻¹ * ‖T (G x)‖ ^ 2 := iTG.const_mul _
    have j2 : Integrable fun x => (M ^ 2)⁻¹ * ‖T (G x)‖ ^ 2 + hNorm (coords (g x) - G x) ^ 2 :=
      j1.add iGv
    have j3 : Integrable fun x => (M ^ 2 + (n + 1)) *
        ((M ^ 2)⁻¹ * ‖T (G x)‖ ^ 2 + hNorm (coords (g x) - G x) ^ 2) := j2.const_mul _
    have c1 : ∫ x, ‖g x‖ ^ 2 ≤ (M ^ 2 + (n + 1)) * ((M ^ 2)⁻¹ * (∫ x, ‖T (G x)‖ ^ 2) +
        ∫ x, hNorm (coords (g x) - G x) ^ 2) + ∫ x, hNorm (coords (g x)) ^ 2 := by
      refine (integral_mono hg.norm.integrable_sq (j3.add iG) hpt).trans (le_of_eq ?_)
      simp only [Pi.add_apply]
      rw [integral_add j3 iG, integral_const_mul, integral_add j1 iGv, integral_const_mul]
    have c2 : (∫ x, l1Norm (coords (us x)) ^ 2) + ∫ x, hNorm (coords (s x) - coords (us x)) ^ 2 ≤
        (1 + δ) ^ 2 * ∫ x, ‖s x‖ ^ 2 := by
      rw [← integral_add iu iv, ← integral_const_mul]
      exact integral_mono (iu.add iv) (isn.const_mul _) hpt2
    have c3 : ∫ x, hNorm (coords (s x)) ^ 2 ≤ (n + 1) * ∫ x, ‖s x‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono iS (isn.const_mul _) fun x => ?_
      have := pow_le_pow_left₀ (hNorm_nonneg _) (hNorm_le_graph (s x)) 2
      rwa [mul_pow, hsq] at this
    have c4 : (M ^ 2)⁻¹ * ∫ x, ‖T (G x)‖ ^ 2 ≤ ∫ x, l1Norm (coords (us x)) ^ 2 := by
      rw [inv_mul_le_iff₀ (by positivity)]; exact a1
    calc _ ≤ _ := c1
      _ ≤ (M ^ 2 + (n + 1)) * ((1 + δ) ^ 2 * ∫ x, ‖s x‖ ^ 2) + (n + 1) * ∫ x, ‖s x‖ ^ 2 := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (a3.le.trans c3)
          rw [a2]; linarith
      _ = _ := by ring
  have hlim : Tendsto (fun δ : ℝ => ((M ^ 2 + (n + 1)) * (1 + δ) ^ 2 + (n + 1)) * ∫ x, ‖s x‖ ^ 2)
      (𝓝[>] 0) (𝓝 ((M ^ 2 + 2 * (n + 1)) * ∫ x, ‖s x‖ ^ 2)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun δ : ℝ => ((M ^ 2 + (n + 1)) * (1 + δ) ^ 2 + (n + 1)) * ∫ x, ‖s x‖ ^ 2 := by
      fun_prop
    refine (this.tendsto 0).trans (le_of_eq ?_)
    congr 1; ring
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ using key δ hδ

/-- The transfer to general functions in `L²`. -/
lemma transform_graph (hT : BoundedOnH T) {M : ℝ} (hM : 0 < M)
    (hTM : ∀ f g : ℝ → Fin (2 ^ n) → 𝕜, IsTransformV f g →
      ∫ x, ‖T (g x)‖ ^ 2 ≤ M ^ 2 * ∫ x, l1Norm (f x) ^ 2)
    {f g : ℝ → GraphSpace T} (hf : MemLp f 2) (hg : MemLp g 2)
    (h : IsTransformV (fun x => coords (f x)) (fun x => coords (g x))) :
    eLpNorm g 2 volume ≤ ENNReal.ofReal √(M ^ 2 + 2 * (n + 1)) * eLpNorm f 2 volume := by
  set C : ℝ≥0∞ := ENNReal.ofReal √(M ^ 2 + 2 * (n + 1)) with hC
  set C' : ℝ≥0∞ := ENNReal.ofReal (n + 1) with hC'
  have hbd : ∀ {f g : ℝ → GraphSpace T} {A : ℝ}, 0 ≤ A → MemLp f 2 → MemLp g 2 →
      ∫ x, ‖g x‖ ^ 2 ≤ A ^ 2 * ∫ x, ‖f x‖ ^ 2 →
      eLpNorm g 2 volume ≤ ENNReal.ofReal A * eLpNorm f 2 volume := by
    intro f g A hA hf hg h
    rw [eLpNorm_two_eq hf, eLpNorm_two_eq hg, ← ENNReal.ofReal_mul hA]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA]
  have key : ∀ ε : ℝ≥0∞, ε ≠ 0 → eLpNorm g 2 volume ≤ C * (eLpNorm f 2 volume + ε) + C' * ε := by
    intro ε hε
    obtain ⟨s, hs, hsm⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt (by simp) hε
    have hex : ∀ i, ∃ v, IsTransform (fun x => coords (s x) i) v := fun i =>
      IsTransform.exists_right (memLp_coord hT hsm i)
    choose gs hgs using hex
    set G : ℝ → GraphSpace T := fun x i => gs i x with hG
    have hst : IsTransformV (fun x => coords (s x)) (fun x => coords (G x)) := hgs
    have hGm : MemLp G 2 := memLp_of_coord fun i => (hgs i).right
    have h1 : eLpNorm G 2 volume ≤ C * eLpNorm s 2 volume :=
      hbd (Real.sqrt_nonneg _) hsm hGm (by
        rw [Real.sq_sqrt (by positivity)]; exact transform_simple hT hM hTM s hsm hGm hst)
    have h2 : eLpNorm (g - G) 2 volume ≤ C' * eLpNorm (f - ⇑s) 2 volume :=
      hbd (by positivity) (hf.sub hsm) (hg.sub hGm)
        (transform_trivial hT (hf.sub hsm) (hg.sub hGm) (h.sub hst))
    have h3 : eLpNorm s 2 volume ≤ eLpNorm f 2 volume + ε := by
      have : (s : ℝ → GraphSpace T) = f - (f - ⇑s) := by abel
      rw [this]
      exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add_right hs.le _)
    have h4 : g = G + (g - G) := by abel
    calc eLpNorm g 2 volume = eLpNorm (G + (g - G)) 2 volume := by rw [← h4]
      _ ≤ eLpNorm G 2 volume + eLpNorm (g - G) 2 volume :=
          eLpNorm_add_le (by norm_num)
      _ ≤ _ := add_le_add (h1.trans (by gcongr)) (h2.trans (by gcongr))
  have hlim : Tendsto (fun ε : ℝ≥0∞ => C * (eLpNorm f 2 volume + ε) + C' * ε) (𝓝[>] 0)
      (𝓝 (C * eLpNorm f 2 volume)) := by
    have h1 : Tendsto (fun ε : ℝ≥0∞ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h2 := (ENNReal.Tendsto.const_mul (a := C) ((tendsto_const_nhds
      (x := eLpNorm f 2 volume)).add h1) (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.const_mul (a := C') h1 (Or.inr ENNReal.ofReal_ne_top))
    simpa using h2
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using key ε (ne_of_gt hε)

/-- On `C¹` functions with compact support the principal value acts on the coordinates. -/
lemma Tame.isTransformV (hT : BoundedOnH T) {f : ℝ → GraphSpace T} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) :
    IsTransformV (fun x => coords (f x)) (fun x => coords (hilbertTransform f x)) := by
  have : CompleteSpace (GraphSpace T) := FiniteDimensional.completeSpace 𝕜 _
  obtain ⟨L, R, ht⟩ := exists_tame hf hs
  intro i
  have hl := memLp_coord hT ht.memLp_self i
  have key : ∀ φ : 𝕜 →L[ℝ] ℝ, ∀ hm : MemLp (fun x => φ (coords (f x) i)) 2,
      ∀ᵐ x : ℝ, φ (coords (hilbertTransform f x) i) = hilbertL2 (hm.toLp _) x := by
    intro φ hm
    set ψ : GraphSpace T →L[ℝ] ℝ := φ.comp ((coordCLM hT i).restrictScalars ℝ) with hψ
    obtain ⟨L', R', ht'⟩ := exists_tame (f := fun x => ψ (f x)) (ψ.contDiff.comp hf)
      (hs.comp_left (map_zero ψ))
    filter_upwards [ht'.hilbertL2_eq] with x hx
    have e := ht.hilbert_clm ψ ht' x
    exact (e.symm.trans hx.symm)
  exact ⟨hl, memLp_coord hT ht.hilbert_memLp i, key RCLike.reCLM _, key RCLike.imCLM _⟩

lemma hilbertConstant_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p C : ℝ≥0∞}
    (h : ∀ f : ℝ → E, ContDiff ℝ 1 f → HasCompactSupport f →
      eLpNorm (hilbertTransform f) p volume ≤ C * eLpNorm f p volume) : hilbertConstant p E ≤ C :=
  sInf_le h

/-- The bound `n + 1` for the Hilbert transform constants. -/
theorem hilbertConstant_le_succ (hT : BoundedOnH T) :
    hilbertConstant 2 (GraphSpace T) ≤ ENNReal.ofReal (n + 1) := by
  refine hilbertConstant_le fun f hf hs => ?_
  obtain ⟨L, R, ht⟩ := exists_tame hf hs
  have h := transform_trivial hT ht.memLp_self ht.hilbert_memLp (Tame.isTransformV hT hf hs)
  rw [eLpNorm_two_eq ht.memLp_self, eLpNorm_two_eq ht.hilbert_memLp,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt h).trans (le_of_eq ?_))
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end Graph

/-- The Hilbert transform constant of `X_n` in `L²` is at most `n + 1`. -/
theorem hilbertConstant_spaceX_le (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    hilbertConstant 2 (SpaceX 𝕜 n) ≤ ENNReal.ofReal (n + 1) :=
  hilbertConstant_le_succ (summation_bounded n)

/-- The Hilbert transform constant of `Y_n` in `L²` is at most `n + 1`. -/
theorem hilbertConstant_spaceY_le_succ (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    hilbertConstant 2 (SpaceY 𝕜 n) ≤ ENNReal.ofReal (n + 1) :=
  hilbertConstant_le_succ (dyadicMatrix_bounded n)

/-- **Main theorem.** The Hilbert transform constant of `Y_n` in `L²` is at most `5 √(n+1)`, over the
real and over the complex numbers. -/
theorem hilbertConstant_spaceY_le (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    hilbertConstant 2 (SpaceY 𝕜 n) ≤ ENNReal.ofReal (5 * √(n + 1)) := by
  refine hilbertConstant_le fun f hf hs => ?_
  obtain ⟨L, R, ht⟩ := exists_tame hf hs
  have hT := dyadicMatrix_bounded (𝕜 := 𝕜) n
  have h := transform_graph hT (M := √(22 * n) + 1) (by positivity)
    (fun f g hfg => hfg.dyadic_strong) ht.memLp_self ht.hilbert_memLp (Tame.isTransformV hT hf hs)
  refine h.trans ?_
  gcongr
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have e1 : √(22 * (n : ℝ)) ^ 2 = 22 * n := Real.sq_sqrt (by positivity)
  have e2 : √((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  rw [mul_pow, e2]
  nlinarith [sq_nonneg (√(22 * (n : ℝ)) - 22)]

end HilbertUmdAllExponents.Line
