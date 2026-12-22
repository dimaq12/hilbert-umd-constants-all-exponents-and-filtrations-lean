import HilbertUmdAllExponents.Statement
import HilbertUmdAllExponents.Zigzag

/-!
# From dyadic martingales to σ-finite filtrations

An estimate for the transforms of dyadic martingales with values in a Banach space holds, with the
same constant, for all martingales with respect to σ-finite filtrations, and conversely.  No
approximation of the filtration is used: the concave function of the dyadic problem decreases in the
mean along every zigzag martingale.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter
open HilbertUmdAllExponents.Dyadic
open scoped ENNReal NNReal Topology

namespace HilbertUmdAllExponents

universe u

section Step

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Jensen's inequality on a set of finite measure, for an increment with mean zero. -/
theorem setIntegral_concave_le {Ω : Type*} {m0 : MeasurableSpace Ω} {ν : Measure Ω} {φ : E → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) (hc : Continuous φ)
    {A : Set Ω} (hA : ν A ≠ ∞) {D : Ω → E} (hD : IntegrableOn D A ν)
    (hi : IntegrableOn (fun ω => φ (D ω)) A ν) (h0 : ∫ ω in A, D ω ∂ν = 0) :
    ∫ ω in A, φ (D ω) ∂ν ≤ ν.real A * φ 0 := by
  rcases eq_or_ne (ν A) 0 with h | h
  · rw [Measure.restrict_eq_zero.2 h, integral_zero_measure, measureReal_def, h]; simp
  · have h1 := (hφ.set_average_mem_hypograph hc.continuousOn isClosed_univ h hA
      (ae_of_all _ fun _ => Set.mem_univ _) hD hi).2
    simp only [setAverage_eq, h0, smul_zero, smul_eq_mul] at h1
    have h2 : 0 < ν.real A := ENNReal.toReal_pos h hA
    rwa [inv_mul_le_iff₀ h2] at h1

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]

/-- The increment of a zigzag martingale. -/
def zigStep (ε : 𝕜) (d : E) : E × E := (d, ε • d)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem continuous_zigStep (ε : 𝕜) : Continuous (zigStep (E := E) ε) := by
  unfold zigStep; fun_prop

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem norm_zigStep {ε : 𝕜} (hε : ‖ε‖ = 1) (d : E) : ‖zigStep ε d‖ = ‖d‖ := by
  rw [zigStep, Prod.norm_mk, norm_smul, hε, one_mul, max_self]

/-- The mean of the concave function does not increase in one step.  Here `Z` is measurable with
respect to the smaller σ-algebra and the increment `D` has integral zero over all its sets. -/
theorem integral_step_le {Ω : Type*} {𝒢 m0 : MeasurableSpace Ω} {ν : Measure Ω} {p C : ℝ} (hp : 1 ≤ p) {G : E × E → ℝ} (hG : Continuous G)
    (hb : ∀ z, |G z| ≤ C * ‖z‖ ^ p) {ε : 𝕜} (hε : ‖ε‖ = 1)
    (hcon : ∀ z, ConcaveOn ℝ Set.univ fun d : E => G (z + zigStep ε d))
    [IsFiniteMeasure ν] (hle : 𝒢 ≤ m0) {Z : Ω → E × E} {D : Ω → E}
    (hZm : StronglyMeasurable[𝒢] Z) (hZ : MemLp Z (ENNReal.ofReal p) ν)
    (hD : MemLp D (ENNReal.ofReal p) ν)
    (h0 : ∀ A, MeasurableSet[𝒢] A → ∫ ω in A, D ω ∂ν = 0) :
    ∫ ω, G (Z ω + zigStep ε (D ω)) ∂ν ≤ ∫ ω, G (Z ω) ∂ν := by
  have hp0 : 0 ≤ p := by linarith
  have hC : 0 ≤ C ∨ ∀ z, G z = 0 := by
    by_cases h : 0 ≤ C
    · exact Or.inl h
    · refine Or.inr fun z => abs_nonpos_iff.1 ((hb z).trans ?_)
      exact mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le (Real.rpow_nonneg (norm_nonneg _) _)
  rcases hC with hC | hC
  swap
  · simp [hC]
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hDi : Integrable D ν := hD.integrable hone
  borelize (E × E)
  have hZ' : Measurable[𝒢] Z := hZm.measurable
  have : TopologicalSpace.SeparableSpace (Set.range Z ∪ {0} : Set (E × E)) :=
    hZm.separableSpace_range_union_singleton
  have hmem : (0 : E × E) ∈ (Set.range Z ∪ {0} : Set (E × E)) := by simp
  set S : ℕ → @SimpleFunc Ω 𝒢 (E × E) := fun n =>
    @SimpleFunc.approxOn (E × E) Ω _ _ _ 𝒢 Z hZ' (Set.range Z ∪ {0}) 0 hmem _ n with hS
  have hSle : ∀ n ω, ‖S n ω‖ ≤ 2 * ‖Z ω‖ := fun n ω => by
    rw [two_mul]
    exact @SimpleFunc.norm_approxOn_zero_le Ω (E × E) 𝒢 _ _ _ Z hZ' _ hmem _ ω n
  have hSlim : ∀ ω, Tendsto (fun n => S n ω) atTop (𝓝 (Z ω)) := fun ω =>
    @SimpleFunc.tendsto_approxOn (E × E) Ω _ _ _ 𝒢 Z hZ' _ 0 hmem _ ω
      (subset_closure (Or.inl ⟨ω, rfl⟩))
  -- domination
  set W : Ω → ℝ := fun ω => 2 * ‖Z ω‖ + ‖D ω‖ with hW
  have hWm : MemLp W (ENNReal.ofReal p) ν := (hZ.norm.const_mul 2).add hD.norm
  have hWi : Integrable (fun ω => C * W ω ^ p) ν := by
    have h1 := hWm.integrable_norm_rpow (by simpa using by linarith) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0] at h1
    refine (h1.congr (ae_of_all _ fun ω => ?_)).const_mul C
    have : 0 ≤ W ω := by simp only [hW]; positivity
    simp only [Real.norm_of_nonneg this]
  have hdom : ∀ w : E × E, ∀ ω, ‖w‖ ≤ W ω → ‖G w‖ ≤ C * W ω ^ p := fun w ω h =>
    (hb w).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h hp0) hC)
  have hd1 : ∀ n ω, ‖S n ω + zigStep ε (D ω)‖ ≤ W ω := fun n ω =>
    (norm_add_le _ _).trans (add_le_add (hSle n ω) (norm_zigStep hε _).le)
  have hd2 : ∀ n ω, ‖S n ω‖ ≤ W ω := fun n ω =>
    (hSle n ω).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hSm : ∀ n, StronglyMeasurable (S n) := fun n =>
    StronglyMeasurable.mono (@SimpleFunc.stronglyMeasurable Ω (E × E) 𝒢 _ (S n)) hle
  have hzm : AEStronglyMeasurable (fun ω => zigStep ε (D ω)) ν :=
    (continuous_zigStep ε).comp_aestronglyMeasurable hD.aestronglyMeasurable
  have m1 : ∀ n, AEStronglyMeasurable (fun ω => G (S n ω + zigStep ε (D ω))) ν := fun n =>
    hG.comp_aestronglyMeasurable ((hSm n).aestronglyMeasurable.add hzm)
  have m2 : ∀ n, AEStronglyMeasurable (fun ω => G (S n ω)) ν := fun n =>
    hG.comp_aestronglyMeasurable (hSm n).aestronglyMeasurable
  have t1 : Tendsto (fun n => ∫ ω, G (S n ω + zigStep ε (D ω)) ∂ν) atTop
      (𝓝 (∫ ω, G (Z ω + zigStep ε (D ω)) ∂ν)) :=
    tendsto_integral_of_dominated_convergence _ m1 hWi
      (fun n => ae_of_all _ fun ω => hdom _ ω (hd1 n ω))
      (ae_of_all _ fun ω => (hG.tendsto _).comp ((hSlim ω).add_const _))
  have t2 : Tendsto (fun n => ∫ ω, G (S n ω) ∂ν) atTop (𝓝 (∫ ω, G (Z ω) ∂ν)) :=
    tendsto_integral_of_dominated_convergence _ m2 hWi
      (fun n => ae_of_all _ fun ω => hdom _ ω (hd2 n ω))
      (ae_of_all _ fun ω => (hG.tendsto _).comp (hSlim ω))
  refine le_of_tendsto_of_tendsto' t1 t2 fun n => ?_
  -- the estimate for simple functions
  have i1 : Integrable (fun ω => G (S n ω + zigStep ε (D ω))) ν :=
    hWi.mono' (m1 n) (ae_of_all _ fun ω => hdom _ ω (hd1 n ω))
  have i2 : Integrable (fun ω => G (S n ω)) ν :=
    hWi.mono' (m2 n) (ae_of_all _ fun ω => hdom _ ω (hd2 n ω))
  set R := @SimpleFunc.range Ω (E × E) 𝒢 (S n) with hR
  have hfib : ∀ z, MeasurableSet[𝒢] (S n ⁻¹' {z}) := fun z =>
    @SimpleFunc.measurableSet_fiber Ω (E × E) 𝒢 (S n) z
  have hun : ⋃ z ∈ R, S n ⁻¹' {z} = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => ?_
    simp only [Set.mem_iUnion]
    exact ⟨S n ω, @SimpleFunc.mem_range_self Ω (E × E) 𝒢 (S n) ω, rfl⟩
  have hdis : Set.Pairwise (↑R) (Function.onFun Disjoint fun z => S n ⁻¹' {z}) := by
    intro z _ w _ hzw
    exact Disjoint.preimage _ (Set.disjoint_singleton.2 hzw)
  have hdec : ∀ {φ : Ω → ℝ}, Integrable φ ν → ∫ ω, φ ω ∂ν = ∑ z ∈ R, ∫ ω in S n ⁻¹' {z}, φ ω ∂ν := by
    intro φ hφ
    rw [← integral_biUnion_finset R (fun z _ => hle _ (hfib z)) hdis fun z _ => hφ.integrableOn, hun,
      setIntegral_univ]
  rw [hdec i1, hdec i2]
  refine Finset.sum_le_sum fun z _ => ?_
  have e1 : ∫ ω in S n ⁻¹' {z}, G (S n ω + zigStep ε (D ω)) ∂ν =
      ∫ ω in S n ⁻¹' {z}, G (z + zigStep ε (D ω)) ∂ν :=
    setIntegral_congr_fun (hle _ (hfib z)) fun ω hω => by
      have hω : S n ω = z := hω
      simp only [hω]
  have e2 : ∫ ω in S n ⁻¹' {z}, G (S n ω) ∂ν = ν.real (S n ⁻¹' {z}) * G z := by
    rw [setIntegral_congr_fun (g := fun _ => G z) (hle _ (hfib z)) fun ω hω => by
      have hω : S n ω = z := hω
      simp only [hω], setIntegral_const, smul_eq_mul]
  have hz0 : zigStep ε (0 : E) = 0 := by simp [zigStep]
  have hcz : Continuous fun d : E => G (z + zigStep ε d) :=
    hG.comp (continuous_const.add (continuous_zigStep ε))
  have i3 : IntegrableOn (fun ω => G (z + zigStep ε (D ω))) (S n ⁻¹' {z}) ν := by
    refine (i1.integrableOn (s := S n ⁻¹' {z})).congr_fun (fun ω hω => ?_) (hle _ (hfib z))
    have hω : S n ω = z := hω
    simp only [hω]
  have := setIntegral_concave_le (hcon z) hcz (measure_ne_top ν _) hDi.integrableOn i3 (h0 _ (hfib z))
  rw [hz0, add_zero] at this
  rw [e1, e2]; exact this

end Step

/-! ### All σ-finite filtrations -/

section General

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]

/-- The estimate on a set of finite measure of the first σ-algebra. -/
theorem setIntegral_transform_le [CompleteSpace E] {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    (h : DyadicBound p 𝕜 E C) {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : ℕ → MeasurableSpace Ω) (hle : ∀ k, ℱ k ≤ m0) (hmono : Monotone ℱ) (f : ℕ → Ω → E)
    (hfm : ∀ k, StronglyMeasurable[ℱ k] (f k)) (hfp : ∀ k, MemLp (f k) (ENNReal.ofReal p) μ)
    (hmart : ∀ k, ∀ B, MeasurableSet[ℱ k] B → μ B < ∞ → ∫ ω in B, f k ω ∂μ = ∫ ω in B, f (k + 1) ω ∂μ)
    (ε : ℕ → 𝕜) (hε : ∀ k, ‖ε k‖ = 1) {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) (hAf : μ A < ∞) (m : ℕ) :
    ∫ ω in A, ‖∑ k ∈ Finset.range m, ε k • (f (k + 1) ω - f k ω)‖ ^ p ∂μ ≤
      C ^ p * ∫ ω in A, ‖f m ω - f 0 ω‖ ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have : IsFiniteMeasure (μ.restrict A) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  set ν := μ.restrict A with hν
  have hfν : ∀ k, MemLp (f k) (ENNReal.ofReal p) ν := fun k => (hfp k).mono_measure Measure.restrict_le_self
  set S : ℕ → Ω → E := fun k ω => ∑ j ∈ Finset.range k, ε j • (f (j + 1) ω - f j ω) with hS
  set Z : ℕ → Ω → E × E := fun k ω => (f k ω - f 0 ω, S k ω) with hZ
  have hSm : ∀ k, StronglyMeasurable[ℱ k] (S k) := fun k => by
    refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    exact (((hfm (j + 1)).mono (hmono (by omega))).sub ((hfm j).mono (hmono (by omega)))).const_smul _
  have hSp : ∀ k, MemLp (S k) (ENNReal.ofReal p) ν := fun k =>
    memLp_finsetSum _ fun j _ => ((hfν (j + 1)).sub (hfν j)).const_smul _
  have hZm : ∀ k, StronglyMeasurable[ℱ k] (Z k) := fun k =>
    ((hfm k).sub ((hfm 0).mono (hmono (Nat.zero_le k)))).prodMk (hSm k)
  have hZp : ∀ k, MemLp (Z k) (ENNReal.ofReal p) ν := fun k => MemLp.of_fst_snd ⟨(hfν k).sub (hfν 0), hSp k⟩
  set G := bellman (E := E) p 𝕜 C with hG
  have hbd := abs_bellman_le (𝕜 := 𝕜) (E := E) hp0.le hC h
  have hGc := continuous_bellman (𝕜 := 𝕜) (E := E) hp0.le hC h
  have hGi : ∀ k, Integrable (fun ω => G (Z k ω)) ν := fun k => by
    have h1 := (hZp k).integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    exact (h1.const_mul (C ^ p)).mono' (hGc.comp_aestronglyMeasurable (hZp k).aestronglyMeasurable)
      (ae_of_all _ fun ω => hbd _)
  have hstep : ∀ k, ∫ ω, G (Z (k + 1) ω) ∂ν ≤ ∫ ω, G (Z k ω) ∂ν := fun k => by
    have e : ∀ ω, Z (k + 1) ω = Z k ω + zigStep (ε k) (f (k + 1) ω - f k ω) := fun ω => by
      simp only [hZ, hS, zigStep, Prod.mk_add_mk, Finset.sum_range_succ]
      congr 1; abel
    simp only [e]
    refine integral_step_le hp hGc hbd (hε k) (fun z => concaveOn_bellman hp0.le hC h (hε k) z) (hle k)
      (hZm k) (hZp k) ((hfν (k + 1)).sub (hfν k)) fun B hB => ?_
    have hBA : MeasurableSet[ℱ k] (B ∩ A) := hB.inter (hmono (Nat.zero_le k) _ hA)
    have hfin : μ (B ∩ A) < ∞ := (measure_mono Set.inter_subset_right).trans_lt hAf
    have hi : ∀ j, IntegrableOn (f j) (B ∩ A) μ := fun j => by
      have := ((hfν j).integrable hone).integrableOn (s := B)
      rwa [IntegrableOn, hν, Measure.restrict_restrict (hle k _ hB)] at this
    rw [hν, Measure.restrict_restrict (hle k _ hB)]
    change ∫ ω in B ∩ A, (f (k + 1) ω - f k ω) ∂μ = 0
    rw [integral_sub (hi _) (hi _), hmart k _ hBA hfin, sub_self]
  have hall : ∀ k, ∫ ω, G (Z k ω) ∂ν ≤ 0 := fun k => by
    induction k with
    | zero =>
      have e : ∀ ω, Z 0 ω = 0 := fun ω => by simp [hZ, hS]
      simp only [e]
      rw [integral_const, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (bellman_zero hp0 h)
    | succ k ih => exact (hstep k).trans ih
  have j1 : Integrable (fun ω => ‖S m ω‖ ^ p) ν := by
    have h1 := (hSp m).integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h1
  have j2 : Integrable (fun ω => ‖f m ω - f 0 ω‖ ^ p) ν := by
    have h1 := ((hfν m).sub (hfν 0)).integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h1
  have h3 : ∫ ω, (‖S m ω‖ ^ p - C ^ p * ‖f m ω - f 0 ω‖ ^ p) ∂ν ≤ ∫ ω, G (Z m ω) ∂ν :=
    integral_mono (j1.sub (j2.const_mul _)) (hGi m) fun ω => gain_le_bellman h (Z m ω)
  rw [integral_sub j1 (j2.const_mul _), integral_const_mul] at h3
  linarith [hall m]

theorem lintegral_rpow_eq {Ω F : Type*} [NormedAddCommGroup F] {m0 : MeasurableSpace Ω} {ν : Measure Ω}
    {p : ℝ} (hp : 0 < p) {g : Ω → F} (hg : MemLp g (ENNReal.ofReal p) ν) :
    ∫⁻ ω, ‖g ω‖ₑ ^ p ∂ν = ENNReal.ofReal (∫ ω, ‖g ω‖ ^ p ∂ν) := by
  have h1 := hg.integrable_norm_rpow (by simpa using hp) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at h1
  rw [ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  refine lintegral_congr fun ω => ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]

theorem eLpNorm_ofReal {Ω F : Type*} [NormedAddCommGroup F] {m0 : MeasurableSpace Ω} {ν : Measure Ω}
    {p : ℝ} (hp : 0 < p) {g : Ω → F} (hg : AEStronglyMeasurable g ν) :
    eLpNorm g (ENNReal.ofReal p) ν = (∫⁻ ω, ‖g ω‖ₑ ^ p ∂ν) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp.le]

/-- **From dyadic martingales to σ-finite filtrations.**  The constant does not change. -/
theorem DyadicBound.umdBound [CompleteSpace E] {p : ℝ} (hp : 1 ≤ p) {C : ℝ≥0}
    (h : DyadicBound p 𝕜 E C) :
    HilbertUMD.UMDBound.{u} (ENNReal.ofReal p) (ContinuousLinearMap.id 𝕜 E) C := by
  intro Ω mΩ μ hμ m hm ℱ hℱ f hf ε hε
  have hp0 : 0 < p := by linarith
  -- extension of the index set
  set ι : ℕ → Fin (m + 1) := fun k => ⟨min k m, by omega⟩ with hι
  have hιm : Monotone ι := fun k l hkl => by
    change min k m ≤ min l m; omega
  set f' : ℕ → Ω → E := fun k => f (ι k) with hf'
  set ε' : ℕ → 𝕜 := fun k => if hk : k < m then ε ⟨k, hk⟩ else 1 with hε'
  have hε1 : ∀ k, ‖ε' k‖ = 1 := fun k => by
    simp only [hε']; split_ifs
    · exact hε _
    · exact norm_one
  have e1 : ∀ k : Fin m, k.succ = ι (k + 1) := fun k => Fin.ext (by simp [hι])
  have e2 : ∀ k : Fin m, k.castSucc = ι k := fun k => Fin.ext (by simp [hι])
  set g : Ω → E := fun ω => ∑ k ∈ Finset.range m, ε' k • (f' (k + 1) ω - f' k ω) with hg
  have hT : HilbertUMD.martingaleTransform (ContinuousLinearMap.id 𝕜 E) ε f = g := by
    funext ω
    rw [HilbertUMD.martingaleTransform, hg]
    simp only [Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [e1, e2]
    simp only [hε', k.2, dite_true, Fin.eta]; rfl
  have hd : HilbertUMD.differenceSum f = fun ω => f' m ω - f' 0 ω := by
    funext ω
    rw [HilbertUMD.differenceSum, ← Finset.sum_range_sub (fun k => f' k ω) m, Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [e1, e2]
  rw [hT, hd]
  have hfp : ∀ k, MemLp (f' k) (ENNReal.ofReal p) μ := fun k => hf.memLp _
  have hgp : MemLp g (ENNReal.ofReal p) μ := memLp_finsetSum _ fun k _ =>
    ((hfp (k + 1)).sub (hfp k)).const_smul _
  have hdp : MemLp (fun ω => f' m ω - f' 0 ω) (ENNReal.ofReal p) μ := (hfp m).sub (hfp 0)
  -- exhaustion by sets of the first σ-algebra
  have : SigmaFinite (μ.trim (ℱ.le (ι 0))) := hℱ.SigmaFinite _
  set A : ℕ → Set Ω := @spanningSets Ω (ℱ (ι 0)) (μ.trim (ℱ.le (ι 0))) _ with hA
  have hAm : ∀ n, MeasurableSet[ℱ (ι 0)] (A n) := fun n =>
    @measurableSet_spanningSets Ω (ℱ (ι 0)) (μ.trim (ℱ.le (ι 0))) _ n
  have hAf : ∀ n, μ (A n) < ∞ := fun n => by
    rw [← trim_measurableSet_eq (ℱ.le (ι 0)) (hAm n)]
    exact @measure_spanningSets_lt_top Ω (ℱ (ι 0)) (μ.trim (ℱ.le (ι 0))) _ n
  have hAmono : Monotone A := @monotone_spanningSets Ω (ℱ (ι 0)) (μ.trim (ℱ.le (ι 0))) _
  have hAun : ⋃ n, A n = Set.univ := @iUnion_spanningSets Ω (ℱ (ι 0)) (μ.trim (ℱ.le (ι 0))) _
  have hCp : ENNReal.ofReal ((C : ℝ) ^ p) = (C : ℝ≥0∞) ^ p := by
    rw [← ENNReal.ofReal_rpow_of_nonneg C.coe_nonneg hp0.le, ENNReal.ofReal_coe_nnreal]
  have key : ∀ n, ∫⁻ ω in A n, ‖g ω‖ₑ ^ p ∂μ ≤ (C : ℝ≥0∞) ^ p * ∫⁻ ω, ‖f' m ω - f' 0 ω‖ₑ ^ p ∂μ := by
    intro n
    have h1 := setIntegral_transform_le hp C.coe_nonneg h (fun k => ℱ (ι k)) (fun k => ℱ.le _)
      (fun k l hkl => ℱ.mono (hιm hkl)) f' (fun k => hf.stronglyAdapted _) hfp
      (fun k B hB hBf => hf.setIntegral_eq _ _ (hιm (Nat.le_succ k)) B hB hBf) ε' hε1 (hAm n) (hAf n) m
    rw [lintegral_rpow_eq hp0 (hgp.mono_measure Measure.restrict_le_self)]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg C.coe_nonneg _), hCp,
      ← lintegral_rpow_eq hp0 (hdp.mono_measure Measure.restrict_le_self)]
    gcongr
    exact Measure.restrict_le_self
  have hfull : ∫⁻ ω, ‖g ω‖ₑ ^ p ∂μ ≤ (C : ℝ≥0∞) ^ p * ∫⁻ ω, ‖f' m ω - f' 0 ω‖ₑ ^ p ∂μ := by
    rw [← setLIntegral_univ, ← hAun, setLIntegral_iUnion_of_directed _ hAmono.directed_le]
    exact iSup_le key
  rw [eLpNorm_ofReal hp0 hgp.aestronglyMeasurable, eLpNorm_ofReal hp0 hdp.aestronglyMeasurable]
  refine (ENNReal.rpow_le_rpow hfull (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
    ENNReal.rpow_one]

end General

/-! ### The dyadic filtration as a special case -/

section Cube

variable {n : ℕ}

theorem splice_splice (k : ℕ) (ω η : Cube n) : splice k (splice k ω η) (splice k η ω) = ω := by
  funext i; simp only [splice]; split_ifs <;> rfl

/-- Conditional averages have the same sums over the sets determined by the first coordinates. -/
theorem sum_condAvg {E : Type*} [AddCommGroup E] [Module ℝ E] (k : ℕ) (f : Cube n → E) (ψ : Cube n → ℝ)
    (hψ : ∀ ω η, ψ (splice k ω η) = ψ ω) : ∑ ω, ψ ω • condAvg k f ω = ∑ ω, ψ ω • f ω := by
  have h1 : ∑ ω, ψ ω • condAvg k f ω =
      ((2 : ℝ) ^ n)⁻¹ • ∑ q : Cube n × Cube n, ψ (splice k q.1 q.2) • f (splice k q.1 q.2) := by
    rw [Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [condAvg, avg, hψ, ← Finset.smul_sum]
    rw [smul_comm]
  have h2 : ∑ q : Cube n × Cube n, ψ (splice k q.1 q.2) • f (splice k q.1 q.2) =
      ∑ q : Cube n × Cube n, ψ q.1 • f q.1 := by
    have hinv : Function.Involutive fun q : Cube n × Cube n => (splice k q.1 q.2, splice k q.2 q.1) :=
      fun q => Prod.ext (splice_splice k q.1 q.2) (splice_splice k q.2 q.1)
    exact Equiv.sum_comp (hinv.toPerm _) fun q : Cube n × Cube n => ψ q.1 • f q.1
  have hc : ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n = 1 := inv_mul_cancel₀ (by positivity)
  rw [h1, h2, Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  push_cast
  rw [hc, one_smul]

/-- The σ-algebra generated by the first `k` coordinates. -/
def cubeAlgebra (n k : ℕ) : MeasurableSpace (ULift.{u} (Cube n)) :=
  MeasurableSpace.comap (fun ω => splice k ω.down fun _ => false) ⊤

/-- The dyadic filtration of the cube. -/
def cubeFiltration (n : ℕ) : @Filtration (ULift.{u} (Cube n)) (Fin (n + 1)) _ ⊤ :=
  @Filtration.mk (ULift.{u} (Cube n)) (Fin (n + 1)) _ ⊤ (fun k => cubeAlgebra n k)
    (by
      intro k l hkl
      rintro s ⟨B, -, rfl⟩
      refine ⟨(fun η : Cube n => splice k η fun _ => false) ⁻¹' B, trivial, ?_⟩
      ext ω
      have e : splice (k : ℕ) (splice (l : ℕ) ω.down fun _ => false) (fun _ => false) =
          splice (k : ℕ) ω.down fun _ => false := by
        funext i
        have hkl : (k : ℕ) ≤ l := hkl
        simp only [splice]
        split_ifs <;> first | rfl | omega
      simp only [Set.mem_preimage, e])
    (fun _ => le_top)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem condAvg_splice (k : ℕ) (f : Cube n → E) (ω η : Cube n) :
    condAvg k f (splice k ω η) = condAvg k f ω := by
  have h : ∀ ξ, splice k (splice k ω η) ξ = splice k ω ξ := fun ξ => by
    funext i; simp only [splice]; split_ifs <;> rfl
  simp only [condAvg, h]

theorem cube_isLpMartingale [CompleteSpace E] (p : ℝ≥0∞) (f : Cube n → E) :
    @HilbertUMD.IsLpMartingale (ULift.{u} (Cube n)) (Fin (n + 1)) E ⊤ _ _ _
      (fun k ω => condAvg k f ω.down) (cubeFiltration n) p (@Measure.count _ ⊤) := by
  letI : MeasurableSpace (ULift.{u} (Cube n)) := ⊤
  have : MeasurableSingletonClass (ULift.{u} (Cube n)) := ⟨fun _ => trivial⟩
  have : DiscreteMeasurableSpace (ULift.{u} (Cube n)) := ⟨fun _ => trivial⟩
  refine ⟨fun k => ?_, fun k => MemLp.of_discrete, fun i j hij s hs _ => ?_⟩
  · have hm : Measurable[cubeAlgebra.{u} n k] fun ω : ULift.{u} (Cube n) =>
        splice (k : ℕ) ω.down fun _ => false := by
      rintro B -
      exact ⟨B, trivial, rfl⟩
    have e : (fun ω : ULift.{u} (Cube n) => condAvg k f ω.down) =
        (fun η : Cube n => condAvg k f η) ∘ fun ω => splice (k : ℕ) ω.down fun _ => false :=
      funext fun ω => (condAvg_splice (k : ℕ) f ω.down _).symm
    change StronglyMeasurable[cubeAlgebra.{u} n k] fun ω : ULift.{u} (Cube n) => condAvg k f ω.down
    rw [e]
    exact (StronglyMeasurable.of_discrete (f := fun η : Cube n => condAvg k f η)).comp_measurable hm
  · obtain ⟨B, -, rfl⟩ := hs
    classical
    have gen : ∀ l : Fin (n + 1), i ≤ l →
        ∫ ω in (fun ω : ULift.{u} (Cube n) => splice (i : ℕ) ω.down fun _ => false) ⁻¹' B,
          condAvg l f ω.down ∂Measure.count =
        ∑ ω : Cube n, (if splice (i : ℕ) ω (fun _ => false) ∈ B then (1 : ℝ) else 0) • f ω := by
      intro l hl
      have hl : (i : ℕ) ≤ l := hl
      rw [← integral_indicator (MeasurableSpace.measurableSet_top), integral_count,
        ← sum_condAvg (l : ℕ) f]
      · rw [← Equiv.ulift.symm.sum_comp]
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp only [Set.indicator_apply, Set.mem_preimage, Equiv.ulift_symm_down]
        split_ifs <;> simp
      · intro ω η
        have e : splice (i : ℕ) (splice (l : ℕ) ω η) (fun _ => false) =
            splice (i : ℕ) ω fun _ => false := by
          funext a; simp only [splice]; split_ifs <;> first | rfl | omega
        rw [e]
    exact (gen i le_rfl).trans (gen j hij).symm

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]

/-- The estimate for σ-finite filtrations contains the dyadic one, in every universe. -/
theorem dyadicBound_of_umdBound [CompleteSpace E] {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (h : HilbertUMD.UMDBound.{u} (ENNReal.ofReal p) (ContinuousLinearMap.id 𝕜 E) C) :
    DyadicBound p 𝕜 E C := by
  intro n ε hε f
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : ∀ ω : Cube 0, trans ε f ω = 0 := fun ω => by simp [Dyadic.trans]
    simp only [e, norm_zero, Real.zero_rpow hp.ne']
    rw [avg_const]
    exact mul_nonneg (Real.rpow_nonneg C.coe_nonneg _) (avg_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _)
  letI : MeasurableSpace (ULift.{u} (Cube n)) := ⊤
  have : MeasurableSingletonClass (ULift.{u} (Cube n)) := ⟨fun _ => trivial⟩
  have : DiscreteMeasurableSpace (ULift.{u} (Cube n)) := ⟨fun _ => trivial⟩
  have h1 := h (ULift.{u} (Cube n)) ⊤ Measure.count inferInstance n hn (cubeFiltration n)
    ⟨fun i => inferInstance⟩ _ (cube_isLpMartingale (ENNReal.ofReal p) f) (fun k => ε k) fun k => hε k
  have e1 : HilbertUMD.martingaleTransform (ContinuousLinearMap.id 𝕜 E) (fun k : Fin n => ε k)
      (fun (k : Fin (n + 1)) (ω : ULift.{u} (Cube n)) => condAvg k f ω.down) =
        fun ω => trans ε f ω.down := by
    funext ω
    simp only [HilbertUMD.martingaleTransform, Dyadic.trans, Finset.sum_range]; rfl
  have e2 : HilbertUMD.differenceSum
      (fun (k : Fin (n + 1)) (ω : ULift.{u} (Cube n)) => condAvg k f ω.down) =
        fun ω => f ω.down - avg f := by
    funext ω
    have := Finset.sum_range_sub (fun k => condAvg k f ω.down) n
    rw [condAvg_self, condAvg_zero, Finset.sum_range] at this
    exact this
  rw [e1, e2, eLpNorm_ofReal hp (MemLp.of_discrete (p := ENNReal.ofReal p)).aestronglyMeasurable,
    eLpNorm_ofReal hp (MemLp.of_discrete (p := ENNReal.ofReal p)).aestronglyMeasurable,
    lintegral_rpow_eq hp MemLp.of_discrete,
    lintegral_rpow_eq hp MemLp.of_discrete, integral_count, integral_count,
    ← Equiv.ulift.symm.sum_comp, ← Equiv.ulift.symm.sum_comp] at h1
  simp only [Equiv.ulift_symm_down] at h1
  set a := ∑ ω, ‖trans ε f ω‖ ^ p with ha
  set b := ∑ ω, ‖f ω - avg f‖ ^ p with hb
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have h2 := ENNReal.rpow_le_rpow h1 hp.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one, ENNReal.rpow_one, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg C.coe_nonneg hp.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg C.coe_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg C.coe_nonneg _) hb0)] at h2
  simp only [avg, smul_eq_mul] at h2 ⊢
  rw [← mul_assoc, mul_comm ((C : ℝ) ^ p), mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The estimates for σ-finite filtrations and for dyadic martingales are equivalent, with the same
constant. -/
theorem umdBound_iff_dyadicBound [CompleteSpace E] {p : ℝ} (hp : 1 ≤ p) {C : ℝ≥0} :
    HilbertUMD.UMDBound.{u} (ENNReal.ofReal p) (ContinuousLinearMap.id 𝕜 E) C ↔ DyadicBound p 𝕜 E C :=
  ⟨dyadicBound_of_umdBound (by linarith), fun h => h.umdBound hp⟩

end Cube

end HilbertUmdAllExponents
