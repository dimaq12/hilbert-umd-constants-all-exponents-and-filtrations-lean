import HilbertUmdAllExponents.Extrapolation.Above
import HilbertUmdAllExponents.Line.Operator
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Duality

For a finite dimensional space, an estimate for the Hilbert transform in `L^r` is equivalent to the
estimate with the same constant for the dual space in `L^s`, where `1/r + 1/s = 1`.  Together with the
extrapolation to larger exponents this gives the estimates for all exponents.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Manifold

universe u

namespace HilbertUmdAllExponents.Extrapolation

open Line

/-! ### Skew-symmetry -/

theorem closure_skew_closure {p q : L2 × L2} (hp : p ∈ conjugatePairs.topologicalClosure)
    (hq : q ∈ conjugatePairs.topologicalClosure) : inner ℝ p.1 q.2 = -inner ℝ p.2 q.1 := by
  have hc : IsClosed {p : L2 × L2 | inner ℝ p.1 q.2 = -inner ℝ p.2 q.1} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  exact closure_minimal (fun p hp => closure_skew hp hq) hc hp

theorem integral_skew_real {f g : ℝ → ℝ} {L R L' R' : ℝ} (hf : Tame f L R) (hg : Tame g L' R') :
    ∫ x, f x * hilbertTransform g x = -∫ x, hilbertTransform f x * g x := by
  have h := closure_skew_closure (hilbertL2_mem (hf.memLp_self.toLp f)) (hilbertL2_mem (hg.memLp_self.toLp g))
  rwa [inner_eq_integral hf.memLp_self.coeFn_toLp hg.hilbertL2_eq,
    inner_eq_integral hf.hilbertL2_eq hg.memLp_self.coeFn_toLp] at h

theorem integrable_tame {f g : ℝ → ℝ} {L R L' R' : ℝ} (hf : Tame f L R) (hg : Tame g L' R') :
    Integrable fun x => f x * hilbertTransform g x := by
  refine ((hf.cont.mul (continuous_hilbert hg)).integrable_of_hasCompactSupport ?_)
  refine HasCompactSupport.mul_right ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun x hx => hf.supp x ?_
  rw [mem_closedBall, dist_zero_right, not_le, Real.norm_eq_abs] at hx
  exact hx.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Hilbert transform is skew-symmetric with respect to the duality pairing. -/
theorem integral_skew {f : ℝ → E} {g : ℝ → StrongDual ℝ E} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) :
    ∫ x, hilbertTransform g x (f x) = -∫ x, g x (hilbertTransform f x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set b := Module.finBasis ℝ E with hb
  set c : Fin (Module.finrank ℝ E) → StrongDual ℝ E := fun i => LinearMap.toContinuousLinearMap (b.coord i)
    with hc
  set e : Fin (Module.finrank ℝ E) → StrongDual ℝ E →L[ℝ] ℝ := fun i =>
    ContinuousLinearMap.apply ℝ ℝ (b i) with he
  have hexp : ∀ (φ : StrongDual ℝ E) (v : E), φ v = ∑ i, c i v * e i φ := fun φ v => by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]; rfl
  obtain ⟨_, _, tf⟩ := exists_tame hf hfs
  obtain ⟨_, _, tg⟩ := exists_tame hg hgs
  have t1 : ∀ i, ∃ L R, Tame (fun x => c i (f x)) L R := fun i =>
    exists_tame ((c i).contDiff.comp hf) (hfs.comp_left (map_zero (c i)))
  have t2 : ∀ i, ∃ L R, Tame (fun x => e i (g x)) L R := fun i =>
    exists_tame ((e i).contDiff.comp hg) (hgs.comp_left (map_zero (e i)))
  choose L1 R1 t1 using t1
  choose L2 R2 t2 using t2
  have e1 : ∀ x, hilbertTransform g x (f x) =
      ∑ i, c i (f x) * hilbertTransform (fun x => e i (g x)) x := fun x => by
    rw [hexp]
    exact Finset.sum_congr rfl fun i _ => by rw [tg.hilbert_clm (e i) (t2 i)]
  have e2 : ∀ x, g x (hilbertTransform f x) =
      ∑ i, hilbertTransform (fun x => c i (f x)) x * e i (g x) := fun x => by
    rw [hexp]
    exact Finset.sum_congr rfl fun i _ => by rw [tf.hilbert_clm (c i) (t1 i)]
  simp only [e1, e2]
  rw [integral_finsetSum _ fun i _ => integrable_tame (t1 i) (t2 i),
    integral_finsetSum _ fun i _ => (by
      simpa only [mul_comm] using integrable_tame (t2 i) (t1 i)), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => integral_skew_real (t1 i) (t2 i)

/-! ### Recovery of the norm -/

/-- Continuous functions are almost normed by smooth functions. -/
theorem exists_smooth_norming {u : ℝ → StrongDual ℝ E} (hu : Continuous u) {s : ℝ} (hs : 1 < s) {ε : ℝ}
    (hε : 0 < ε) : ∃ v : ℝ → E, ContDiff ℝ 1 v ∧ ∀ x, ‖v x‖ ≤ ‖u x‖ ^ (s - 1) ∧ ‖u x‖ ^ s - ε ≤ u x (v x) := by
  have cs : Continuous fun x => ‖u x‖ ^ s := hu.norm.rpow_const fun _ => Or.inr (by linarith)
  have cw : Continuous fun x => ‖u x‖ ^ (s - 1) := hu.norm.rpow_const fun _ => Or.inr (by linarith)
  set t : ℝ → Set E := fun x => {y | ‖y‖ ≤ ‖u x‖ ^ (s - 1) ∧ ‖u x‖ ^ s - ε ≤ u x y} with ht
  have hconv : ∀ x, Convex ℝ (t x) := fun x => by
    have h1 : Convex ℝ {y : E | ‖y‖ ≤ ‖u x‖ ^ (s - 1)} := by
      simpa [closedBall, dist_zero_right] using convex_closedBall (0 : E) (‖u x‖ ^ (s - 1))
    have h2 : Convex ℝ {y : E | ‖u x‖ ^ s - ε ≤ u x y} :=
      convex_halfSpace_ge (u x).toLinearMap.isLinear _
    exact h1.inter h2
  have hloc : ∀ x, ∃ c : E, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    intro x
    rcases eq_or_ne (u x) 0 with h0 | h0
    · refine ⟨0, ?_⟩
      have h1 : ∀ᶠ y in 𝓝 x, ‖u y‖ ^ s < ε := cs.tendsto x |>.eventually_lt_const (by
        rw [h0, norm_zero, Real.zero_rpow (by linarith)]; exact hε)
      filter_upwards [h1] with y hy
      refine ⟨by rw [norm_zero]; positivity, ?_⟩
      rw [map_zero]; linarith
    · have n0 : 0 < ‖u x‖ := norm_pos_iff.2 h0
      set w := ‖u x‖ ^ (s - 1) with hw
      have w0 : 0 < w := Real.rpow_pos_of_pos n0 _
      have ew : w * ‖u x‖ = ‖u x‖ ^ s := by
        have := Real.rpow_add n0 (s - 1) 1
        rw [sub_add_cancel, Real.rpow_one] at this
        exact this.symm
      obtain ⟨z, hz1, hz2⟩ := (u x).exists_lt_apply_of_lt_opNorm (r := ‖u x‖ - ε / w)
        (by linarith [div_pos hε w0])
      obtain ⟨z', hz1', hz2'⟩ : ∃ z' : E, ‖z'‖ < 1 ∧ ‖u x‖ - ε / w < u x z' := by
        rcases abs_cases (u x z) with ⟨h, -⟩ | ⟨h, -⟩
        · exact ⟨z, hz1, by rwa [Real.norm_eq_abs, h] at hz2⟩
        · exact ⟨-z, by rwa [norm_neg], by rwa [Real.norm_eq_abs, h, ← map_neg] at hz2⟩
      refine ⟨w • z', ?_⟩
      have h1 : ‖w • z'‖ < w := by
        rw [norm_smul, Real.norm_of_nonneg w0.le]; exact mul_lt_of_lt_one_right w0 hz1'
      have h2 : ‖u x‖ ^ s - ε < u x (w • z') := by
        rw [map_smul, smul_eq_mul, ← ew]
        have := mul_lt_mul_of_pos_left hz2' w0
        rwa [mul_sub, mul_div_cancel₀ _ w0.ne'] at this
      have c1 : Continuous fun y => u y (w • z') := hu.clm_apply continuous_const
      filter_upwards [(cw.tendsto x).eventually_const_lt h1,
        ((cs.sub continuous_const).tendsto x).eventually_lt (c1.tendsto x) h2] with y hy1 hy2
      exact ⟨hy1.le, hy2.le⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := 1) 𝓘(ℝ, ℝ) hconv hloc
  exact ⟨g, g.contMDiff.contDiff, hg⟩

/-- **Recovery of the norm in `L^s` from the pairing with smooth functions.** -/
theorem lintegral_rpow_le_of_pairing {r s : ℝ} (h : r.HolderConjugate s) {u : ℝ → StrongDual ℝ E}
    (hu : Continuous u) {M : ℝ} (hM : 0 ≤ M)
    (hp : ∀ f : ℝ → E, ContDiff ℝ 1 f → HasCompactSupport f →
      ENNReal.ofReal (∫ x, u x (f x)) ≤ ENNReal.ofReal M * (∫⁻ x, ‖f x‖ₑ ^ r) ^ (1 / r)) :
    ∫⁻ x, ‖u x‖ₑ ^ s ≤ ENNReal.ofReal (M ^ s) := by
  have hr := h.lt
  have hs := h.symm.lt
  have hr0 : 0 < r := h.pos
  have hs0 : 0 < s := h.symm.pos
  have cs : Continuous fun x => ‖u x‖ ^ s := hu.norm.rpow_const fun _ => Or.inr hs0.le
  have hloc : ∀ ρ : ℝ, 0 < ρ → ∫⁻ x in ball 0 ρ, ‖u x‖ₑ ^ s ≤ ENNReal.ofReal (M ^ s) := by
    intro ρ hρ
    set χ : ContDiffBump (0 : ℝ) := ⟨ρ, 2 * ρ, hρ, by linarith⟩ with hχ
    have hχc : ContDiff ℝ 1 fun y => χ y := χ.contDiff
    set I := ∫ x, χ x * ‖u x‖ ^ s with hI
    have i1 : Integrable fun x => χ x * ‖u x‖ ^ s :=
      (hχc.continuous.mul cs).integrable_of_hasCompactSupport (χ.hasCompactSupport.mul_right)
    have i2 : Integrable fun x => χ x := χ.integrable
    have I0 : 0 ≤ I := integral_nonneg fun x => mul_nonneg χ.nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    have key : ∀ ε : ℝ, 0 < ε → I - ε * ∫ x, χ x ≤ M * I ^ (1 / r) := by
      intro ε hε
      obtain ⟨v, hv, hv1⟩ := exists_smooth_norming hu hs hε
      have cf : ContDiff ℝ 1 fun x => χ x • v x := hχc.smul hv
      have sf : HasCompactSupport fun x => χ x • v x := χ.hasCompactSupport.smul_right
      have h1 := hp _ cf sf
      have h2 : ∫⁻ x, ‖χ x • v x‖ₑ ^ r ≤ ENNReal.ofReal I := by
        rw [hI, ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun x =>
          mul_nonneg χ.nonneg (Real.rpow_nonneg (norm_nonneg _) _))]
        refine lintegral_mono fun x => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_smul, Real.norm_of_nonneg χ.nonneg, Real.mul_rpow χ.nonneg (norm_nonneg _)]
        refine mul_le_mul ?_ ?_ (by positivity) χ.nonneg
        · calc (χ x) ^ r ≤ (χ x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' χ.nonneg χ.le_one (by simp) hr.le
            _ = χ x := Real.rpow_one _
        · calc ‖v x‖ ^ r ≤ (‖u x‖ ^ (s - 1)) ^ r := Real.rpow_le_rpow (norm_nonneg _) (hv1 x).1 hr0.le
            _ = ‖u x‖ ^ s := by
              rw [← Real.rpow_mul (norm_nonneg _)]
              congr 1
              have := h.symm.sub_one_mul_conj
              exact this
      have h3 : ENNReal.ofReal (∫ x, u x (χ x • v x)) ≤ ENNReal.ofReal (M * I ^ (1 / r)) := by
        rw [ENNReal.ofReal_mul hM, ← ENNReal.ofReal_rpow_of_nonneg I0 (by positivity)]
        exact h1.trans (by gcongr)
      have h4 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (Real.rpow_nonneg I0 _))).1 h3
      refine le_trans ?_ h4
      have i3 : Integrable fun x => u x (χ x • v x) :=
        (hu.clm_apply cf.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.intro sf.isCompact fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, map_zero])
      rw [hI, ← integral_const_mul, ← integral_sub i1 (i2.const_mul ε)]
      refine integral_mono (i1.sub (i2.const_mul ε)) i3 fun x => ?_
      have := mul_le_mul_of_nonneg_left (hv1 x).2 (χ.nonneg (x := x))
      simp only [map_smul, smul_eq_mul]
      linarith
    have key' : I ≤ M * I ^ (1 / r) := by
      have hlim : Tendsto (fun ε : ℝ => I - ε * ∫ x, χ x) (𝓝[>] 0) (𝓝 (I - 0 * ∫ x, χ x)) :=
        ((by fun_prop : Continuous fun ε : ℝ => I - ε * ∫ x, χ x).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul, sub_zero] at hlim
      exact le_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)
    have hIM : I ≤ M ^ s := by
      rcases eq_or_lt_of_le I0 with h0 | h0
      · rw [← h0]; positivity
      · have h1 : I ^ (1 / s) ≤ M := by
          have h2 : I ^ (1 / s) * I ^ (1 / r) = I := by
            rw [← Real.rpow_add h0]
            have := h.symm.inv_add_inv_eq_one
            rw [one_div, one_div, this, Real.rpow_one]
          have h3 : 0 < I ^ (1 / r) := Real.rpow_pos_of_pos h0 _
          exact le_of_mul_le_mul_right (by rw [h2]; exact key') h3
        calc I = (I ^ (1 / s)) ^ s := by rw [← Real.rpow_mul I0, one_div_mul_cancel hs0.ne', Real.rpow_one]
          _ ≤ M ^ s := Real.rpow_le_rpow (by positivity) h1 hs0.le
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hIM)
    rw [hI, ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun x =>
      mul_nonneg χ.nonneg (Real.rpow_nonneg (norm_nonneg _) _)), ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ ball (0 : ℝ) ρ
    · have : χ x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx)
      rw [indicator_of_mem hx, this, one_mul, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs0.le,
        ofReal_norm]
    · rw [indicator_of_notMem hx]; exact zero_le
  have hun : ⋃ n : ℕ, ball (0 : ℝ) ((n : ℝ) + 1) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, by rw [mem_ball, dist_zero_right]; linarith⟩
  have hmono : Monotone fun n : ℕ => ball (0 : ℝ) ((n : ℝ) + 1) := fun m n hmn => by
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact ball_subset_ball (by linarith)
  have h1 := setLIntegral_iUnion_of_directed (μ := volume) (fun x => ‖u x‖ₑ ^ s) hmono.directed_le
  rw [hun, setLIntegral_univ] at h1
  rw [h1]
  exact iSup_le fun n => hloc _ (by positivity)

/-! ### The estimate for the dual space -/

/-- **Duality.** -/
theorem _root_.HilbertUmdAllExponents.HilbertEstimate.dual {r s A : ℝ} (h : r.HolderConjugate s) (hA : 0 ≤ A)
    (hE : HilbertEstimate (ENNReal.ofReal r) E (ENNReal.ofReal A)) :
    HilbertEstimate (ENNReal.ofReal s) (StrongDual ℝ E) (ENNReal.ofReal A) := by
  intro g hg hgs
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hr0 : 0 < r := h.pos
  have hs0 : 0 < s := h.symm.pos
  obtain ⟨_, _, tg⟩ := exists_tame hg hgs
  have cu := continuous_hilbert tg
  set G : ℝ := ((∫⁻ x, ‖g x‖ₑ ^ s) ^ (1 / s)).toReal with hG
  have Gfin : (∫⁻ x, ‖g x‖ₑ ^ s) ^ (1 / s) ≠ ∞ := by
    have := eLpNorm_lt_top_of_compact hg hgs (ENNReal.ofReal s)
    rw [eLpNorm_ofReal hs0 hg.continuous.aestronglyMeasurable] at this
    exact this.ne
  have G0 : 0 ≤ G := ENNReal.toReal_nonneg
  have hGe : (∫⁻ x, ‖g x‖ₑ ^ s) ^ (1 / s) = ENNReal.ofReal G := (ENNReal.ofReal_toReal Gfin).symm
  have h1 := lintegral_rpow_le_of_pairing h cu (M := A * G) (by positivity) fun f hf hfs => by
    obtain ⟨_, _, tf⟩ := exists_tame hf hfs
    have cf := continuous_hilbert tf
    have h2 := hE f hf hfs
    rw [eLpNorm_ofReal hr0 cf.aestronglyMeasurable, eLpNorm_ofReal hr0 hf.continuous.aestronglyMeasurable] at h2
    rw [integral_skew hf hfs hg hgs]
    calc ENNReal.ofReal (-∫ x, g x (hilbertTransform f x))
        ≤ ENNReal.ofReal ‖∫ x, g x (hilbertTransform f x)‖ :=
          ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact neg_le_abs _)
      _ ≤ ∫⁻ x, ‖g x (hilbertTransform f x)‖ₑ := by
          rw [ofReal_norm]; exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x, ((fun x => ‖hilbertTransform f x‖ₑ) * fun x => ‖g x‖ₑ) x := by
          refine lintegral_mono fun x => ?_
          rw [Pi.mul_apply, mul_comm]
          exact (g x).le_opENorm _
      _ ≤ (∫⁻ x, ‖hilbertTransform f x‖ₑ ^ r) ^ (1 / r) * (∫⁻ x, ‖g x‖ₑ ^ s) ^ (1 / s) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume h cf.eNorm.aemeasurable hg.continuous.eNorm.aemeasurable
      _ ≤ ENNReal.ofReal A * (∫⁻ x, ‖f x‖ₑ ^ r) ^ (1 / r) * ENNReal.ofReal G := by
          rw [hGe]; gcongr
      _ = _ := by rw [ENNReal.ofReal_mul hA]; ring
  rw [eLpNorm_ofReal hs0 cu.aestronglyMeasurable, eLpNorm_ofReal hs0 hg.continuous.aestronglyMeasurable, hGe,
    ← ENNReal.ofReal_mul hA]
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hs0.ne', Real.rpow_one]

/-- **Extrapolation to all exponents.** -/
theorem exists_extrapolation {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (A : ℝ), 0 ≤ A → HilbertEstimate (ENNReal.ofReal p) E (ENNReal.ofReal A) →
        HilbertEstimate (ENNReal.ofReal q) E (ENNReal.ofReal (c * (A + 1))) := by
  have mono : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (t C C' : ℝ), C ≤ C' →
      HilbertEstimate (ENNReal.ofReal t) E (ENNReal.ofReal C) →
        HilbertEstimate (ENNReal.ofReal t) E (ENNReal.ofReal C') := fun E _ _ t C C' h H f hf hs =>
    (H f hf hs).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _)
  rcases lt_trichotomy p q with h | rfl | h
  · refine ⟨max 1 (aboveConst p q), le_max_left _ _, fun E _ _ _ A hA H => ?_⟩
    have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    exact mono E q _ _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) (H.above hp h hA)
  · exact ⟨1, le_rfl, fun E _ _ _ A hA H => mono E p _ _ (by linarith) H⟩
  · have cp := Real.HolderConjugate.conjExponent hp
    have cq := Real.HolderConjugate.conjExponent hq
    have hlt : Real.conjExponent p < Real.conjExponent q := by
      have h1 := cp.inv_add_inv_eq_one
      have h2 := cq.inv_add_inv_eq_one
      have h3 : p⁻¹ < q⁻¹ := inv_strictAnti₀ (by linarith) h
      exact (inv_lt_inv₀ cq.symm.pos cp.symm.pos).1 (by linarith)
    set c := aboveConst (Real.conjExponent p) (Real.conjExponent q) with hc
    refine ⟨max 1 c, le_max_left _ _, fun E _ _ _ A hA H => ?_⟩
    have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    have c0 : 0 < c := aboveConst_pos cp.symm.lt hlt
    have h1 := HilbertEstimate.dual cp hA H
    have h2 := HilbertEstimate.above cp.symm.lt hlt hA h1
    have h3 := HilbertEstimate.dual cq.symm (by positivity) h2
    have h4 := h3.of_embedding (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).toContinuousLinearMap
      (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).norm_map
    exact mono E q _ _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) h4

end HilbertUmdAllExponents.Extrapolation
