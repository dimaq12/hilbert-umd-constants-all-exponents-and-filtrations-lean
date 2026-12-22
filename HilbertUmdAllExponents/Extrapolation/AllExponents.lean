import HilbertUmdAllExponents.Comparison
import HilbertUmdAllExponents.Extrapolation.Duality

/-!
# All exponents

The eight inequalities for every exponent `1 < p < ∞`, with constants which depend on `p` only.
-/

open MeasureTheory HilbertUMD
open HilbertUmdAllExponents.Dyadic
open scoped ENNReal NNReal

universe u uΩ

namespace HilbertUmdAllExponents

/-! ### The unconditionality constant of `X_n` -/

theorem avg_rpow_ge {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {f : Cube n → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    avg f ^ p ≤ avg fun ω => f ω ^ p := by
  have h := (convexOn_rpow hp).map_sum_le (t := Finset.univ) (w := fun _ : Cube n => ((2 : ℝ) ^ n)⁻¹) (p := f)
    (fun _ _ => by positivity)
    (by simp [Finset.sum_const, Finset.card_univ]) fun ω _ => hf ω
  simpa only [avg, smul_eq_mul, Finset.mul_sum] using h

theorem rowValue_abs_ge (n : ℕ) (hn : 25 ≤ n) :
    Real.sqrt n / 1944 ≤ avg fun ω : Cube n => |rowValue ω| := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set w := Real.sqrt n with hw
  have w0 : 0 < w := Real.sqrt_pos.2 h0
  have w2 : w ^ 2 = n := Real.sq_sqrt h0.le
  have h : ∀ ω : Cube n, rowValue ω ^ 2 ≤ 27 * w * |rowValue ω| + (729 * n : ℝ)⁻¹ * rowValue ω ^ 4 := fun ω => by
    set t := |rowValue ω| with ht
    have t0 : 0 ≤ t := abs_nonneg _
    have e2 : rowValue ω ^ 2 = t ^ 2 := (sq_abs _).symm
    have e4 : rowValue ω ^ 4 = t ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, e2]
    have eN : (729 * n : ℝ) = (27 * w) ^ 2 := by rw [mul_pow, w2]; norm_num
    rw [e2, e4, eN]
    set l := 27 * w with hl
    have l0 : 0 < l := by positivity
    rcases le_total t l with h1 | h1
    · have : 0 ≤ (l ^ 2)⁻¹ * t ^ 4 := by positivity
      nlinarith
    · have h2 : t ^ 2 ≤ (l ^ 2)⁻¹ * t ^ 4 := by
        rw [le_inv_mul_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ l0.le h1 2) (sq_nonneg t)
        nlinarith
      have : 0 ≤ l * t := by positivity
      linarith
  have h1 := avg_mono h
  rw [avg_add, avg_const_mul, avg_const_mul] at h1
  have h2 := rowValue_sq_ge n hn
  have h3 : (729 * n : ℝ)⁻¹ * avg (fun ω : Cube n => rowValue ω ^ 4) ≤ n / 72 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    have := rowValue_four_le n hn
    nlinarith
  have h4 : (n : ℝ) / 72 ≤ 27 * w * avg fun ω : Cube n => |rowValue ω| := by linarith
  rw [← w2] at h4
  have h5 : w * (w / 1944) ≤ w * avg fun ω : Cube n => |rowValue ω| := by nlinarith
  exact le_of_mul_le_mul_left h5 w0

/-- The lower estimate for `X_n`, with a constant which does not depend on the exponent. -/
theorem lower_X {n : ℕ} {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C) (h : DyadicBound p ℝ (XSpace ℝ n) C) :
    Real.sqrt n / 1944 ≤ C := by
  have hp0 : 0 < p := by linarith
  by_cases hn : n < 25
  · have h1 := h.one_le hp0 hC
    have h2 : Real.sqrt n ≤ 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by
      have : (n : ℝ) ≤ 25 := by exact_mod_cast hn.le
      linarith⟩
    linarith
  · have h1 := moment_le hp0 hC h
    have h2 := rowValue_abs_ge n (not_lt.1 hn)
    have a0 : 0 ≤ avg fun ω : Cube n => |rowValue ω| := avg_nonneg fun _ => abs_nonneg _
    exact h2.trans ((Real.rpow_le_rpow_iff a0 hC hp0).1 ((avg_rpow_ge hp fun _ => abs_nonneg _).trans h1))

/-! ### The Hilbert transform constant -/

/-- The Hilbert transform constant of a nontrivial space is bounded from below. -/
theorem exists_hilbert_lower {p : ℝ} (hp : 0 < p) : ∃ a : ℝ, 0 < a ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] (A : ℝ),
      HilbertEstimate (ENNReal.ofReal p) E (ENNReal.ofReal A) → a ≤ A := by
  set χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩ with hχ
  set f : ℝ → ℝ := fun x => χ x with hf
  have cf : ContDiff ℝ 1 f := χ.contDiff
  have sf : HasCompactSupport f := χ.hasCompactSupport
  have hpe : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have f0 : f ≠ 0 := fun h => by
    have : f 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    rw [h] at this; simp at this
  obtain ⟨_, _, t⟩ := Line.exists_tame cf sf
  have ch := Extrapolation.continuous_hilbert t
  have D0 : eLpNorm f (ENNReal.ofReal p) volume ≠ 0 := fun h => f0 (by
    have := (eLpNorm_eq_zero_iff hpe).1 h
    exact (cf.continuous.ae_eq_iff_eq volume continuous_zero).1 this)
  have Dt := (eLpNorm_lt_top_of_compact cf sf (ENNReal.ofReal p)).ne
  have N0 : eLpNorm (Line.hilbertTransform f) (ENNReal.ofReal p) volume ≠ 0 := fun h => by
    have h1 := (eLpNorm_eq_zero_iff hpe).1 h
    have h2 : Line.hilbertL2 (t.memLp_self.toLp f) = 0 := by
      refine Lp.ext ?_
      filter_upwards [t.hilbertL2_eq, h1, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x a b c
      rw [a, b, c]
    have h3 : t.memLp_self.toLp f = 0 := by
      rw [← norm_eq_zero, ← Line.hilbertL2.norm_map, h2, norm_zero]
    have h4 : f =ᵐ[volume] (0 : ℝ → ℝ) := by
      filter_upwards [t.memLp_self.coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x a b
      rw [← a, h3, b]
    exact f0 ((cf.continuous.ae_eq_iff_eq volume continuous_zero).1 h4)
  set D := eLpNorm f (ENNReal.ofReal p) volume with hD
  set N := eLpNorm (Line.hilbertTransform f) (ENNReal.ofReal p) volume with hN
  have b0 : min N 1 / D ≠ 0 := (ENNReal.div_pos (by simp [N0]) Dt).ne'
  have bt : min N 1 / D ≠ ∞ := ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)) D0
  refine ⟨(min N 1 / D).toReal, ENNReal.toReal_pos b0 bt, fun E _ _ _ _ A h => ?_⟩
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have h1 := h.of_embedding (E := ℝ) ((ContinuousLinearMap.id ℝ ℝ).smulRight v) fun x => by
    simp [norm_smul, hv]
  have h2 : min N 1 / D ≤ ENNReal.ofReal A := by
    rw [ENNReal.div_le_iff D0 Dt]; exact (min_le_left _ _).trans (h1 f cf sf)
  have h3 : 0 < A := by
    by_contra hA
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 hA)] at h2
    exact b0 (nonpos_iff_eq_zero.1 h2)
  exact ENNReal.toReal_le_of_le_ofReal h3.le h2

/-- Transfer of the size of the Hilbert transform constant from the exponent two. -/
theorem exists_transfer_two {p : ℝ} (hp : 1 < p) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E],
      (∀ B : ℝ, 0 ≤ B → HilbertEstimate 2 E (ENNReal.ofReal B) →
        HilbertEstimate (ENNReal.ofReal p) E (ENNReal.ofReal (C * (B + 1)))) ∧
      ∀ b : ℝ, (∀ B : ℝ, 0 ≤ B → HilbertEstimate 2 E (ENNReal.ofReal B) → b ≤ B) →
        ∀ A : ℝ, 0 ≤ A → HilbertEstimate (ENNReal.ofReal p) E (ENNReal.ofReal A) → c * b ≤ A := by
  obtain ⟨C, hC, h1⟩ := Extrapolation.exists_extrapolation.{u} one_lt_two hp
  obtain ⟨K, hK, h2⟩ := Extrapolation.exists_extrapolation.{u} hp one_lt_two
  obtain ⟨a, ha, h3⟩ := exists_hilbert_lower.{u} (p := p) (by linarith)
  rw [ofReal_two] at h1 h2
  have hK0 : 0 < K := by linarith
  have hk : 0 < K * (1 + 1 / a) := by positivity
  refine ⟨(K * (1 + 1 / a))⁻¹, C, inv_pos.2 hk, by linarith, fun E _ _ _ _ => ⟨h1 E, fun b hb A hA h => ?_⟩⟩
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h4 := hb _ (by positivity) (h2 E A hA h)
  have h5 := h3 E A h
  rw [inv_mul_le_iff₀ hk]
  refine h4.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK0.le
  have : 1 ≤ 1 / a * A := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ ha, one_mul]; exact h5
  linarith

/-! ### The corollary -/

/-- The eight inequalities at the exponent `p`. -/
structure ExponentBounds (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) (n : ℕ)
    [NormedSpace ℝ (XSpace 𝕜 n)] [NormedSpace ℝ (YSpace 𝕜 n)] (c C : ℝ) : Prop where
  x_hilbert_lower : ENNReal.ofReal (c * n) ≤ Paper.hbar 𝕜 p (XSpace 𝕜 n)
  x_hilbert_upper : Paper.hbar 𝕜 p (XSpace 𝕜 n) ≤ ENNReal.ofReal (C * n)
  x_umd_lower : ENNReal.ofReal (c * Real.sqrt n) ≤ Paper.beta.{uΩ} 𝕜 p (XSpace 𝕜 n)
  x_umd_upper : Paper.beta.{uΩ} 𝕜 p (XSpace 𝕜 n) ≤ ENNReal.ofReal (C * Real.sqrt n)
  y_umd_lower : ENNReal.ofReal (c * n) ≤ Paper.beta.{uΩ} 𝕜 p (YSpace 𝕜 n)
  y_umd_upper : Paper.beta.{uΩ} 𝕜 p (YSpace 𝕜 n) ≤ ENNReal.ofReal (C * n)
  y_hilbert_lower : ENNReal.ofReal (c * Real.sqrt n) ≤ Paper.hbar 𝕜 p (YSpace 𝕜 n)
  y_hilbert_upper : Paper.hbar 𝕜 p (YSpace 𝕜 n) ≤ ENNReal.ofReal (C * Real.sqrt n)

/-- A graph space is finite dimensional for each real structure. -/
theorem finiteDimensional_real {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n)
    [NormedSpace ℝ (GraphSpace T)] : FiniteDimensional ℝ (GraphSpace T) := by
  have : ProperSpace (GraphSpace T) := FiniteDimensional.proper 𝕜 (GraphSpace T)
  exact FiniteDimensional.of_locallyCompactSpace ℝ

/-- The four inequalities for the Hilbert transform constants. -/
theorem exists_hbar_bounds {p : ℝ} (hp : 1 < p) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) [NormedSpace ℝ (XSpace 𝕜 n)] [NormedSpace ℝ (YSpace 𝕜 n)], 1 ≤ n →
      (ENNReal.ofReal (c * n) ≤ Paper.hbar 𝕜 (ENNReal.ofReal p) (XSpace 𝕜 n) ∧
        Paper.hbar 𝕜 (ENNReal.ofReal p) (XSpace 𝕜 n) ≤ ENNReal.ofReal (C * n)) ∧
      (ENNReal.ofReal (c * Real.sqrt n) ≤ Paper.hbar 𝕜 (ENNReal.ofReal p) (YSpace 𝕜 n) ∧
        Paper.hbar 𝕜 (ENNReal.ofReal p) (YSpace 𝕜 n) ≤ ENNReal.ofReal (C * Real.sqrt n)) := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_transfer_two.{0} hp
  refine ⟨c / 7, 9 * C, by positivity, by positivity, fun 𝕜 _ n _ _ hn => ?_⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 h1
  have hs := sqrt_succ_le hn
  have fX := finiteDimensional_real (summationLinear (𝕜 := 𝕜) n)
  have fY := finiteDimensional_real (signedDyadicLinear (𝕜 := 𝕜) n)
  obtain ⟨uX, lX⟩ := H (XSpace 𝕜 n)
  obtain ⟨uY, lY⟩ := H (YSpace 𝕜 n)
  have X2 : HilbertEstimate 2 (XSpace 𝕜 n) (ENNReal.ofReal (n + 1)) := (hilbertEstimate_iff (summation_finVec n)).2
    (estimate_of_lineConstant_le two_ne_zero (Line.hilbertConstant_spaceX_le 𝕜 n))
  have Y2 : HilbertEstimate 2 (YSpace 𝕜 n) (ENNReal.ofReal (5 * Real.sqrt (n + 1))) := (hilbertEstimate_iff (signedDyadic_finVec n)).2
    (estimate_of_lineConstant_le two_ne_zero (Line.hilbertConstant_spaceY_le 𝕜 n))
  refine ⟨⟨le_hbar fun D hD => ?_, (hbar_le (uX _ (by positivity) X2)).trans (ENNReal.ofReal_le_ofReal ?_)⟩,
    le_hbar fun D hD => ?_, (hbar_le (uY _ (by positivity) Y2)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [← ENNReal.ofReal_coe_nnreal] at hD ⊢
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by ring)) (lX (n / 7) (fun B hB h => ?_) D D.coe_nonneg hD))
    exact (ENNReal.ofReal_le_ofReal_iff hB).1 ((Line.le_hilbertConstant_spaceX 𝕜 n).trans
      (lineConstant_le ((hilbertEstimate_iff (summation_finVec n)).1 h)))
  · nlinarith
  · rw [← ENNReal.ofReal_coe_nnreal] at hD ⊢
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (lY (Real.sqrt n / 6) (fun B hB h => ?_) D D.coe_nonneg hD))
    · have : 0 ≤ c * Real.sqrt n := by positivity
      linarith
    · exact (ENNReal.ofReal_le_ofReal_iff hB).1 ((Line.le_hilbertConstant_spaceY 𝕜 n).trans
        (lineConstant_le ((hilbertEstimate_iff (signedDyadic_finVec n)).1 h)))
  · nlinarith

end HilbertUmdAllExponents

open HilbertUmdAllExponents in
/-- **All exponents.**  For every `p` with `1 < p < ∞` there are positive constants `c` and `C`, which
depend on `p` only, such that the eight inequalities hold in `L^p` for all `n ≥ 1`, over the real and
over the complex numbers. -/
theorem HilbertUMD.Comparison.corollary_1_3 {p : ℝ} (hp : 1 < p) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ExponentBounds.{uΩ} ℝ (ENNReal.ofReal p) n c C ∧
      ExponentBounds.{uΩ} ℂ (ENNReal.ofReal p) n c C := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_hbar_bounds hp
  have hp0 : 0 < p := by linarith
  have hK := cExt_nonneg hp
  set K := cExt p with hKdef
  have hcm1 : min c (1 / 1944) ≤ c := min_le_left _ _
  have hcm2 : min c (1 / 1944) ≤ 1 / 1944 := min_le_right _ _
  have hCm1 : C ≤ C + 56 * K := by linarith
  refine ⟨min c (1 / 1944), C + 56 * K, by positivity, by positivity, fun n hn => ?_⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := sqrt_succ_le hn
  have hs0 := Real.sqrt_nonneg (n : ℝ)
  have h39 : K * (39 * Real.sqrt ((n : ℝ) + 1)) ≤ (C + 56 * K) * Real.sqrt n := by
    have a1 := mul_le_mul_of_nonneg_left hs hK
    have a2 : 0 ≤ K * Real.sqrt n := by positivity
    have a3 : 0 ≤ C * Real.sqrt n := by positivity
    nlinarith
  have h2 : K * ((n : ℝ) + 1) ≤ (C + 56 * K) * n := by
    have a1 : K * 1 ≤ K * n := mul_le_mul_of_nonneg_left h1 hK
    have a3 : 0 ≤ C * (n : ℝ) := by positivity
    nlinarith
  have l1 : min c (1 / 1944) * Real.sqrt n ≤ Real.sqrt n / 1944 := by nlinarith
  have l2 : min c (1 / 1944) * (n : ℝ) ≤ 2 * n / 3 := by nlinarith
  have lo : ∀ {a b : ℝ} {x : ℝ≥0∞}, ENNReal.ofReal a ≤ x → b ≤ a → ENNReal.ofReal b ≤ x :=
    fun h hc => (ENNReal.ofReal_le_ofReal hc).trans h
  have up : ∀ {a b : ℝ} {x : ℝ≥0∞}, x ≤ ENNReal.ofReal a → a ≤ b → x ≤ ENNReal.ofReal b :=
    fun h hc => h.trans (ENNReal.ofReal_le_ofReal hc)
  have n0 : (0 : ℝ) ≤ n := by linarith
  obtain ⟨d1, d2, d3, d4⟩ := dyadic_estimates n hp
  constructor
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := H ℝ n hn
    exact
      { x_hilbert_lower := lo a1 (mul_le_mul_of_nonneg_right hcm1 n0)
        x_hilbert_upper := up a2 (mul_le_mul_of_nonneg_right hCm1 n0)
        x_umd_lower := lo (le_beta hp0 fun D hD h => lower_X hp.le hD h) l1
        x_umd_upper := up (beta_le hp.le (by positivity) d2) h39
        y_umd_lower := lo (le_beta hp0 fun D hD h => lower_Y hp0 hD h) l2
        y_umd_upper := up (beta_le hp.le (by positivity) d4) h2
        y_hilbert_lower := lo a3 (mul_le_mul_of_nonneg_right hcm1 hs0)
        y_hilbert_upper := up a4 (mul_le_mul_of_nonneg_right hCm1 hs0) }
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := H ℂ n hn
    exact
      { x_hilbert_lower := lo a1 (mul_le_mul_of_nonneg_right hcm1 n0)
        x_hilbert_upper := up a2 (mul_le_mul_of_nonneg_right hCm1 n0)
        x_umd_lower := lo (le_beta hp0 fun D hD h =>
          lower_X hp.le hD (h.real_of_complex (summation_complexVec n))) l1
        x_umd_upper := up (beta_le hp.le (by positivity) d1) h39
        y_umd_lower := lo (le_beta hp0 fun D hD h =>
          lower_Y hp0 hD (h.real_of_complex (signedDyadic_complexVec n))) l2
        y_umd_upper := up (beta_le hp.le (by positivity) d3) h2
        y_hilbert_lower := lo a3 (mul_le_mul_of_nonneg_right hcm1 hs0)
        y_hilbert_upper := up a4 (mul_le_mul_of_nonneg_right hCm1 hs0) }
