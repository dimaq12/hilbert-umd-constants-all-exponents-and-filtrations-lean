import HilbertUmdAllExponents.Line.Transfer

/-!
# A lower bound for the Hilbert transform constants of `X_n`

An estimate for `C¹` functions with compact support extends to `L²`.  It is tested on the step
function with the value `e_j` on the `j`-th of the `2^n` equal subintervals of `[0, 1)`.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace HilbertUmdAllExponents.Line

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

section Extension

variable {T : (Fin (2 ^ n) → 𝕜) →ₗ[𝕜] (Fin (2 ^ n) → 𝕜)}

lemma eLpNorm_le_of_integral {f g : ℝ → GraphSpace T} {A : ℝ} (hA : 0 ≤ A) (hf : MemLp f 2)
    (hg : MemLp g 2) (h : ∫ x, ‖g x‖ ^ 2 ≤ A ^ 2 * ∫ x, ‖f x‖ ^ 2) :
    eLpNorm g 2 volume ≤ ENNReal.ofReal A * eLpNorm f 2 volume := by
  rw [eLpNorm_two_eq hf, eLpNorm_two_eq hg, ← ENNReal.ofReal_mul hA]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt h).trans (le_of_eq ?_))
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA]

/-- The defining inequality of the Hilbert transform constant extends to `L²`. -/
theorem extend_L2 (hT : BoundedOnH T) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbd : ∀ f : ℝ → GraphSpace T, ContDiff ℝ 1 f → HasCompactSupport f →
      eLpNorm (hilbertTransform f) 2 volume ≤ C * eLpNorm f 2 volume)
    {f g : ℝ → GraphSpace T} (hf : MemLp f 2) (hg : MemLp g 2)
    (h : IsTransformV (fun x => coords (f x)) (fun x => coords (g x))) :
    eLpNorm g 2 volume ≤ C * eLpNorm f 2 volume := by
  set C' : ℝ≥0∞ := ENNReal.ofReal (n + 1) with hC'
  have key : ∀ ε : ℝ, 0 < ε → eLpNorm g 2 volume ≤
      C * (eLpNorm f 2 volume + ENNReal.ofReal ε) + C' * ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨s, hsc, hsd, hs⟩ := hf.exist_eLpNorm_sub_le (by simp) (by norm_num) hε
    have hsd1 : ContDiff ℝ 1 s := hsd.of_le (by exact_mod_cast le_top)
    obtain ⟨L, R, ht⟩ := exists_tame hsd1 hsc
    have hsm := ht.memLp_self
    have hGm := ht.hilbert_memLp
    have hst := Tame.isTransformV hT hsd1 hsc
    have h1 := hbd s hsd1 hsc
    have h2 : eLpNorm (g - hilbertTransform s) 2 volume ≤ C' * eLpNorm (f - s) 2 volume :=
      eLpNorm_le_of_integral (by positivity) (hf.sub hsm) (hg.sub hGm)
        (transform_trivial hT (hf.sub hsm) (hg.sub hGm) (h.sub hst))
    have h3 : eLpNorm s 2 volume ≤ eLpNorm f 2 volume + ENNReal.ofReal ε := by
      have : s = f - (f - s) := by abel
      calc eLpNorm s 2 volume = eLpNorm (f - (f - s)) 2 volume := by rw [← this]
        _ ≤ _ := (eLpNorm_sub_le (by norm_num)).trans (by gcongr)
    have h4 : g = hilbertTransform s + (g - hilbertTransform s) := by abel
    calc eLpNorm g 2 volume = eLpNorm (hilbertTransform s + (g - hilbertTransform s)) 2 volume := by
          rw [← h4]
      _ ≤ eLpNorm (hilbertTransform s) 2 volume + eLpNorm (g - hilbertTransform s) 2 volume :=
          eLpNorm_add_le (by norm_num)
      _ ≤ _ := add_le_add (h1.trans (by gcongr)) (h2.trans (by gcongr))
  have hlim : Tendsto (fun ε : ℝ => C * (eLpNorm f 2 volume + ENNReal.ofReal ε) +
      C' * ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 (C * eLpNorm f 2 volume)) := by
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have h2 := (ENNReal.Tendsto.const_mul (a := C) ((tendsto_const_nhds
      (x := eLpNorm f 2 volume)).add h1) (Or.inr hC)).add
      (ENNReal.Tendsto.const_mul (a := C') h1 (Or.inr ENNReal.ofReal_ne_top))
    simpa using h2
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε

end Extension

/-- Boundary value pairs are related by the operator on `L²`. -/
lemma IsConjugate.isTransform {u v : ℝ → ℝ} (h : IsConjugate u v) :
    IsTransform (fun x => (u x : 𝕜)) (fun x => (v x : 𝕜)) := by
  have hu := h.memLp.1
  have hv := h.memLp.2.2.1
  have hu' : MemLp (fun x => (u x : 𝕜)) 2 := hu.ofReal
  refine ⟨hu', hv.ofReal, ?_, ?_⟩
  · have e : hilbertL2 (hu.toLp u) = hv.toLp v := transform_unique (hilbertL2_mem _)
      (conjugatePairs.le_topologicalClosure ⟨u, v, h, hu.coeFn_toLp, hv.coeFn_toLp⟩)
    have e1 : hu'.re.toLp _ = hu.toLp u := MemLp.toLp_congr _ _ (ae_of_all _ fun x => by simp)
    rw [e1, e]
    filter_upwards [MemLp.coeFn_toLp hv] with x hx
    rw [hx]; simp
  · have e1 : hu'.im.toLp _ = (0 : L2) := by
      rw [← MemLp.toLp_zero (MemLp.zero' (p := 2) (μ := (volume : Measure ℝ)))]
      exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by simp)
    rw [e1, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
    rw [hx]; simp

/-! ### The test function -/

/-- The function with the value `e_j` on `[j/2^n, (j+1)/2^n)`. -/
noncomputable def testFun (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (x : ℝ) : Fin (2 ^ n) → 𝕜 := fun j =>
  (((Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)).indicator (fun _ => (1 : ℝ)) x : ℝ) : 𝕜)

/-- Its Hilbert transform. -/
noncomputable def testH (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (x : ℝ) : Fin (2 ^ n) → 𝕜 := fun j =>
  ((intervalH ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n) x : ℝ) : 𝕜)

lemma test_isTransform (n : ℕ) : IsTransformV (testFun 𝕜 n) (testH 𝕜 n) := fun j =>
  (isConjugate_interval (by gcongr; simp)).isTransform

lemma l1Norm_testFun_le (x : ℝ) : l1Norm (testFun 𝕜 n x) ≤ (Ico (0 : ℝ) 1).indicator (fun _ => 1) x := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hm : ∀ j : Fin (2 ^ n), x ∈ Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n) ↔
      ⌊x * 2 ^ n⌋ = ((j : ℕ) : ℤ) := fun j => by
    rw [Int.floor_eq_iff, mem_Ico, div_le_iff₀ h2, lt_div_iff₀ h2]; simp
  have hn : ∀ j : Fin (2 ^ n), ‖testFun 𝕜 n x j‖ = if ⌊x * 2 ^ n⌋ = ((j : ℕ) : ℤ) then 1 else 0 := by
    intro j
    simp only [testFun, indicator_apply, hm]
    split_ifs <;> simp
  simp only [l1Norm, hn]
  by_cases h : ∃ j : Fin (2 ^ n), ⌊x * 2 ^ n⌋ = ((j : ℕ) : ℤ)
  · obtain ⟨j, hj⟩ := h
    have hx : x ∈ Ico (0 : ℝ) 1 := by
      have h1 := (hm j).2 hj
      have h3 : ((j : ℕ) : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast j.2
      constructor
      · exact le_trans (by positivity) h1.1
      · exact lt_of_lt_of_le h1.2 (by rw [div_le_one h2]; exact h3)
    rw [indicator_of_mem hx, Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hk
      rw [ite_eq_right]
      rw [hj]; intro h; exact hk (Fin.ext (by exact_mod_cast h.symm))
    · simp
  · push Not at h
    rw [Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (h j)]]
    exact indicator_nonneg (fun _ _ => zero_le_one) x

lemma norm_summation_le (x : Fin (2 ^ n) → 𝕜) : ‖summation 𝕜 n x‖ ≤ l1Norm x := by
  refine (pi_norm_le_iff_of_nonneg (l1Norm_nonneg x)).2 fun i => ?_
  change ‖∑ j : Fin (2 ^ n), (if j ≤ i then x j else 0)‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  split_ifs <;> simp

lemma summation_testH (x : ℝ) (i : Fin (2 ^ n)) :
    summation 𝕜 n (testH 𝕜 n x) i = ((intervalH 0 (((i : ℝ) + 1) / 2 ^ n) x : ℝ) : 𝕜) := by
  have h : ∀ m : ℕ, m ≤ 2 ^ n → ∑ j : Fin (2 ^ n), (if (j : ℕ) < m then
      intervalH ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n) x else 0) = intervalH 0 ((m : ℝ) / 2 ^ n) x := by
    intro m hm
    rw [← Finset.sum_range (fun j : ℕ => if j < m then
      intervalH ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n) x else 0), ← Finset.sum_filter]
    have : (Finset.range (2 ^ n)).filter (fun j => j < m) = Finset.range m := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this]
    have h2 : ∀ j : ℕ, intervalH ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n) x =
        (fun k : ℕ => -(Real.log (x - (k : ℝ) / 2 ^ n) / Real.pi)) (j + 1) -
        (fun k : ℕ => -(Real.log (x - (k : ℝ) / 2 ^ n) / Real.pi)) j := fun j => by
      simp only [intervalH]; push_cast; ring
    rw [Finset.sum_congr rfl fun j _ => h2 j,
      Finset.sum_range_sub (fun k : ℕ => -(Real.log (x - (k : ℝ) / 2 ^ n) / Real.pi)) m]
    simp only [intervalH, Nat.cast_zero, zero_div]; ring
  have h1 := h (i + 1) i.2
  push_cast at h1
  rw [← h1]
  simp only [summation, LinearMap.coe_mk, AddHom.coe_mk, testH]
  rw [RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ≤ i
  · have hj' : (j : ℕ) < i + 1 := Nat.lt_succ_of_le hj
    rw [ite_eq_left hj, ite_eq_left hj']
  · have hj' : ¬ (j : ℕ) < i + 1 := fun h => hj (Nat.le_of_lt_succ h)
    rw [ite_eq_right hj, ite_eq_right hj', RCLike.ofReal_zero]

/-- The logarithmic lower bound on `[1/4, 1)`. -/
lemma norm_testH_ge (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Ico (1 / 4 : ℝ) 1)
    (hne : ∀ m : ℕ, x ≠ (m : ℝ) / 2 ^ n) :
    ((n : ℝ) - 2) * Real.log 2 / Real.pi ≤ ‖summation 𝕜 n (testH 𝕜 n x)‖ := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h4 : (4 : ℝ) ≤ 2 ^ n := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hx0 : 0 < x := by linarith [hx.1]
  set m := ⌊x * 2 ^ n⌋₊ with hm
  have hm1 : (m : ℝ) ≤ x * 2 ^ n := Nat.floor_le (by positivity)
  have hm2 : x * 2 ^ n < m + 1 := Nat.lt_floor_add_one _
  have hm3 : 1 ≤ m := by
    rw [hm, Nat.one_le_floor_iff]
    nlinarith [hx.1]
  have hm4 : m < 2 ^ n := by
    have : (m : ℝ) < 2 ^ n := by nlinarith [hx.2]
    exact_mod_cast this
  set i : Fin (2 ^ n) := ⟨m - 1, by omega⟩ with hi
  have hi1 : ((i : ℕ) : ℝ) + 1 = m := by
    have : (m - 1 : ℕ) + 1 = m := by omega
    have : (((m - 1 : ℕ) + 1 : ℕ) : ℝ) = m := by rw [this]
    simpa [hi] using this
  refine le_trans ?_ (norm_le_pi_norm (summation 𝕜 n (testH 𝕜 n x)) i)
  rw [summation_testH, hi1, RCLike.norm_ofReal, intervalH, sub_zero]
  refine le_trans ?_ (le_abs_self _)
  have hd0 : 0 < x - m / 2 ^ n := by
    have : (m : ℝ) / 2 ^ n ≤ x := by rw [div_le_iff₀ h2]; exact hm1
    exact sub_pos.2 (lt_of_le_of_ne this (hne m).symm)
  have hd1 : x - m / 2 ^ n ≤ (2 ^ n)⁻¹ := by
    have : x < (m + 1) / 2 ^ n := by rw [lt_div_iff₀ h2]; exact hm2
    rw [add_div, one_div] at this; linarith
  have l1 := Real.log_le_log hd0 hd1
  have l2 := Real.log_le_log (by norm_num) hx.1
  rw [Real.log_inv, Real.log_pow] at l1
  have l3 : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [l3] at l2
  gcongr
  linarith

/-- The Hilbert transform constant of a nonzero space with a graph norm is at least one. -/
theorem one_le_of_bound {T : (Fin (2 ^ n) → 𝕜) →ₗ[𝕜] (Fin (2 ^ n) → 𝕜)} (hT : BoundedOnH T)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hbd : ∀ f : ℝ → GraphSpace T, ContDiff ℝ 1 f → HasCompactSupport f →
      eLpNorm (hilbertTransform f) 2 volume ≤ C * eLpNorm f 2 volume) : 1 ≤ C := by
  classical
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have hc := isConjugate_interval h01
  set u : ℝ → ℝ := (Ico (0 : ℝ) 1).indicator fun _ => 1 with hu
  set v : ℝ → ℝ := intervalH 0 1 with hv
  set e : GraphSpace T := (Pi.single ⟨0, Nat.two_pow_pos n⟩ 1 : Fin (2 ^ n) → 𝕜) with he
  have he0 : e ≠ 0 := fun h => by
    have := congrFun h ⟨0, Nat.two_pow_pos n⟩
    simp only [he, Pi.single_eq_same] at this
    exact one_ne_zero this
  set f : ℝ → GraphSpace T := fun x => (u x : 𝕜) • e with hf
  set g : ℝ → GraphSpace T := fun x => (v x : 𝕜) • e with hg
  have ht : IsTransformV (fun x => coords (f x)) (fun x => coords (g x)) := fun i => by
    have h1 := hc.isTransform (𝕜 := 𝕜)
    have e1 : ∀ w : ℝ → ℝ, (fun x => coords ((w x : 𝕜) • e) i) =
        fun x => if i = ⟨0, Nat.two_pow_pos n⟩ then (w x : 𝕜) else 0 := fun w => by
      ext x
      change (w x : 𝕜) * (Pi.single ⟨0, Nat.two_pow_pos n⟩ 1 : Fin (2 ^ n) → 𝕜) i = _
      rw [Pi.single_apply]; split_ifs <;> simp
    simp only [hf, hg]
    rw [e1, e1]
    split_ifs
    · exact h1
    · exact IsTransform.zero
  have hfm : MemLp f 2 := memLp_of_coord fun i => (ht i).left
  have hgm : MemLp g 2 := memLp_of_coord fun i => (ht i).right
  have h := extend_L2 hT hC hbd hfm hgm ht
  have hn : ∀ w : ℝ → ℝ, ∫ x, ‖(w x : 𝕜) • e‖ ^ 2 = (∫ x, w x * w x) * ‖e‖ ^ 2 := fun w => by
    rw [← integral_mul_const]
    congr 1; ext x
    rw [norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs, sq (w x)]
  have h2 : ∫ x, ‖g x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    rw [hn v, hn u, (hc.integral_two hc).1]
  have h3 : 0 < ∫ x, ‖f x‖ ^ 2 := by
    rw [hn u]
    have : ∫ x, u x * u x = 1 := by
      have e1 : (fun x => u x * u x) = u := by
        ext x; simp only [hu, indicator_apply]; split_ifs <;> simp
      rw [e1, hu, integral_indicator measurableSet_Ico]; simp
    rw [this, one_mul]
    exact pow_pos (norm_pos_iff.2 he0) 2
  rw [eLpNorm_two_eq hfm, eLpNorm_two_eq hgm, h2] at h
  have h4 : ENNReal.ofReal √(∫ x, ‖f x‖ ^ 2) ≠ 0 := by simpa using h3
  by_contra hlt
  push Not at hlt
  have := ENNReal.mul_lt_mul_left h4 ENNReal.ofReal_ne_top hlt
  rw [one_mul] at this
  exact absurd h (not_le.2 this)

/-- The Hilbert transform constant of `X_n` in `L²` is at least `n/7`. -/
theorem le_hilbertConstant_spaceX (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ENNReal.ofReal (n / 7) ≤ hilbertConstant 2 (SpaceX 𝕜 n) := by
  refine le_sInf fun C hbd => ?_
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  have hT := summation_bounded (𝕜 := 𝕜) n
  by_cases hn : n < 8
  · refine le_trans ?_ (one_le_of_bound hT hC hbd)
    rw [ENNReal.ofReal_le_one, div_le_one (by norm_num)]
    have : n ≤ 7 := by omega
    exact_mod_cast this
  push Not at hn
  set f : ℝ → SpaceX 𝕜 n := testFun 𝕜 n with hf
  set g : ℝ → SpaceX 𝕜 n := testH 𝕜 n with hg
  have ht : IsTransformV (fun x => coords (f x)) (fun x => coords (g x)) := test_isTransform n
  have hfm : MemLp f 2 := memLp_of_coord fun i => (ht i).left
  have hgm : MemLp g 2 := memLp_of_coord fun i => (ht i).right
  have h := extend_L2 hT hC hbd hfm hgm ht
  have h1 : ∫ x, ‖f x‖ ^ 2 ≤ 1 := by
    have hi : Integrable ((Ico (0 : ℝ) 1).indicator fun _ => (1 : ℝ)) :=
      (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
    have e : ∫ x, (Ico (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x = 1 := by
      rw [integral_indicator measurableSet_Ico]; simp
    rw [← e]
    refine integral_mono hfm.norm.integrable_sq hi fun x => ?_
    have h2 : ‖f x‖ ≤ (Ico (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x :=
      (max_le (norm_summation_le _) (eNorm_le_l1Norm _)).trans (l1Norm_testFun_le (𝕜 := 𝕜) x)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (le_of_eq ?_)
    simp only [indicator_apply]; split_ifs <;> simp
  set a : ℝ := ((n : ℝ) - 2) * Real.log 2 / Real.pi with ha
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have ha0 : 0 ≤ a := div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by norm_num)))
    Real.pi_pos.le
  have h2 : 3 / 4 * a ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 := by
    have hi : Integrable ((Ico (1 / 4 : ℝ) 1).indicator fun _ => a ^ 2) :=
      (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
    have e : ∫ x, (Ico (1 / 4 : ℝ) 1).indicator (fun _ => a ^ 2) x = 3 / 4 * a ^ 2 := by
      rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, measureReal_def,
        Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    rw [← e]
    refine integral_mono_ae hi hgm.norm.integrable_sq ?_
    filter_upwards [ae_all_iff.2 fun m : ℕ => Measure.ae_ne volume ((m : ℝ) / 2 ^ n)] with x hx
    by_cases hx1 : x ∈ Ico (1 / 4 : ℝ) 1
    · rw [indicator_of_mem hx1]
      refine pow_le_pow_left₀ ha0 ?_ 2
      exact (norm_testH_ge (𝕜 := 𝕜) (by omega) hx1 hx).trans (le_max_left _ _)
    · rw [indicator_of_notMem hx1]; exact sq_nonneg _
  have h3 : (n : ℝ) / 7 ≤ √(∫ x, ‖g x‖ ^ 2) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ h2)
    have hl := Real.log_two_gt_d9
    have hp := Real.pi_lt_d4
    have hb : 0.2206 * ((n : ℝ) - 2) ≤ a := by
      rw [ha, le_div_iff₀ Real.pi_pos]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ n - 2 by linarith) (sub_nonneg.2 hp.le)]
    have hb2 := pow_le_pow_left₀ (by nlinarith) hb 2
    nlinarith
  rw [eLpNorm_two_eq hfm, eLpNorm_two_eq hgm] at h
  calc ENNReal.ofReal (n / 7) ≤ _ := ENNReal.ofReal_le_ofReal h3
    _ ≤ _ := h
    _ ≤ C * 1 := by
        gcongr
        rw [ENNReal.ofReal_le_one]; exact Real.sqrt_le_iff.2 ⟨zero_le_one, by simpa using h1⟩
    _ = C := mul_one C

end HilbertUmdAllExponents.Line
