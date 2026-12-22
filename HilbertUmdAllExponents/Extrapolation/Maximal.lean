import Mathlib

/-!
# The maximal function on the line

The uncentred maximal function is of weak type `(1, 1)` with the constant two and bounded on `L^r` for
`r > 1`.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace HilbertUmdAllExponents.Extrapolation

/-- An elementary integral. -/
theorem lintegral_rpow_neg_le {r : ℝ} (hr : 1 < r) (H : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), (if ENNReal.ofReal t ^ (1 / r) < H then ENNReal.ofReal t ^ (-(1 / r)) else 0)
      ≤ ENNReal.ofReal (r / (r - 1)) * H ^ (r - 1) := by
  have hr0 : 0 < r := by linarith
  have hc : 0 < r / (r - 1) := div_pos hr0 (by linarith)
  rcases eq_or_ne H ∞ with rfl | hH
  · rw [ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top (by simpa using hc)]
    exact le_top
  lift H to ℝ≥0 using hH
  set T : ℝ := (H : ℝ) ^ r with hT
  have hT0 : 0 ≤ T := by positivity
  have e1 : -(1 / r) + 1 = (r - 1) / r := by field_simp; ring
  have hexp : -1 < -(1 / r) := by
    have : 0 < (r - 1) / r := div_pos (by linarith) hr0
    linarith
  calc _ ≤ ∫⁻ t in Ioi (0 : ℝ), (Ioc 0 T).indicator (fun t => ENNReal.ofReal (t ^ (-(1 / r)))) t := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht0 : (0 : ℝ) < t := ht
        split_ifs with h
        · have h2 : t ≤ T := by
            rw [ENNReal.ofReal_rpow_of_pos ht0, ← ENNReal.ofReal_coe_nnreal] at h
            have h3 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 h
            have h4 := Real.rpow_le_rpow (by positivity) h3.le hr0.le
            rwa [← Real.rpow_mul ht0.le, one_div_mul_cancel hr0.ne', Real.rpow_one] at h4
          rw [indicator_of_mem (show t ∈ Ioc 0 T from ⟨ht0, h2⟩), ENNReal.ofReal_rpow_of_pos ht0]
        · exact zero_le
    _ ≤ ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (-(1 / r))) := by
        rw [← lintegral_indicator measurableSet_Ioc]
        exact lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (∫ t in Ioc 0 T, t ^ (-(1 / r))) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · exact (intervalIntegral.intervalIntegrable_rpow' hexp).1
        · exact (ae_restrict_iff' measurableSet_Ioc).2
            (ae_of_all _ fun t ht => Real.rpow_nonneg ht.1.le _)
    _ = ENNReal.ofReal (r / (r - 1)) * (H : ℝ≥0∞) ^ (r - 1) := by
        rw [← intervalIntegral.integral_of_le hT0, integral_rpow (Or.inl hexp), e1,
          Real.zero_rpow (div_pos (by linarith) hr0).ne', sub_zero, hT, ← Real.rpow_mul H.coe_nonneg,
          mul_div_cancel₀ _ hr0.ne', ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg H.coe_nonneg (by linarith), ← ENNReal.ofReal_mul hc.le]
        congr 1
        have : r - 1 ≠ 0 := by linarith
        field_simp

/-- A finite family of open intervals has a subfamily with the same union and with overlap at most two. -/
theorem exists_sparse_subcover {κ : Type*} (a b : κ → ℝ) (S : Finset κ) :
    ∃ S' ⊆ S, (⋃ i ∈ S, Ioo (a i) (b i)) ⊆ (⋃ i ∈ S', Ioo (a i) (b i)) ∧
      ∀ x, (S'.filter fun i => x ∈ Ioo (a i) (b i)).card ≤ 2 := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases h : ∀ x, (S.filter fun i => x ∈ Ioo (a i) (b i)).card ≤ 2
    · exact ⟨S, Finset.Subset.refl _, Subset.rfl, h⟩
    push Not at h
    obtain ⟨x, hx⟩ := h
    set T := S.filter fun i => x ∈ Ioo (a i) (b i) with hT
    have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i, hi, hia⟩ := T.exists_min_image a hTne
    obtain ⟨j, hj, hjb⟩ := T.exists_max_image b hTne
    obtain ⟨k, hk, hkij⟩ : ∃ k ∈ T, k ∉ ({i, j} : Finset κ) := by
      by_contra hcon
      push Not at hcon
      have h1 := Finset.card_le_card (show T ⊆ {i, j} from hcon)
      have h2 := Finset.card_le_two (a := i) (b := j)
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hkij
    have hiS := (Finset.mem_filter.1 hi)
    have hjS := (Finset.mem_filter.1 hj)
    have hkS := (Finset.mem_filter.1 hk)
    obtain ⟨S', h1, h2, h3⟩ := ih (S.erase k) (Finset.erase_ssubset hkS.1)
    refine ⟨S', h1.trans (Finset.erase_subset _ _), Subset.trans ?_ h2, h3⟩
    refine iUnion₂_subset fun l hl y hy => ?_
    by_cases hlk : l = k
    · subst hlk
      rcases lt_or_ge y x with hyx | hyx
      · exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨Ne.symm hkij.1, hiS.1⟩))
          ⟨(hia l hk).trans_lt hy.1, hyx.trans hiS.2.2⟩
      · exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨Ne.symm hkij.2, hjS.1⟩))
          ⟨hjS.2.1.trans_le hyx, hy.2.trans_le (hjb l hk)⟩
    · exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hlk, hl⟩)) hy

/-- The uncentred maximal function of a measure on the line. -/
noncomputable def uncMax (μ : Measure ℝ) (g : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : x ∈ Ioo a b), (μ (Ioo a b))⁻¹ * ∫⁻ y in Ioo a b, g y ∂μ

theorem le_uncMax (μ : Measure ℝ) (g : ℝ → ℝ≥0∞) {a b x : ℝ} (hx : x ∈ Ioo a b) :
    (μ (Ioo a b))⁻¹ * ∫⁻ y in Ioo a b, g y ∂μ ≤ uncMax μ g x :=
  le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hx le_rfl))

theorem measurable_uncMax (μ : Measure ℝ) (g : ℝ → ℝ≥0∞) : Measurable (uncMax μ g) := by
  refine measurable_of_Ioi fun t => IsOpen.measurableSet ?_
  have h : uncMax μ g ⁻¹' Ioi t = ⋃ (a : ℝ) (b : ℝ)
      (_ : t < (μ (Ioo a b))⁻¹ * ∫⁻ y in Ioo a b, g y ∂μ), Ioo a b := by
    ext x
    simp only [mem_preimage, mem_Ioi, uncMax, lt_iSup_iff, mem_iUnion, exists_prop]
    exact ⟨fun ⟨a, b, h1, h2⟩ => ⟨a, b, h2, h1⟩, fun ⟨a, b, h1, h2⟩ => ⟨a, b, h2, h1⟩⟩
  rw [h]
  exact isOpen_iUnion fun a => isOpen_iUnion fun b => isOpen_iUnion fun _ => isOpen_Ioo

/-- **The weak type estimate with constant two**, for every measure on the line. -/
theorem uncMax_weak (μ : Measure ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (t : ℝ≥0∞) :
    t * μ {x | t < uncMax μ g x} ≤ 2 * ∫⁻ y, g y ∂μ := by
  classical
  set U : Set (ℝ × ℝ) := {I | t < (μ (Ioo I.1 I.2))⁻¹ * ∫⁻ y in Ioo I.1 I.2, g y ∂μ} with hU
  obtain ⟨T, hTU, hTc, hTeq⟩ := TopologicalSpace.isOpen_biUnion_countable U
    (fun I : ℝ × ℝ => Ioo I.1 I.2) fun _ _ => isOpen_Ioo
  have hcov : {x | t < uncMax μ g x} ⊆ ⋃ I : T, Ioo I.1.1 I.1.2 := by
    intro x hx
    simp only [mem_setOf_eq, uncMax, lt_iSup_iff] at hx
    obtain ⟨a, b, h1, h2⟩ := hx
    have h3 : x ∈ ⋃ I ∈ U, Ioo I.1 I.2 := mem_biUnion (show (a, b) ∈ U from h2) h1
    rw [← hTeq, biUnion_eq_iUnion] at h3
    exact h3
  have hI : ∀ I ∈ U, t * μ (Ioo I.1 I.2) ≤ ∫⁻ y in Ioo I.1 I.2, g y ∂μ := by
    intro I hI
    have h1 : t < (μ (Ioo I.1 I.2))⁻¹ * ∫⁻ y in Ioo I.1 I.2, g y ∂μ := hI
    calc _ ≤ (μ (Ioo I.1 I.2))⁻¹ * (∫⁻ y in Ioo I.1 I.2, g y ∂μ) * μ (Ioo I.1 I.2) := by gcongr
      _ = (μ (Ioo I.1 I.2))⁻¹ * μ (Ioo I.1 I.2) * ∫⁻ y in Ioo I.1 I.2, g y ∂μ := by ring
      _ ≤ 1 * ∫⁻ y in Ioo I.1 I.2, g y ∂μ := by gcongr; exact ENNReal.inv_mul_le_one _
      _ = _ := one_mul _
  have hfin : ∀ S : Finset T, t * μ (⋃ I ∈ S, Ioo I.1.1 I.1.2) ≤ 2 * ∫⁻ y, g y ∂μ := by
    intro S
    obtain ⟨S', -, h1, h2⟩ := exists_sparse_subcover (fun I : T => I.1.1) (fun I : T => I.1.2) S
    calc _ ≤ t * ∑ I ∈ S', μ (Ioo I.1.1 I.1.2) := by
          gcongr
          exact (measure_mono h1).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ I ∈ S', ∫⁻ y in Ioo I.1.1 I.1.2, g y ∂μ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun I _ => hI I.1 (hTU I.2)
      _ = ∫⁻ y, ∑ I ∈ S', (Ioo I.1.1 I.1.2).indicator g y ∂μ := by
          rw [lintegral_finsetSum _ fun I _ => hg.indicator measurableSet_Ioo]
          exact Finset.sum_congr rfl fun I _ => (lintegral_indicator measurableSet_Ioo _).symm
      _ ≤ ∫⁻ y, 2 * g y ∂μ := by
          refine lintegral_mono fun y => ?_
          simp_rw [indicator_apply]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast h2 y
      _ = _ := lintegral_const_mul _ hg
  have := hTc.to_subtype
  calc _ ≤ t * μ (⋃ I : T, Ioo I.1.1 I.1.2) := by gcongr
    _ = t * ⨆ S : Finset T, μ (⋃ I ∈ S, Ioo I.1.1 I.1.2) := by
        rw [iUnion_eq_iUnion_finset, Directed.measure_iUnion]
        exact Monotone.directed_le fun S S' h => biUnion_subset_biUnion_left h
    _ ≤ _ := by
        rw [ENNReal.mul_iSup]
        exact iSup_le hfin

/-- The constant in the strong type estimate. -/
noncomputable def strongConst (r : ℝ) : ℝ := 2 * 3 ^ r * (r / (r - 1))

theorem strongConst_pos {r : ℝ} (hr : 1 < r) : 0 < strongConst r := by
  have : 0 < r / (r - 1) := div_pos (by linarith) (by linarith)
  unfold strongConst; positivity

/-- The strong type estimate, for every `s`-finite measure on the line. -/
theorem uncMax_strong (μ : Measure ℝ) [SFinite μ] {r : ℝ} (hr : 1 < r) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, uncMax μ h z ^ r ∂μ ≤ ENNReal.ofReal (strongConst r) * ∫⁻ y, h y ^ r ∂μ := by
  have hr0 : 0 < r := by linarith
  -- the level sets
  have level : ∀ t ∈ Ioi (0 : ℝ), μ {z | ENNReal.ofReal t ≤ uncMax μ h z ^ r} ≤
      2 * (3 * ∫⁻ y, h y *
        (if ENNReal.ofReal t ^ (1 / r) < 3 * h y then ENNReal.ofReal t ^ (-(1 / r)) else 0) ∂μ) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    set τ : ℝ≥0∞ := ENNReal.ofReal t ^ (1 / r)
    have hτ0 : τ ≠ 0 := by
      simp only [τ, ne_eq, ENNReal.rpow_eq_zero_iff, not_or, not_and]
      exact ⟨fun h => absurd h (by simpa using ht0), fun h => absurd h (by simp)⟩
    have hτt : τ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)
    have hτ3 : τ / 3 ≠ 0 := (ENNReal.div_pos hτ0 (by simp)).ne'
    have hτ3' : τ / 3 ≠ ∞ := ENNReal.div_ne_top hτt (by simp)
    set h' : ℝ → ℝ≥0∞ := fun y => if τ < 3 * h y then h y else 0
    have hh'm : Measurable h' := Measurable.ite (measurableSet_lt measurable_const (hh.const_mul 3)) hh
      measurable_const
    have hh' : ∀ y, h y ≤ h' y + τ / 3 := by
      intro y
      by_cases hy : τ < 3 * h y
      · simp only [h', ite_eq_left hy]; exact le_self_add
      · simp only [h', ite_eq_right hy, zero_add]
        rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
        exact not_lt.1 hy
    have hmax : ∀ z, uncMax μ h z ≤ uncMax μ h' z + τ / 3 := by
      intro z
      refine iSup_le fun a => iSup_le fun b => iSup_le fun hz => ?_
      calc _ ≤ (μ (Ioo a b))⁻¹ * ∫⁻ y in Ioo a b, (h' y + τ / 3) ∂μ := by gcongr with y; exact hh' y
        _ = (μ (Ioo a b))⁻¹ * (∫⁻ y in Ioo a b, h' y ∂μ) + (μ (Ioo a b))⁻¹ * μ (Ioo a b) * (τ / 3) := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]
            ring
        _ ≤ uncMax μ h' z + 1 * (τ / 3) := by
            gcongr
            · exact le_uncMax μ h' hz
            · exact ENNReal.inv_mul_le_one _
        _ = _ := by rw [one_mul]
    have hsub : {z | ENNReal.ofReal t ≤ uncMax μ h z ^ r} ⊆ {z | τ / 3 < uncMax μ h' z} := by
      intro z hz
      have hz1 : τ ≤ uncMax μ h z := by
        have := ENNReal.rpow_le_rpow (show ENNReal.ofReal t ≤ uncMax μ h z ^ r from hz)
          (show 0 ≤ 1 / r by positivity)
        rwa [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one] at this
      by_contra hcon
      have hcon' : uncMax μ h' z ≤ τ / 3 := not_lt.1 hcon
      have h5 : τ ≤ τ / 3 + τ / 3 := hz1.trans ((hmax z).trans (by gcongr))
      have h6 : τ / 3 + τ / 3 + τ / 3 = τ := ENNReal.add_thirds τ
      have h7 : τ / 3 + τ / 3 < τ / 3 + τ / 3 + τ / 3 :=
        ENNReal.lt_add_right (ENNReal.add_ne_top.2 ⟨hτ3', hτ3'⟩) hτ3
      rw [h6] at h7
      exact absurd h5 (not_le.2 h7)
    have hweak : μ {z | τ / 3 < uncMax μ h' z} ≤ 2 * ((τ / 3)⁻¹ * ∫⁻ y, h' y ∂μ) := by
      have h1 := uncMax_weak μ hh'm (τ / 3)
      calc _ = (τ / 3)⁻¹ * (τ / 3 * μ {z | τ / 3 < uncMax μ h' z}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hτ3 hτ3', one_mul]
        _ ≤ (τ / 3)⁻¹ * (2 * ∫⁻ y, h' y ∂μ) := by gcongr
        _ = _ := by ring
    refine (measure_mono hsub).trans (hweak.trans ?_)
    gcongr 2 * ?_
    have h8 : (τ / 3)⁻¹ = 3 * τ⁻¹ := by
      rw [ENNReal.inv_div (by simp) (by simp), div_eq_mul_inv]
    rw [h8, mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hτ0)]
    refine mul_le_mul' le_rfl (lintegral_mono fun y => ?_)
    simp only [h']
    split_ifs with hy
    · rw [mul_comm, ENNReal.rpow_neg]
    · simp
  have hmeas : Measurable fun p : ℝ × ℝ => h p.2 *
      (if ENNReal.ofReal p.1 ^ (1 / r) < 3 * h p.2 then ENNReal.ofReal p.1 ^ (-(1 / r)) else 0) := by
    refine (hh.comp measurable_snd).mul (Measurable.ite ?_ (by fun_prop) measurable_const)
    exact measurableSet_lt (by fun_prop) ((hh.comp measurable_snd).const_mul 3)
  calc ∫⁻ z, uncMax μ h z ^ r ∂μ
      = ∫⁻ t in Ioi 0, μ {z | ENNReal.ofReal t ≤ uncMax μ h z ^ r} :=
        lintegral_eq_lintegral_measure_ofReal_le μ ((measurable_uncMax μ h).pow_const r).aemeasurable
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), 2 * (3 * ∫⁻ y, h y *
        (if ENNReal.ofReal t ^ (1 / r) < 3 * h y then ENNReal.ofReal t ^ (-(1 / r)) else 0) ∂μ) :=
        setLIntegral_mono' measurableSet_Ioi level
    _ = 2 * (3 * ∫⁻ y, h y * (∫⁻ t in Ioi (0 : ℝ),
        (if ENNReal.ofReal t ^ (1 / r) < 3 * h y then ENNReal.ofReal t ^ (-(1 / r)) else 0)) ∂μ) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp),
          lintegral_lintegral_swap hmeas.aemeasurable]
        congr 2
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul]
        refine Measurable.ite ?_ (by fun_prop) measurable_const
        exact measurableSet_lt (by fun_prop) measurable_const
    _ ≤ 2 * (3 * ∫⁻ y, h y * (ENNReal.ofReal (r / (r - 1)) * (3 * h y) ^ (r - 1)) ∂μ) := by
        gcongr with y
        exact lintegral_rpow_neg_le hr _
    _ = _ := by
        have e : ∀ y, h y * (ENNReal.ofReal (r / (r - 1)) * (3 * h y) ^ (r - 1)) =
            ENNReal.ofReal (r / (r - 1)) * 3 ^ (r - 1) * h y ^ r := by
          intro y
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ r - 1)]
          have : h y ^ r = h y * h y ^ (r - 1) := by
            conv_lhs => rw [show r = 1 + (r - 1) by ring]
            rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith), ENNReal.rpow_one]
          rw [this]
          ring
        simp_rw [e]
        have hne : ENNReal.ofReal (r / (r - 1)) * 3 ^ (r - 1) ≠ ∞ :=
          ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
        rw [lintegral_const_mul' _ _ hne, ← mul_assoc, ← mul_assoc]
        congr 1
        have h9 : (3 : ℝ≥0∞) * 3 ^ (r - 1) = ENNReal.ofReal (3 ^ r) := by
          rw [← ENNReal.ofReal_rpow_of_pos (by norm_num)]
          conv_rhs => rw [show r = 1 + (r - 1) by ring]
          rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith), ENNReal.rpow_one]
          simp
        rw [strongConst, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ← h9]
        simp only [ENNReal.ofReal_ofNat]
        ring

end HilbertUmdAllExponents.Extrapolation
