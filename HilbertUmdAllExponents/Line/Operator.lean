import HilbertUmdAllExponents.Line.PrincipalValue

/-!
# The Hilbert transform on `L²` and the matrix estimate

The Hilbert transform of step functions extends to a linear isometry of `L²(ℝ)`, which agrees almost
everywhere with the principal value on `C¹` functions with compact support.  The estimate for the
matrices `D_n - I` passes from step functions to `L²`.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace HilbertUmdAllExponents.Line

/-- The real space `L²(ℝ)`. -/
noncomputable abbrev L2 := Lp ℝ 2 (volume : Measure ℝ)

lemma inner_eq_integral {F G : L2} {f g : ℝ → ℝ} (hf : F =ᵐ[volume] f) (hg : G =ᵐ[volume] g) :
    ⟪F, G⟫_ℝ = ∫ x, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x h1 h2
  rw [h1, h2]; simp [mul_comm]

lemma IsConjugate.add {f g f' g' : ℝ → ℝ} (h : IsConjugate f g) (h' : IsConjugate f' g') :
    IsConjugate (f + f') (g + g') := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨F', hF'⟩ := h'
  refine ⟨F + F', (congrArg (IsBoundaryValue _) ?_).mp (hF.add hF')⟩
  ext x; simp; ring

lemma IsConjugate.smul {f g : ℝ → ℝ} (r : ℝ) (h : IsConjugate f g) :
    IsConjugate (r • f) (r • g) := by
  obtain ⟨F, hF⟩ := h
  refine ⟨r • F, (congrArg (IsBoundaryValue _) ?_).mp (hF.smul r)⟩
  ext x; simp; ring

lemma IsConjugate.zero : IsConjugate 0 0 :=
  ⟨0, (congrArg (IsBoundaryValue _) (by ext x; simp)).mp IsBoundaryValue.zero⟩

/-- The pairs `(f, Hf)` obtained from boundary values. -/
noncomputable def conjugatePairs : Submodule ℝ (L2 × L2) where
  carrier := {p | ∃ f g, IsConjugate f g ∧ p.1 =ᵐ[volume] f ∧ p.2 =ᵐ[volume] g}
  add_mem' := by
    rintro p q ⟨f, g, h, h1, h2⟩ ⟨f', g', h', h1', h2'⟩
    exact ⟨f + f', g + g', h.add h', (Lp.coeFn_add _ _).trans (h1.add h1'),
      (Lp.coeFn_add _ _).trans (h2.add h2')⟩
  zero_mem' := ⟨0, 0, IsConjugate.zero, Lp.coeFn_zero _ _ _, Lp.coeFn_zero _ _ _⟩
  smul_mem' := by
    rintro r p ⟨f, g, h, h1, h2⟩
    exact ⟨r • f, r • g, h.smul r, (Lp.coeFn_smul _ _).trans (h1.const_smul r),
      (Lp.coeFn_smul _ _).trans (h2.const_smul r)⟩

lemma closure_isometry {p : L2 × L2} (hp : p ∈ conjugatePairs.topologicalClosure) :
    ‖p.2‖ = ‖p.1‖ := by
  have hc : IsClosed {p : L2 × L2 | ‖p.2‖ = ‖p.1‖} := isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hc hp
  rintro p ⟨f, g, h, h1, h2⟩
  have e1 := inner_eq_integral h1 h1
  have e2 := inner_eq_integral h2 h2
  rw [real_inner_self_eq_norm_sq] at e1 e2
  have := (h.integral_two h).1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [e1, e2, this])

lemma closure_skew {p q : L2 × L2} (hp : p ∈ conjugatePairs)
    (hq : q ∈ conjugatePairs.topologicalClosure) : ⟪p.1, q.2⟫_ℝ = -⟪p.2, q.1⟫_ℝ := by
  have hc : IsClosed {q : L2 × L2 | ⟪p.1, q.2⟫_ℝ = -⟪p.2, q.1⟫_ℝ} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hc hq
  rintro q ⟨f', g', h', h1', h2'⟩
  obtain ⟨f, g, h, h1, h2⟩ := hp
  simp only [mem_ofPred_eq]
  rw [inner_eq_integral h1 h2', inner_eq_integral h2 h1', (h.integral_two h').2]
  congr 1; congr 1; ext x; ring

/-! ### Step functions on dyadic grids -/

/-- The indices of the cells of the grid of mesh `2 ^ (-N)` on `[-N, N)`. -/
abbrev Grid (N : ℕ) := ↥(Finset.Ico (-(N * 2 ^ N : ℤ)) (N * 2 ^ N))

/-- Left endpoints. -/
noncomputable def gridL (N : ℕ) (m : Grid N) : ℝ := ((m : ℤ) : ℝ) / 2 ^ N

/-- Right endpoints. -/
noncomputable def gridR (N : ℕ) (m : Grid N) : ℝ := (((m : ℤ) : ℝ) + 1) / 2 ^ N

lemma grid_lt (N : ℕ) (m : Grid N) : gridL N m < gridR N m := by
  unfold gridL gridR; gcongr; linarith

lemma mem_grid {N : ℕ} {m : Grid N} {x : ℝ} :
    x ∈ Ico (gridL N m) (gridR N m) ↔ ⌊x * 2 ^ N⌋ = (m : ℤ) := by
  rw [Int.floor_eq_iff, mem_Ico, gridL, gridR, div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity)]

lemma grid_disjoint (N : ℕ) : Pairwise fun k l : Grid N =>
    Disjoint (Ico (gridL N k) (gridR N k)) (Ico (gridL N l) (gridR N l)) := by
  intro k l hkl
  refine disjoint_left.2 fun x hk hl => hkl (Subtype.ext ?_)
  rw [← mem_grid.1 hk, ← mem_grid.1 hl]

/-- A step function on a dyadic grid, as an element of `L²`. -/
noncomputable def stepLp (N : ℕ) (c : Grid N → ℝ) : L2 :=
  (isConjugate_step (grid_lt N) c).memLp.1.toLp (stepFun (gridL N) (gridR N) c)

/-- Its Hilbert transform. -/
noncomputable def stepHLp (N : ℕ) (c : Grid N → ℝ) : L2 :=
  (isConjugate_step (grid_lt N) c).memLp.2.2.1.toLp (stepH (gridL N) (gridR N) c)

lemma stepLp_ae (N : ℕ) (c : Grid N → ℝ) : stepLp N c =ᵐ[volume] stepFun (gridL N) (gridR N) c :=
  (isConjugate_step (grid_lt N) c).memLp.1.coeFn_toLp

lemma stepHLp_ae (N : ℕ) (c : Grid N → ℝ) : stepHLp N c =ᵐ[volume] stepH (gridL N) (gridR N) c :=
  (isConjugate_step (grid_lt N) c).memLp.2.2.1.coeFn_toLp

lemma step_mem (N : ℕ) (c : Grid N → ℝ) : (stepLp N c, stepHLp N c) ∈ conjugatePairs :=
  ⟨_, _, isConjugate_step (grid_lt N) c, stepLp_ae N c, stepHLp_ae N c⟩

/-- Approximation of continuous functions with compact support. -/
lemma step_approx {u : ℝ → ℝ} (hu : Continuous u) (hs : HasCompactSupport u) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∀ᶠ N : ℕ in atTop, ∃ c : Grid N → ℝ,
      eLpNorm (u - stepFun (gridL N) (gridR N) c) 2 volume ≤ ε := by
  obtain ⟨R₀, hR₀⟩ := hs.isCompact.isBounded.subset_ball 0
  set R : ℝ := max R₀ 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  have hsupp : ∀ x, R ≤ |x| → u x = 0 := fun x hx => by
    by_contra h
    have := hR₀ (subset_tsupport u h)
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at this
    exact absurd ((le_max_left _ _).trans hx) (not_le.2 this)
  set s : Set ℝ := Ioo (-(R + 1)) (R + 1) with hsdef
  set V : ℝ≥0∞ := volume s ^ (1 / (2 : ℝ≥0∞).toReal) with hV
  have hVtop : V ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp [hsdef])
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η * V ≤ ε := by
    have ht : Tendsto (fun η : ℝ => ENNReal.ofReal η * V) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
        have := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hVtop)
    obtain ⟨η, h1, h2⟩ := ((ht.eventually_lt_const (pos_iff_ne_zero.2 hε)).and
      self_mem_nhdsWithin).exists
    exact ⟨η, h2, h1.le⟩
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuous_iff.1 (hs.uniformContinuous_of_continuous hu) η hη0
  have hpow : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [hpow.eventually_lt_const hδ, eventually_ge_atTop (⌈R⌉₊ + 1)] with N hN1 hN2
  have hNR : R + 1 ≤ N := by
    have h1 := Nat.le_ceil R
    have : ((⌈R⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN2
    push_cast at this; linarith
  refine ⟨fun m => u (gridL N m), le_trans ?_ hη⟩
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hpt : ∀ x, ‖(u - stepFun (gridL N) (gridR N) fun m => u (gridL N m)) x‖ ≤
      ‖s.indicator (fun _ => η) x‖ := by
    intro x
    rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg (indicator_nonneg (fun _ _ => hη0.le) x)]
    by_cases hx : x ∈ Ico (-(N : ℝ)) N
    · have hm : ⌊x * 2 ^ N⌋ ∈ Finset.Ico (-(N * 2 ^ N : ℤ)) (N * 2 ^ N) := by
        rw [Finset.mem_Ico, Int.le_floor, Int.floor_lt]
        push_cast
        constructor
        · nlinarith [hx.1]
        · nlinarith [hx.2]
      set m : Grid N := ⟨_, hm⟩ with hmdef
      have hxm : x ∈ Ico (gridL N m) (gridR N m) := mem_grid.2 rfl
      have hval : stepFun (gridL N) (gridR N) (fun m => u (gridL N m)) x = u (gridL N m) := by
        rw [stepFun, Finset.sum_eq_single m, indicator_of_mem hxm, mul_one]
        · intro l _ hl
          rw [indicator_of_notMem (fun h => disjoint_left.1 (grid_disjoint N hl) h hxm), mul_zero]
        · simp
      have hdist : |x - gridL N m| < (1 / 2 : ℝ) ^ N := by
        have h1 := hxm.1
        have h2 := hxm.2
        rw [abs_of_nonneg (by linarith)]
        have : gridR N m = gridL N m + (1 / 2 : ℝ) ^ N := by
          rw [gridR, gridL, one_div, inv_pow]; field_simp
        linarith
      rw [hval]
      by_cases hxs : x ∈ s
      · rw [indicator_of_mem hxs]
        have := hδu (show dist x (gridL N m) < δ by rw [Real.dist_eq]; exact hdist.trans hN1)
        rw [Real.dist_eq] at this
        exact this.le
      · rw [indicator_of_notMem hxs]
        have hx1 : R + 1 ≤ |x| := by
          by_contra h; push Not at h; exact hxs (abs_lt.1 h)
        have hle : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hx2 : R ≤ |gridL N m| := by
          have := abs_sub_abs_le_abs_sub x (gridL N m); linarith
        rw [hsupp x (by linarith), hsupp _ hx2, sub_zero, abs_zero]
    · have hx1 : (N : ℝ) ≤ |x| := by
        by_contra h; push Not at h
        exact hx ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2⟩
      have hval : stepFun (gridL N) (gridR N) (fun m => u (gridL N m)) x = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [indicator_of_notMem, mul_zero]
        intro h
        refine hx ?_
        have h3 := Finset.mem_Ico.1 m.2
        have h4 : (-(N * 2 ^ N : ℤ) : ℝ) ≤ ((m : ℤ) : ℝ) := by exact_mod_cast h3.1
        have h5 : ((m : ℤ) : ℝ) + 1 ≤ N * 2 ^ N := by exact_mod_cast h3.2
        constructor
        · refine le_trans ?_ h.1
          rw [gridL, le_div_iff₀ h2N]; push_cast at h4; linarith
        · refine lt_of_lt_of_le h.2 ?_
          rw [gridR, div_le_iff₀ h2N]; exact h5
      rw [hval, hsupp x (by linarith), sub_zero, abs_zero]
      exact indicator_nonneg (fun _ _ => hη0.le) x
  refine (eLpNorm_mono (hu.aestronglyMeasurable.sub
    (integrable_stepFun _).aestronglyMeasurable) hpt).trans (le_of_eq ?_)
  rw [eLpNorm_indicator_const measurableSet_Ioo.nullMeasurableSet (by simp) (by simp), Real.eNorm_of_nonneg hη0.le]

/-- Finite families in `L²` are approximated by step functions on a common grid. -/
lemma step_dense {ι : Type*} [Finite ι] (U : ι → L2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ c : ι → Grid N → ℝ, ∀ i, ‖U i - stepLp N (c i)‖ < ε := by
  have key : ∀ i, ∀ᶠ N : ℕ in atTop, ∃ c : Grid N → ℝ, ‖U i - stepLp N c‖ < ε := by
    intro i
    have h4 : ENNReal.ofReal (ε / 4) ≠ 0 := by simpa using hε
    obtain ⟨g, hgs, hg, hgc, hgm⟩ :=
      (Lp.memLp (U i)).exists_hasCompactSupport_eLpNorm_sub_le (by simp) h4
    filter_upwards [step_approx hgc hgs h4] with N ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hsm := (isConjugate_step (grid_lt N) c).memLp.1
    have e1 : U i - stepLp N c = (hgm.toLp g - stepLp N c) + (U i - hgm.toLp g) := by abel
    have n1 : ‖hgm.toLp g - stepLp N c‖ ≤ ε / 4 := by
      rw [stepLp, ← MemLp.toLp_sub, Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hc
    have n2 : ‖U i - hgm.toLp g‖ ≤ ε / 4 := by
      have : U i = (Lp.memLp (U i)).toLp (U i) := (Lp.toLp_coeFn _ _).symm
      rw [this, ← MemLp.toLp_sub, Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hg
    rw [e1]
    exact (norm_add_le _ _).trans_lt (by linarith)
  obtain ⟨N, hN⟩ := (eventually_all.2 key).exists
  choose c hc using hN
  exact ⟨N, c, hc⟩

/-! ### The operator on `L²` -/

lemma exists_transform (F : L2) : ∃ G, (F, G) ∈ conjugatePairs.topologicalClosure := by
  have h : ∀ n : ℕ, ∃ p ∈ conjugatePairs, ‖F - p.1‖ < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨N, c, hc⟩ := step_dense (fun _ : Unit => F) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨_, step_mem N (c ()), hc ()⟩
  choose p hp hpF using h
  have h1 : Tendsto (fun n => (p n).1) atTop (𝓝 F) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev]; exact (hpF n).le
  have h2 : CauchySeq fun n => (p n).2 := by
    have hc := h1.cauchySeq
    rw [Metric.cauchySeq_iff] at hc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have := closure_isometry (conjugatePairs.le_topologicalClosure
      (conjugatePairs.sub_mem (hp m) (hp n)))
    rw [dist_eq_norm]
    have h3 := hN m hm n hn
    rw [dist_eq_norm] at h3
    simp only [Prod.fst_sub, Prod.snd_sub] at this
    rwa [this]
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete h2
  refine ⟨G, mem_closure_of_tendsto (h1.prodMk_nhds hG) (Eventually.of_forall fun n => hp n)⟩

lemma transform_unique {F G G' : L2} (h : (F, G) ∈ conjugatePairs.topologicalClosure)
    (h' : (F, G') ∈ conjugatePairs.topologicalClosure) : G = G' := by
  have := closure_isometry (Submodule.sub_mem _ h h')
  simp only [Prod.mk_sub_mk, sub_self, norm_zero, norm_eq_zero] at this
  exact sub_eq_zero.1 this

/-- The second component of the pair in the closure with the first component `F`. -/
noncomputable def hilbertFun (F : L2) : L2 := (exists_transform F).choose

lemma hilbertFun_mem (F : L2) : (F, hilbertFun F) ∈ conjugatePairs.topologicalClosure :=
  (exists_transform F).choose_spec

lemma hilbertFun_add (F G : L2) : hilbertFun (F + G) = hilbertFun F + hilbertFun G := by
  have h := Submodule.add_mem _ (hilbertFun_mem F) (hilbertFun_mem G)
  rw [Prod.mk_add_mk] at h
  exact transform_unique (hilbertFun_mem _) h

lemma hilbertFun_smul (r : ℝ) (F : L2) : hilbertFun (r • F) = r • hilbertFun F := by
  have h := Submodule.smul_mem _ r (hilbertFun_mem F)
  rw [Prod.smul_mk] at h
  exact transform_unique (hilbertFun_mem _) h

lemma hilbertFun_norm (F : L2) : ‖hilbertFun F‖ = ‖F‖ := by
  have h := closure_isometry (hilbertFun_mem F)
  exact h

attribute [irreducible] hilbertFun

/-- The Hilbert transform on `L²(ℝ)` as a linear map. -/
noncomputable def hilbertLin : L2 →ₗ[ℝ] L2 where
  toFun := hilbertFun
  map_add' := hilbertFun_add
  map_smul' := hilbertFun_smul

/-- The Hilbert transform on `L²(ℝ)`, a linear isometry. -/
noncomputable def hilbertL2 : L2 →ₗᵢ[ℝ] L2 := ⟨hilbertLin, hilbertFun_norm⟩

lemma hilbertL2_mem (F : L2) : (F, hilbertL2 F) ∈ conjugatePairs.topologicalClosure :=
  hilbertFun_mem F

lemma hilbertL2_step (N : ℕ) (c : Grid N → ℝ) : hilbertL2 (stepLp N c) = stepHLp N c :=
  transform_unique (hilbertL2_mem _) (conjugatePairs.le_topologicalClosure (step_mem N c))

/-- The principal value agrees almost everywhere with the operator on `L²`. -/
theorem Tame.hilbertL2_eq {f : ℝ → ℝ} {L R : ℝ} (hf : Tame f L R) :
    hilbertL2 (hf.memLp_self.toLp f) =ᵐ[volume] hilbertTransform f := by
  set G := hf.hilbert_memLp.toLp (hilbertTransform f) with hG
  have key : ∀ (N : ℕ) (c : Grid N → ℝ),
      ⟪stepLp N c, hilbertL2 (hf.memLp_self.toLp f) - G⟫_ℝ = 0 := by
    intro N c
    have h1 : ⟪stepLp N c, hilbertL2 (hf.memLp_self.toLp f)⟫_ℝ =
        -⟪stepHLp N c, hf.memLp_self.toLp f⟫_ℝ := by
      have h := closure_skew (step_mem N c) (hilbertL2_mem (hf.memLp_self.toLp f))
      exact h
    have h3 : G =ᵐ[volume] hilbertTransform f := hf.hilbert_memLp.coeFn_toLp
    rw [inner_sub_right, sub_eq_zero, h1, inner_eq_integral (stepHLp_ae N c) hf.memLp_self.coeFn_toLp,
      inner_eq_integral (stepLp_ae N c) h3]
    have i1 : ∀ m : Grid N, Integrable fun x => c m * (intervalH (gridL N m) (gridR N m) x * f x) :=
      fun m => (MemLp.integrable_mul (isConjugate_interval (grid_lt N m)).memLp.2.2.1
        hf.memLp_self).const_mul _
    have i2 : ∀ m : Grid N, Integrable fun x =>
        c m * ((Ico (gridL N m) (gridR N m)).indicator (fun _ => (1 : ℝ)) x * hilbertTransform f x) :=
      fun m => (MemLp.integrable_mul (isConjugate_interval (grid_lt N m)).memLp.1
        hf.hilbert_memLp).const_mul _
    simp only [stepH, stepFun, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun m _ => i1 m, integral_finsetSum _ fun m _ => i2 m,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, integral_const_mul, ← mul_neg]
    congr 1
    have e := hf.integral_interval (grid_lt N m)
    rw [← integral_indicator measurableSet_Ico] at e
    have e1 : ∀ x, (Ico (gridL N m) (gridR N m)).indicator (fun _ => (1 : ℝ)) x * hilbertTransform f x =
        (Ico (gridL N m) (gridR N m)).indicator (hilbertTransform f) x := fun x => by
      by_cases hx : x ∈ Ico (gridL N m) (gridR N m)
      · rw [indicator_of_mem hx, indicator_of_mem hx, one_mul]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
    simp only [e1, e]
    congr 1; congr 1; ext x; ring
  have h0 : hilbertL2 (hf.memLp_self.toLp f) - G = 0 := by
    set D := hilbertL2 (hf.memLp_self.toLp f) - G with hD
    by_contra hne
    have hpos : 0 < ‖D‖ := norm_pos_iff.2 hne
    obtain ⟨N, c, hc⟩ := step_dense (fun _ : Unit => D) hpos
    have h1 := real_inner_le_norm (D - stepLp N (c ())) D
    rw [inner_sub_left, key, sub_zero, real_inner_self_eq_norm_sq] at h1
    nlinarith [hc ()]
  rw [sub_eq_zero.1 h0]
  exact MemLp.coeFn_toLp _

/-! ### The matrix estimate -/

variable {ι : Type*} [Fintype ι]

/-- The norm of a family in `L²(ℓ¹)`. -/
noncomputable def normL1 (F : ι → L2) : ℝ := ‖∑ i, |F i|‖

lemma continuous_normL1 : Continuous (normL1 : (ι → L2) → ℝ) := by
  have h : Continuous fun x : L2 => |x| := by
    have : (fun x : L2 => |x|) = fun x => x ⊔ -x := rfl
    rw [this]; exact continuous_id.sup continuous_neg
  exact continuous_norm.comp (continuous_finsetSum _ fun i _ => h.comp (continuous_apply i))

lemma normL1_step (N : ℕ) (c : ι → Grid N → ℝ) : normL1 (fun i => stepLp N (c i)) =
    √((stepModel (grid_lt N) (grid_disjoint N)).I fun m => (∑ i, |c i m|) ^ 2) := by
  have hae : (∑ i, |stepLp N (c i)| : L2) =ᵐ[volume]
      fun x => ∑ i, |stepFun (gridL N) (gridR N) (c i) x| := by
    have h1 : ∀ i, (|stepLp N (c i)| : L2) =ᵐ[volume] fun x => |stepFun (gridL N) (gridR N) (c i) x| :=
      fun i => by
        filter_upwards [Lp.coeFn_abs (stepLp N (c i)),
          MemLp.coeFn_toLp (isConjugate_step (grid_lt N) (c i)).memLp.1] with x h1 h2
        rw [h1]; exact congrArg abs h2
    have h2 : (∑ i, |stepLp N (c i)| : L2) =ᵐ[volume] ∑ i, ((|stepLp N (c i)| : L2) : ℝ → ℝ) :=
      Lp.coeFn_finsetSum _ _
    refine h2.trans ?_
    filter_upwards [ae_all_iff.2 h1] with x hx
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hx i
  have h2 := inner_eq_integral hae hae
  rw [real_inner_self_eq_norm_sq] at h2
  rw [normL1, ← Real.sqrt_sq (norm_nonneg (∑ i, |stepLp N (c i)|)), h2]
  congr 1
  refine Eq.trans ?_ (integral_stepFun (grid_lt N) _)
  congr 1; ext x
  rcases cell_cases (grid_disjoint N) x with ⟨m, hm⟩ | h0
  · rw [hm]; simp only [hm]; ring
  · rw [h0]; simp only [h0]; simp

/-- The matrix estimate for step functions on a common grid. -/
lemma offSign_grid (n N : ℕ) (k f : Fin (2 ^ n) → Grid N → ℝ) :
    |∑ i, ⟪stepLp N (k i), ∑ j : Fin (2 ^ n), offSign n i j • hilbertL2 (stepLp N (f j))⟫_ℝ| ≤
      √(22 * n) * (normL1 (fun i => stepLp N (k i)) * normL1 (fun i => stepLp N (f i))) := by
  classical
  have h := offSign_bilinear (stepModel (grid_lt N) (grid_disjoint N)) n k f
  rw [normL1_step, normL1_step]
  refine (congrArg abs ?_).trans_le h
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matApply, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_right, hilbertL2_step, smul_eq_mul, stepModel_B,
    inner_eq_integral (stepLp_ae N (k i)) (stepHLp_ae N (f j))]

lemma tendsto_of_norm_lt {x : L2} {y : ℕ → L2} (h : ∀ m : ℕ, ‖x - y m‖ < 1 / ((m : ℝ) + 1)) :
    Tendsto y atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [norm_sub_rev]; exact (h m).le

/-- **The matrix estimate** on `L²`: `D_n - I` composed with the Hilbert transform is bounded from
`L²(ℓ¹)` to `L²(ℓ^∞)` with constant `√(22 n)`. -/
theorem offSign_L2 (n : ℕ) (K F : Fin (2 ^ n) → L2) :
    |∑ i, ⟪K i, ∑ j : Fin (2 ^ n), offSign n i j • hilbertL2 (F j)⟫_ℝ| ≤
      √(22 * n) * (normL1 K * normL1 F) := by
  choose N c hc using fun m : ℕ =>
    step_dense (Sum.elim K F) (ε := 1 / ((m : ℝ) + 1)) (by positivity)
  have hK : ∀ i, Tendsto (fun m => stepLp (N m) (c m (Sum.inl i))) atTop (𝓝 (K i)) := fun i =>
    tendsto_of_norm_lt fun m => hc m (Sum.inl i)
  have hF : ∀ i, Tendsto (fun m => stepLp (N m) (c m (Sum.inr i))) atTop (𝓝 (F i)) := fun i =>
    tendsto_of_norm_lt fun m => hc m (Sum.inr i)
  have hH : ∀ i, Tendsto (fun m => hilbertL2 (stepLp (N m) (c m (Sum.inr i)))) atTop
      (𝓝 (hilbertL2 (F i))) := fun i => (hilbertL2.continuous.tendsto (F i)).comp (hF i)
  have hS : ∀ i : Fin (2 ^ n), Tendsto (fun m => ∑ j : Fin (2 ^ n),
      offSign n i j • hilbertL2 (stepLp (N m) (c m (Sum.inr j)))) atTop
      (𝓝 (∑ j : Fin (2 ^ n), offSign n i j • hilbertL2 (F j))) := fun i =>
    tendsto_finsetSum _ fun j _ => (hH j).const_smul (offSign n i j)
  have t1 : Tendsto (fun m => |∑ i : Fin (2 ^ n), ⟪stepLp (N m) (c m (Sum.inl i)),
      ∑ j : Fin (2 ^ n), offSign n i j • hilbertL2 (stepLp (N m) (c m (Sum.inr j)))⟫_ℝ|) atTop
      (𝓝 |∑ i, ⟪K i, ∑ j : Fin (2 ^ n), offSign n i j • hilbertL2 (F j)⟫_ℝ|) :=
    (tendsto_finsetSum _ fun i _ => (hK i).inner (hS i)).abs
  have t2 : Tendsto (fun m => normL1 fun i => stepLp (N m) (c m (Sum.inl i))) atTop (𝓝 (normL1 K)) :=
    (continuous_normL1.tendsto K).comp (tendsto_pi_nhds.2 hK)
  have t3 : Tendsto (fun m => normL1 fun i => stepLp (N m) (c m (Sum.inr i))) atTop (𝓝 (normL1 F)) :=
    (continuous_normL1.tendsto F).comp (tendsto_pi_nhds.2 hF)
  exact le_of_tendsto_of_tendsto' t1 ((t2.mul t3).const_mul _) fun m =>
    offSign_grid n (N m) (fun i => c m (Sum.inl i)) (fun i => c m (Sum.inr i))

end HilbertUmdAllExponents.Line
