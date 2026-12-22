import HilbertUmdAllExponents.HilbertConstant
import HilbertUmdAllExponents.Transference

/-!
# The comparison theorem at the exponent two

The eight inequalities for the Hilbert transform constants and the unconditionality constants of
`X_n` and `Y_n` in `L²`, for real and for complex scalars, with explicit constants.
-/

open MeasureTheory HilbertUMD
open HilbertUmdAllExponents.Dyadic
open scoped ENNReal NNReal

namespace HilbertUmdAllExponents

universe u

section General

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

theorem beta_le {p : ℝ} (hp : 1 ≤ p) {c : ℝ} (hc : 0 ≤ c) (h : DyadicBound p 𝕜 E c) :
    Paper.beta.{u} 𝕜 (ENNReal.ofReal p) E ≤ ENNReal.ofReal c := by
  have h' : DyadicBound p 𝕜 E (c.toNNReal : ℝ) := by rwa [Real.coe_toNNReal c hc]
  exact iInf₂_le (α := ℝ≥0∞) c.toNNReal (h'.umdBound hp)

theorem le_beta {p : ℝ} (hp : 0 < p) {c : ℝ} (h : ∀ C : ℝ, 0 ≤ C → DyadicBound p 𝕜 E C → c ≤ C) :
    ENNReal.ofReal c ≤ Paper.beta.{u} 𝕜 (ENNReal.ofReal p) E := by
  refine le_iInf₂ fun C hC => ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (h C C.2 (dyadicBound_of_umdBound hp hC))

/-- The unconditionality constant does not depend on the universe of the sample spaces, and it is
the constant for dyadic martingales. -/
theorem beta_eq_dyadic {p : ℝ} (hp : 1 ≤ p) : Paper.beta.{u} 𝕜 (ENNReal.ofReal p) E =
    ⨅ (C : ℝ≥0) (_ : DyadicBound p 𝕜 E C), (C : ℝ≥0∞) := by
  refine iInf_congr fun C => ?_
  exact iInf_congr_Prop (umdBound_iff_dyadicBound hp) fun _ => rfl

end General

theorem ofReal_two : ENNReal.ofReal 2 = 2 := by norm_num

theorem sqrt_succ_le {n : ℕ} (hn : 1 ≤ n) : Real.sqrt ((n : ℝ) + 1) ≤ 71 / 50 * Real.sqrt n := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith

section Bounds

variable (𝕜 : Type*) [RCLike 𝕜] (n : ℕ)

theorem hbar_X_ge [NormedSpace ℝ (XSpace 𝕜 n)] :
    ENNReal.ofReal (n / 7) ≤ Paper.hbar 𝕜 2 (XSpace 𝕜 n) :=
  le_hbar fun _ hC => (Line.le_hilbertConstant_spaceX 𝕜 n).trans
    (lineConstant_le ((hilbertEstimate_iff (summation_finVec n)).1 hC))

theorem hbar_Y_ge [NormedSpace ℝ (YSpace 𝕜 n)] :
    ENNReal.ofReal (Real.sqrt n / 6) ≤ Paper.hbar 𝕜 2 (YSpace 𝕜 n) :=
  le_hbar fun _ hC => (Line.le_hilbertConstant_spaceY 𝕜 n).trans
    (lineConstant_le ((hilbertEstimate_iff (signedDyadic_finVec n)).1 hC))

/-- An upper bound for the constant is an estimate, since the infimum is attained. -/
theorem estimate_of_lineConstant_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p C : ℝ≥0∞}
    (hp : p ≠ 0) (h : Line.hilbertConstant p E ≤ C) : HilbertEstimate p E C := by
  intro f hf hs
  have hfin := (eLpNorm_lt_top_of_compact hf hs p).ne
  have h1 : eLpNorm (Line.hilbertTransform f) p volume ≤ Line.hilbertConstant p E * eLpNorm f p volume := by
    rcases eq_or_ne (eLpNorm f p volume) 0 with h0 | h0
    · have hf0 : f = 0 := by
        have := (eLpNorm_eq_zero_iff hp).1 h0
        exact (hf.continuous.ae_eq_iff_eq volume continuous_zero).1 this
      have : Line.hilbertTransform f = 0 := by
        subst hf0
        funext x
        obtain ⟨L, R, ht⟩ := Line.exists_tame hf hs
        rw [ht.hilbert_eq]; simp [Line.oddQuotient]
      rw [this, eLpNorm_zero]; exact bot_le
    · rw [← ENNReal.div_le_iff h0 hfin]
      exact le_sInf fun D hD => by rw [ENNReal.div_le_iff h0 hfin]; exact hD f hf hs
  exact h1.trans (mul_le_mul_left h _)

theorem hbar_X_le [NormedSpace ℝ (XSpace 𝕜 n)] :
    Paper.hbar 𝕜 2 (XSpace 𝕜 n) ≤ ENNReal.ofReal (n + 1) :=
  hbar_le ((hilbertEstimate_iff (summation_finVec n)).2
    (estimate_of_lineConstant_le two_ne_zero (Line.hilbertConstant_spaceX_le 𝕜 n)))

theorem hbar_Y_le [NormedSpace ℝ (YSpace 𝕜 n)] :
    Paper.hbar 𝕜 2 (YSpace 𝕜 n) ≤ ENNReal.ofReal (5 * Real.sqrt (n + 1)) :=
  hbar_le ((hilbertEstimate_iff (signedDyadic_finVec n)).2
    (estimate_of_lineConstant_le two_ne_zero (Line.hilbertConstant_spaceY_le 𝕜 n)))

/-- The dyadic estimates of `X_n` and `Y_n` over the two fields. -/
theorem dyadic_estimates {p : ℝ} (hp : 1 < p) :
    DyadicBound p ℂ (XSpace ℂ n) (cExt p * (39 * Real.sqrt (n + 1))) ∧
    DyadicBound p ℝ (XSpace ℝ n) (cExt p * (39 * Real.sqrt (n + 1))) ∧
    DyadicBound p ℂ (YSpace ℂ n) (cExt p * (n + 1)) ∧
    DyadicBound p ℝ (YSpace ℝ n) (cExt p * (n + 1)) :=
  ⟨dyadicBound_X_complex hp n, (dyadicBound_X_complex hp n).real_of_complex (summation_complexVec n),
    dyadicBound_Y_complex hp n, (dyadicBound_Y_complex hp n).real_of_complex (signedDyadic_complexVec n)⟩

end Bounds

/-- **The comparison theorem with explicit constants, complex scalars.** -/
theorem bounds_complex (n : ℕ) :
    (ENNReal.ofReal (n / 7) ≤ Paper.hbar ℂ 2 (XSpace ℂ n) ∧
      Paper.hbar ℂ 2 (XSpace ℂ n) ≤ ENNReal.ofReal (n + 1)) ∧
    (ENNReal.ofReal (Real.sqrt n / 6) ≤ Paper.beta.{u} ℂ 2 (XSpace ℂ n) ∧
      Paper.beta.{u} ℂ 2 (XSpace ℂ n) ≤ ENNReal.ofReal (39 * Real.sqrt (n + 1))) ∧
    (ENNReal.ofReal (2 * n / 3) ≤ Paper.beta.{u} ℂ 2 (YSpace ℂ n) ∧
      Paper.beta.{u} ℂ 2 (YSpace ℂ n) ≤ ENNReal.ofReal (n + 1)) ∧
    (ENNReal.ofReal (Real.sqrt n / 6) ≤ Paper.hbar ℂ 2 (YSpace ℂ n) ∧
      Paper.hbar ℂ 2 (YSpace ℂ n) ≤ ENNReal.ofReal (5 * Real.sqrt (n + 1))) := by
  obtain ⟨h1, -, h3, -⟩ := dyadic_estimates n one_lt_two
  rw [cExt_two, one_mul] at h1 h3
  refine ⟨⟨hbar_X_ge ℂ n, hbar_X_le ℂ n⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hbar_Y_ge ℂ n, hbar_Y_le ℂ n⟩ <;>
    rw [← ofReal_two]
  · exact le_beta two_pos fun C hC h => lower_X_two hC (h.real_of_complex (summation_complexVec n))
  · exact beta_le one_le_two (by positivity) h1
  · exact le_beta two_pos fun C hC h =>
      lower_Y two_pos hC (h.real_of_complex (signedDyadic_complexVec n))
  · exact beta_le one_le_two (by positivity) h3

/-- **The comparison theorem with explicit constants, real scalars.** -/
theorem bounds_real (n : ℕ) :
    (ENNReal.ofReal (n / 7) ≤ Paper.hbar ℝ 2 (XSpace ℝ n) ∧
      Paper.hbar ℝ 2 (XSpace ℝ n) ≤ ENNReal.ofReal (n + 1)) ∧
    (ENNReal.ofReal (Real.sqrt n / 6) ≤ Paper.beta.{u} ℝ 2 (XSpace ℝ n) ∧
      Paper.beta.{u} ℝ 2 (XSpace ℝ n) ≤ ENNReal.ofReal (39 * Real.sqrt (n + 1))) ∧
    (ENNReal.ofReal (2 * n / 3) ≤ Paper.beta.{u} ℝ 2 (YSpace ℝ n) ∧
      Paper.beta.{u} ℝ 2 (YSpace ℝ n) ≤ ENNReal.ofReal (n + 1)) ∧
    (ENNReal.ofReal (Real.sqrt n / 6) ≤ Paper.hbar ℝ 2 (YSpace ℝ n) ∧
      Paper.hbar ℝ 2 (YSpace ℝ n) ≤ ENNReal.ofReal (5 * Real.sqrt (n + 1))) := by
  obtain ⟨-, h2, -, h4⟩ := dyadic_estimates n one_lt_two
  rw [cExt_two, one_mul] at h2 h4
  refine ⟨⟨hbar_X_ge ℝ n, hbar_X_le ℝ n⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hbar_Y_ge ℝ n, hbar_Y_le ℝ n⟩ <;>
    rw [← ofReal_two]
  · exact le_beta two_pos fun C hC h => lower_X_two hC h
  · exact beta_le one_le_two (by positivity) h2
  · exact le_beta two_pos fun C hC h => lower_Y two_pos hC h
  · exact beta_le one_le_two (by positivity) h4

end HilbertUmdAllExponents

universe uΩ

open HilbertUmdAllExponents in
/-- **Theorem of E. Lorist and J. van Neerven.**  There are positive constants `c` and `C` such that
the eight inequalities hold for all `n ≥ 1`, over the real and over the complex numbers.  The
unconditionality constants refer to all σ-finite filtrations. -/
theorem HilbertUMD.Comparison.theorem_1_1 : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    Paper.Theorem11Bounds.{uΩ} ℝ n c C ∧ Paper.Theorem11Bounds.{uΩ} ℂ n c C := by
  refine ⟨1 / 7, 56, by norm_num, by norm_num, fun n hn => ?_⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := sqrt_succ_le hn
  have hs0 := Real.sqrt_nonneg (n : ℝ)
  have lo : ∀ {a : ℝ} {b : ℝ≥0∞} (c : ℝ), ENNReal.ofReal a ≤ b → c ≤ a → ENNReal.ofReal c ≤ b :=
    fun c h hc => (ENNReal.ofReal_le_ofReal hc).trans h
  have up : ∀ {a : ℝ} {b : ℝ≥0∞} (c : ℝ), b ≤ ENNReal.ofReal a → a ≤ c → b ≤ ENNReal.ofReal c :=
    fun c h hc => h.trans (ENNReal.ofReal_le_ofReal hc)
  constructor
  · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩ := bounds_real.{uΩ} n
    exact ⟨finrank_graphSpace _, finrank_graphSpace _, lo _ a1 (by linarith), up _ a2 (by linarith),
      lo _ a3 (by linarith), up _ a4 (by linarith), lo _ a5 (by linarith), up _ a6 (by linarith),
      lo _ a7 (by linarith), up _ a8 (by linarith)⟩
  · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩ := bounds_complex.{uΩ} n
    exact ⟨finrank_graphSpace _, finrank_graphSpace _, lo _ a1 (by linarith), up _ a2 (by linarith),
      lo _ a3 (by linarith), up _ a4 (by linarith), lo _ a5 (by linarith), up _ a6 (by linarith),
      lo _ a7 (by linarith), up _ a8 (by linarith)⟩
