import HilbertUmdAllExponents.Models
import HilbertUmdAllExponents.Line.DyadicEnergy

/-!
# The two definitions of the Hilbert transform constant

For functions of class `C¹` with compact support the principal value exists at every point.  Hence the
estimate with principal values given as a part of the assertion is the estimate for the function
defined by them.  Estimates are inherited by isometrically embedded spaces.
-/

open MeasureTheory Filter HilbertUMD
open scoped ENNReal NNReal Topology

namespace HilbertUmdAllExponents

/-- The estimate for the Hilbert transform on `C¹` functions with compact support. -/
def HilbertEstimate (p : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ℝ≥0∞) : Prop :=
  ∀ f : ℝ → E, ContDiff ℝ 1 f → HasCompactSupport f →
    eLpNorm (Line.hilbertTransform f) p volume ≤ C * eLpNorm f p volume

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isHilbertPV_iff [CompleteSpace E] {f : ℝ → E} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (g : ℝ → E) : IsHilbertPV f g ↔ g = Line.hilbertTransform f := by
  obtain ⟨L, R, ht⟩ := Line.exists_tame hf hs
  have h : ∀ x, Tendsto (fun ε => hilbertTrunc ε f x) (𝓝[>] 0) (𝓝 (Line.hilbertTransform f x)) := by
    intro x
    rw [ht.hilbert_eq]
    exact ht.tendsto x
  exact ⟨fun hg => funext fun x => tendsto_nhds_unique (hg x) (h x), fun hg => hg ▸ h⟩

theorem eLpNorm_lt_top_of_compact {f : ℝ → E} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (p : ℝ≥0∞) : eLpNorm f p volume < ∞ :=
  (hf.continuous.memLp_of_hasCompactSupport hs).eLpNorm_lt_top

theorem hilbertBound_iff {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E] {p : ℝ≥0∞}
    {C : ℝ≥0} : HilbertBound p (ContinuousLinearMap.id 𝕜 E) C ↔ HilbertEstimate p E C := by
  constructor
  · intro h f hf hs
    obtain ⟨g, hg, -, hn⟩ := h f hf hs
    rwa [(isHilbertPV_iff hf hs g).1 hg] at hn
  · intro h f hf hs
    obtain ⟨L, R, ht⟩ := Line.exists_tame hf hs
    have hfin : eLpNorm (Line.hilbertTransform f) p volume < ∞ :=
      (h f hf hs).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (eLpNorm_lt_top_of_compact hf hs p))
    exact ⟨Line.hilbertTransform f, (isHilbertPV_iff hf hs _).2 rfl, hfin, h f hf hs⟩

/-- Isometrically embedded spaces inherit the estimate. -/
theorem HilbertEstimate.of_embedding [CompleteSpace E] [CompleteSpace F] {p C : ℝ≥0∞}
    (h : HilbertEstimate p F C) (ι : E →L[ℝ] F) (hn : ∀ x, ‖ι x‖ = ‖x‖) : HilbertEstimate p E C := by
  intro f hf hs
  have hf' : ContDiff ℝ 1 fun x => ι (f x) := ι.contDiff.comp hf
  have hs' : HasCompactSupport fun x => ι (f x) := hs.comp_left (map_zero ι)
  obtain ⟨L, R, ht⟩ := Line.exists_tame hf hs
  obtain ⟨L', R', ht'⟩ := Line.exists_tame hf' hs'
  have h1 := h _ hf' hs'
  have e1 : eLpNorm (Line.hilbertTransform fun x => ι (f x)) p volume =
      eLpNorm (Line.hilbertTransform f) p volume :=
    eLpNorm_congr_norm_ae ht'.hilbert_measurable.aestronglyMeasurable ht.hilbert_measurable.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [ht.hilbert_clm ι ht', hn])
  have e2 : eLpNorm (fun x => ι (f x)) p volume = eLpNorm f p volume :=
    eLpNorm_congr_norm_ae hf'.continuous.aestronglyMeasurable hf.continuous.aestronglyMeasurable (ae_of_all _ fun x => hn _)
  rwa [e1, e2] at h1

/-- An additive isometry gives a real linear isometry. -/
theorem HilbertEstimate.of_addMonoidHom [CompleteSpace E] [CompleteSpace F] {p C : ℝ≥0∞}
    (h : HilbertEstimate p F C) (ι : E →+ F) (hn : ∀ x, ‖ι x‖ = ‖x‖) : HilbertEstimate p E C :=
  h.of_embedding (ι.toRealLinearMap (AddMonoidHomClass.isometry_of_norm ι hn).continuous) hn

theorem hbar_le {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E] {p : ℝ≥0∞} {c : ℝ}
    (h : HilbertEstimate p E (ENNReal.ofReal c)) : Paper.hbar 𝕜 p E ≤ ENNReal.ofReal c :=
  iInf₂_le (α := ℝ≥0∞) c.toNNReal (hilbertBound_iff.2 h)

theorem le_hbar {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E] {p c : ℝ≥0∞}
    (h : ∀ C : ℝ≥0, HilbertEstimate p E C → c ≤ C) : c ≤ Paper.hbar 𝕜 p E :=
  le_iInf₂ fun C hC => h C (hilbertBound_iff.1 hC)

end

section Spaces

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n}
  {T' : (Fin (2 ^ n) → 𝕜) →ₗ[𝕜] (Fin (2 ^ n) → 𝕜)}

instance completeSpace_line : CompleteSpace (Line.GraphSpace T') :=
  FiniteDimensional.completeSpace 𝕜 (Line.GraphSpace T')

/-- The estimates for the two descriptions of a graph space are equivalent. -/
theorem hilbertEstimate_iff [NormedSpace ℝ (GraphSpace T)]
    (h : ∀ x i, T (finVec x) i = T' x (leafFin n i)) {p C : ℝ≥0∞} :
    HilbertEstimate p (GraphSpace T) C ↔ HilbertEstimate p (Line.GraphSpace T') C :=
  ⟨fun H => H.of_addMonoidHom (finToLeaf T' T) (norm_finToLeaf h),
    fun H => H.of_addMonoidHom (leafToFin T T') (norm_leafToFin h)⟩

theorem lineConstant_le {p C : ℝ≥0∞} (h : HilbertEstimate p (Line.GraphSpace T') C) :
    Line.hilbertConstant p (Line.GraphSpace T') ≤ C := Line.hilbertConstant_le h

end Spaces

/-- The Hilbert transform constant of a real space is at most the one of the complex space. -/
theorem HilbertEstimate.real_of_complex {n : ℕ} {T : Vec ℝ n →ₗ[ℝ] Vec ℝ n}
    {T' : Vec ℂ n →ₗ[ℂ] Vec ℂ n} (hT : ∀ x i, T' (complexVec x) i = (T x i : ℂ)) {p C : ℝ≥0∞}
    (h : HilbertEstimate p (GraphSpace T') C) : HilbertEstimate p (GraphSpace T) C :=
  h.of_addMonoidHom (complexify T T').toAddMonoidHom (norm_complexify hT)

end HilbertUmdAllExponents
