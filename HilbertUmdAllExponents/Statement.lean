/-
The definitions in this file, from `HilbertUMD.Leaf` to `HilbertUMD.Paper.Theorem11Bounds`, are
reproduced from the file `Challenge.lean` of the repository
https://github.com/elorist/UMD_Hilberttransform by Emiel Lorist and Jan van Neerven (commit
51cf8660355b446c1a2409d57531f74073532c4d, version number 1.0.0), which is distributed under the
Apache License 2.0.

Changes: the file is adapted from Lean 4.35.0 to Lean 4.36.0 and is no longer divided into public and
private parts, the lemmas which are not needed for the definitions are omitted, and the proofs which
enter the construction of the norms have been replaced.  The mathematical content of the definitions
is unchanged.
-/
import Mathlib

/-!
# The statement of the comparison theorem

The spaces `X_n` and `Y_n`, the Hilbert transform constant defined with everywhere existing principal
values, and the unconditionality constant for all σ-finite filtrations, in the form given by
E. Lorist and J. van Neerven.
-/

noncomputable section

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal NNReal

namespace HilbertUMD
universe uΩ

/-! ### The dyadic tree -/

/-- Leaves of the full binary tree, the left half first. -/
abbrev Leaf : ℕ → Type
  | 0 => Fin 1
  | n + 1 => Leaf n ⊕ Leaf n

instance leafFintype : (n : ℕ) → Fintype (Leaf n)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | n + 1 => by
    letI := leafFintype n
    exact inferInstanceAs (Fintype (Leaf n ⊕ Leaf n))

/-- The nodes of the tree, including the root and the leaves. -/
abbrev Node : ℕ → Type
  | 0 => Fin 1
  | n + 1 => Unit ⊕ (Node n ⊕ Node n)

instance nodeFintype : (n : ℕ) → Fintype (Node n)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | n + 1 => by
    letI := nodeFintype n
    exact inferInstanceAs (Fintype (Unit ⊕ (Node n ⊕ Node n)))

theorem card_leaf : ∀ n : ℕ, Fintype.card (Leaf n) = 2 ^ n
  | 0 => rfl
  | n + 1 => by rw [pow_succ, mul_two, ← card_leaf n]; exact Fintype.card_sum

section Norms

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Scalar families indexed by the leaves. -/
abbrev Vec (𝕜 : Type*) (n : ℕ) := Leaf n → 𝕜

/-- The left half of a vector. -/
def left {n : ℕ} (x : Vec 𝕜 (n + 1)) : Vec 𝕜 n := fun i => x (Sum.inl i)

/-- The right half of a vector. -/
def right {n : ℕ} (x : Vec 𝕜 (n + 1)) : Vec 𝕜 n := fun i => x (Sum.inr i)

/-- The sum of all coordinates. -/
def total {n : ℕ} (x : Vec 𝕜 n) : 𝕜 := ∑ i, x i

theorem total_add {n : ℕ} (x y : Vec 𝕜 n) : total (x + y) = total x + total y :=
  Finset.sum_add_distrib

theorem total_smul {n : ℕ} (c : 𝕜) (x : Vec 𝕜 n) : total (c • x) = c * total x :=
  (Finset.mul_sum _ _ _).symm

theorem total_succ {n : ℕ} (x : Vec 𝕜 (n + 1)) : total x = total (left x) + total (right x) :=
  Fintype.sum_sum_type x

/-- The sum of coordinates below each node. -/
def blockSum : (n : ℕ) → Vec 𝕜 n → Node n → 𝕜
  | 0, x, i => x i
  | _n + 1, x, Sum.inl _ => total x
  | n + 1, x, Sum.inr (Sum.inl i) => blockSum n (left x) i
  | n + 1, x, Sum.inr (Sum.inr i) => blockSum n (right x) i

theorem blockSum_add : ∀ (n : ℕ) (x y : Vec 𝕜 n) (i : Node n),
    blockSum n (x + y) i = blockSum n x i + blockSum n y i
  | 0, _, _, _ => rfl
  | _ + 1, x, y, Sum.inl _ => total_add x y
  | n + 1, x, y, Sum.inr (Sum.inl i) => blockSum_add n (left x) (left y) i
  | n + 1, x, y, Sum.inr (Sum.inr i) => blockSum_add n (right x) (right y) i

theorem blockSum_smul : ∀ (n : ℕ) (c : 𝕜) (x : Vec 𝕜 n) (i : Node n),
    blockSum n (c • x) i = c * blockSum n x i
  | 0, _, _, _ => rfl
  | _ + 1, c, x, Sum.inl _ => total_smul c x
  | n + 1, c, x, Sum.inr (Sum.inl i) => blockSum_smul n c (left x) i
  | n + 1, c, x, Sum.inr (Sum.inr i) => blockSum_smul n c (right x) i

/-- The family of block sums as a linear map into a Euclidean space. -/
def dyadicMap (n : ℕ) : Vec 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 (Node n) where
  toFun x := WithLp.toLp 2 (blockSum n x)
  map_add' x y := by ext i; exact blockSum_add n x y i
  map_smul' c x := by ext i; exact blockSum_smul n c x i

/-- The Hilbert space norm of the family of block sums. -/
def hilbertNorm (n : ℕ) : Seminorm 𝕜 (Vec 𝕜 n) :=
  (normSeminorm 𝕜 (EuclideanSpace 𝕜 (Node n))).comp (dyadicMap n)

/-- The norm of `ℓ¹`. -/
def l1Norm (n : ℕ) : Seminorm 𝕜 (Vec 𝕜 n) :=
  Seminorm.of (fun x => ∑ i, ‖x i‖)
    (fun x y => (Finset.sum_le_sum fun i _ => norm_add_le (x i) (y i)).trans_eq
      Finset.sum_add_distrib)
    (fun c x => by simp only [Pi.smul_apply, norm_smul, Finset.mul_sum])

/-- The infimum norm `ℓ¹ + H`. -/
def sumNorm (n : ℕ) : Seminorm 𝕜 (Vec 𝕜 n) := l1Norm n ⊓ hilbertNorm n

theorem sumNorm_eq_iInf (n : ℕ) (x : Vec 𝕜 n) :
    sumNorm n x = ⨅ u : Vec 𝕜 n, l1Norm n u + hilbertNorm n (x - u) := rfl

/-- Every coordinate is a block sum. -/
theorem exists_blockSum_eq : ∀ (n : ℕ) (i : Leaf n), ∃ j : Node n, ∀ x : Vec 𝕜 n, blockSum n x j = x i
  | 0, i => ⟨i, fun _ => rfl⟩
  | n + 1, Sum.inl i => by
    obtain ⟨j, hj⟩ := exists_blockSum_eq n i
    exact ⟨Sum.inr (Sum.inl j), fun x => hj (left x)⟩
  | n + 1, Sum.inr i => by
    obtain ⟨j, hj⟩ := exists_blockSum_eq n i
    exact ⟨Sum.inr (Sum.inr j), fun x => hj (right x)⟩

theorem norm_coord_le_hilbertNorm (n : ℕ) (x : Vec 𝕜 n) (i : Leaf n) : ‖x i‖ ≤ hilbertNorm n x := by
  obtain ⟨j, hj⟩ := exists_blockSum_eq (𝕜 := 𝕜) n i
  rw [← hj x]
  exact PiLp.norm_apply_le (dyadicMap n x) j

theorem norm_coord_le_sumNorm (n : ℕ) (x : Vec 𝕜 n) (i : Leaf n) : ‖x i‖ ≤ sumNorm n x := by
  rw [sumNorm_eq_iInf]
  refine le_ciInf fun u => ?_
  have h1 : ‖u i‖ ≤ l1Norm n u :=
    Finset.single_le_sum (f := fun i => ‖u i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have h2 := norm_coord_le_hilbertNorm n (x - u) i
  calc ‖x i‖ = ‖u i + (x - u) i‖ := by rw [Pi.sub_apply, add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)

end Norms

/-! ### The matrices -/

section Matrices

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The summation matrix. -/
def summation : (n : ℕ) → Vec 𝕜 n → Vec 𝕜 n
  | 0, x => x
  | n + 1, x => Sum.elim (summation n (left x))
      (fun i => total (left x) + summation n (right x) i)

/-- The signed dyadic matrix. -/
def signedDyadic : (n : ℕ) → Vec 𝕜 n → Vec 𝕜 n
  | 0, x => x
  | n + 1, x => Sum.elim
      (fun i => signedDyadic n (left x) i + (-1 : 𝕜) ^ (n + 1) * total (right x))
      (fun i => (-1 : 𝕜) ^ (n + 1) * total (left x) + signedDyadic n (right x) i)

theorem summation_add : ∀ (n : ℕ) (x y : Vec 𝕜 n) (i : Leaf n),
    summation n (x + y) i = summation n x i + summation n y i
  | 0, _, _, _ => rfl
  | n + 1, x, y, Sum.inl i => summation_add n (left x) (left y) i
  | n + 1, x, y, Sum.inr i => by
    have h1 := summation_add n (right x) (right y) i
    have h2 := total_add (left x) (left y)
    change total (left x + left y) + summation n (right x + right y) i =
      total (left x) + summation n (right x) i + (total (left y) + summation n (right y) i)
    rw [h1, h2]; ring

theorem summation_smul : ∀ (n : ℕ) (c : 𝕜) (x : Vec 𝕜 n) (i : Leaf n),
    summation n (c • x) i = c * summation n x i
  | 0, _, _, _ => rfl
  | n + 1, c, x, Sum.inl i => summation_smul n c (left x) i
  | n + 1, c, x, Sum.inr i => by
    have h1 := summation_smul n c (right x) i
    have h2 := total_smul c (left x)
    change total (c • left x) + summation n (c • right x) i =
      c * (total (left x) + summation n (right x) i)
    rw [h1, h2]; ring

theorem signedDyadic_add : ∀ (n : ℕ) (x y : Vec 𝕜 n) (i : Leaf n),
    signedDyadic n (x + y) i = signedDyadic n x i + signedDyadic n y i
  | 0, _, _, _ => rfl
  | n + 1, x, y, Sum.inl i => by
    have h1 := signedDyadic_add n (left x) (left y) i
    have h2 := total_add (right x) (right y)
    change signedDyadic n (left x + left y) i + (-1 : 𝕜) ^ (n + 1) * total (right x + right y) =
      signedDyadic n (left x) i + (-1 : 𝕜) ^ (n + 1) * total (right x) +
        (signedDyadic n (left y) i + (-1 : 𝕜) ^ (n + 1) * total (right y))
    rw [h1, h2]; ring
  | n + 1, x, y, Sum.inr i => by
    have h1 := signedDyadic_add n (right x) (right y) i
    have h2 := total_add (left x) (left y)
    change (-1 : 𝕜) ^ (n + 1) * total (left x + left y) + signedDyadic n (right x + right y) i =
      (-1 : 𝕜) ^ (n + 1) * total (left x) + signedDyadic n (right x) i +
        ((-1 : 𝕜) ^ (n + 1) * total (left y) + signedDyadic n (right y) i)
    rw [h1, h2]; ring

theorem signedDyadic_smul : ∀ (n : ℕ) (c : 𝕜) (x : Vec 𝕜 n) (i : Leaf n),
    signedDyadic n (c • x) i = c * signedDyadic n x i
  | 0, _, _, _ => rfl
  | n + 1, c, x, Sum.inl i => by
    have h1 := signedDyadic_smul n c (left x) i
    have h2 := total_smul c (right x)
    change signedDyadic n (c • left x) i + (-1 : 𝕜) ^ (n + 1) * total (c • right x) =
      c * (signedDyadic n (left x) i + (-1 : 𝕜) ^ (n + 1) * total (right x))
    rw [h1, h2]; ring
  | n + 1, c, x, Sum.inr i => by
    have h1 := signedDyadic_smul n c (right x) i
    have h2 := total_smul c (left x)
    change (-1 : 𝕜) ^ (n + 1) * total (c • left x) + signedDyadic n (c • right x) i =
      c * ((-1 : 𝕜) ^ (n + 1) * total (left x) + signedDyadic n (right x) i)
    rw [h1, h2]; ring

/-- The summation matrix as a linear map. -/
def summationLinear (n : ℕ) : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n where
  toFun := summation n
  map_add' x y := funext (summation_add n x y)
  map_smul' c x := funext (summation_smul n c x)

/-- The signed dyadic matrix as a linear map. -/
def signedDyadicLinear (n : ℕ) : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n where
  toFun := signedDyadic n
  map_add' x y := funext (signedDyadic_add n x y)
  map_smul' c x := funext (signedDyadic_smul n c x)

end Matrices

/-! ### The spaces -/

section Spaces

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The norm `max (‖T x‖_∞, ‖x‖_E)`. -/
def graphNorm (T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n) : Seminorm 𝕜 (Vec 𝕜 n) :=
  (normSeminorm 𝕜 (Vec 𝕜 n)).comp T ⊔ sumNorm n

theorem graphNorm_apply (T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n) (x : Vec 𝕜 n) :
    graphNorm T x = max ‖T x‖ (sumNorm n x) := rfl

theorem eq_zero_of_graphNorm (T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n) (x : Vec 𝕜 n) (h : graphNorm T x = 0) :
    x = 0 := by
  funext i
  have h1 := (norm_coord_le_sumNorm n x i).trans (le_max_right ‖T x‖ _)
  rw [← graphNorm_apply, h] at h1
  exact norm_le_zero_iff.1 h1

/-- The space of scalar families with the graph norm. -/
def GraphSpace (_T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n) := Vec 𝕜 n

instance instAddCommGroupGraphSpace (T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n) : AddCommGroup (GraphSpace T) :=
  inferInstanceAs (AddCommGroup (Vec 𝕜 n))

instance instModuleGraphSpace (T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n) : Module 𝕜 (GraphSpace T) :=
  inferInstanceAs (Module 𝕜 (Vec 𝕜 n))

/-- The graph norm as a norm on the additive group. -/
def graphGroupNorm (T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n) : AddGroupNorm (GraphSpace T) where
  toAddGroupSeminorm := (graphNorm T).toAddGroupSeminorm
  eq_zero_of_map_eq_zero' x := eq_zero_of_graphNorm T x

instance instNormedAddCommGroupGraphSpace (T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n) :
    NormedAddCommGroup (GraphSpace T) :=
  (graphGroupNorm T).toNormedAddCommGroup

instance instNormedSpaceGraphSpace (T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n) : NormedSpace 𝕜 (GraphSpace T) where
  norm_smul_le c x := le_of_eq (map_smul_eq_mul (graphNorm T) c x)

instance instFiniteDimensionalGraphSpace (T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n) :
    FiniteDimensional 𝕜 (GraphSpace T) :=
  inferInstanceAs (FiniteDimensional 𝕜 (Vec 𝕜 n))

instance instCompleteSpaceGraphSpace (T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n) : CompleteSpace (GraphSpace T) :=
  FiniteDimensional.completeSpace 𝕜 (GraphSpace T)

/-- The space `X_n`. -/
abbrev XSpace (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) := GraphSpace (summationLinear (𝕜 := 𝕜) n)

/-- The space `Y_n`. -/
abbrev YSpace (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) := GraphSpace (signedDyadicLinear (𝕜 := 𝕜) n)

theorem finrank_graphSpace (T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n) :
    Module.finrank 𝕜 (GraphSpace T) = 2 ^ n := by
  change Module.finrank 𝕜 (Leaf n → 𝕜) = 2 ^ n
  rw [Module.finrank_fintype_fun_eq_card, card_leaf]

end Spaces

/-! ### The Hilbert transform constant -/

section PrincipalValue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The truncated integral `(1/π) ∫_{|x-y|>ε} f(y)/(x-y) dy`. -/
def hilbertTrunc (ε : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (Real.pi)⁻¹ • ∫ y in {y : ℝ | ε < |x - y|}, (x - y)⁻¹ • f y

/-- The principal value exists at every point and is equal to `g`. -/
def IsHilbertPV (f g : ℝ → E) : Prop :=
  ∀ x : ℝ, Tendsto (fun ε : ℝ => hilbertTrunc ε f x) (𝓝[>] 0) (𝓝 (g x))

end PrincipalValue

section HilbertConstant

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]

/-- The estimate for the Hilbert transform on `C¹` functions with compact support. -/
def HilbertBound (p : ℝ≥0∞) (T : E →L[𝕜] F) (C : ℝ≥0) : Prop :=
  ∀ f : ℝ → E, ContDiff ℝ 1 f → HasCompactSupport f →
    ∃ g : ℝ → F, IsHilbertPV (fun x => T (f x)) g ∧ MemLp g p volume ∧
      eLpNorm g p volume ≤ (C : ℝ≥0∞) * eLpNorm f p volume

/-- The least constant, or infinity if there is none. -/
def hilbertConstant (p : ℝ≥0∞) (T : E →L[𝕜] F) : ℝ≥0∞ :=
  ⨅ (C : ℝ≥0) (_ : HilbertBound p T C), (C : ℝ≥0∞)

end HilbertConstant

/-! ### The unconditionality constant -/

section Martingales

variable {Ω ι E : Type*} [MeasurableSpace Ω] [Preorder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Martingales in `L^p`, characterised by the integrals over sets of finite measure. -/
structure IsLpMartingale (f : ι → Ω → E)
    (ℱ : Filtration ι ‹MeasurableSpace Ω›) (p : ℝ≥0∞) (μ : Measure Ω) : Prop where
  stronglyAdapted : StronglyAdapted ℱ f
  memLp : ∀ i, MemLp (f i) p μ
  setIntegral_eq : ∀ i j, i ≤ j → ∀ s, MeasurableSet[ℱ i] s → μ s < ∞ →
    ∫ x in s, f i x ∂μ = ∫ x in s, f j x ∂μ

end Martingales

section Transforms

variable {Ω E F 𝕜 : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [RCLike 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {m : ℕ}

/-- The sum of the martingale differences. -/
def differenceSum (f : Fin (m + 1) → Ω → E) (x : Ω) : E :=
  ∑ k : Fin m, (f k.succ x - f k.castSucc x)

/-- The martingale transform with deterministic coefficients. -/
def martingaleTransform (T : E →L[𝕜] F) (ε : Fin m → 𝕜)
    (f : Fin (m + 1) → Ω → E) (x : Ω) : F :=
  ∑ k : Fin m, ε k • T (f k.succ x - f k.castSucc x)

end Transforms

section UMDConstant

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The estimate for martingale transforms on all σ-finite sample spaces in the universe `uΩ`, with
all scalars of modulus one. -/
def UMDBound (p : ℝ≥0∞) (T : E →L[𝕜] F) (C : ℝ≥0) : Prop :=
  ∀ (Ω : Type uΩ) (mΩ : MeasurableSpace Ω) (μ : Measure Ω), SigmaFinite μ →
  ∀ (m : ℕ), 1 ≤ m →
  ∀ (ℱ : Filtration (Fin (m + 1)) mΩ), SigmaFiniteFiltration μ ℱ →
  ∀ (f : Fin (m + 1) → Ω → E), IsLpMartingale f ℱ p μ →
  ∀ (ε : Fin m → 𝕜), (∀ k, ‖ε k‖ = 1) →
    eLpNorm (martingaleTransform T ε f) p μ ≤ (C : ℝ≥0∞) * eLpNorm (differenceSum f) p μ

/-- The least constant, or infinity if there is none. -/
def umdConstant (p : ℝ≥0∞) (T : E →L[𝕜] F) : ℝ≥0∞ :=
  ⨅ (C : ℝ≥0) (_ : UMDBound.{uΩ} p T C), (C : ℝ≥0∞)

end UMDConstant

namespace Paper

/-- The first family of spaces. -/
abbrev X (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) := XSpace 𝕜 n

/-- The second family of spaces. -/
abbrev Y (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) := YSpace 𝕜 n

/-- The Hilbert transform constant of a space. -/
abbrev hbar (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] : ℝ≥0∞ :=
  hilbertConstant p (ContinuousLinearMap.id 𝕜 E)

/-- The unconditionality constant of a space. -/
abbrev beta (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] : ℝ≥0∞ :=
  umdConstant.{uΩ} p (ContinuousLinearMap.id 𝕜 E)

/-- The dimensions and the eight inequalities of the comparison theorem at `p = 2`. -/
structure Theorem11Bounds (𝕜 : Type*) [RCLike 𝕜] (n : ℕ)
    [NormedSpace ℝ (X 𝕜 n)] [NormedSpace ℝ (Y 𝕜 n)] (c C : ℝ) : Prop where
  x_dimension : Module.finrank 𝕜 (X 𝕜 n) = 2 ^ n
  y_dimension : Module.finrank 𝕜 (Y 𝕜 n) = 2 ^ n
  x_hilbert_lower : ENNReal.ofReal (c * (n : ℝ)) ≤ hbar 𝕜 2 (X 𝕜 n)
  x_hilbert_upper : hbar 𝕜 2 (X 𝕜 n) ≤ ENNReal.ofReal (C * (n : ℝ))
  x_umd_lower : ENNReal.ofReal (c * Real.sqrt (n : ℝ)) ≤ beta.{uΩ} 𝕜 2 (X 𝕜 n)
  x_umd_upper : beta.{uΩ} 𝕜 2 (X 𝕜 n) ≤ ENNReal.ofReal (C * Real.sqrt (n : ℝ))
  y_umd_lower : ENNReal.ofReal (c * (n : ℝ)) ≤ beta.{uΩ} 𝕜 2 (Y 𝕜 n)
  y_umd_upper : beta.{uΩ} 𝕜 2 (Y 𝕜 n) ≤ ENNReal.ofReal (C * (n : ℝ))
  y_hilbert_lower : ENNReal.ofReal (c * Real.sqrt (n : ℝ)) ≤ hbar 𝕜 2 (Y 𝕜 n)
  y_hilbert_upper : hbar 𝕜 2 (Y 𝕜 n) ≤ ENNReal.ofReal (C * Real.sqrt (n : ℝ))

end Paper

end HilbertUMD
