import HilbertUmdAllExponents.Statement
import HilbertUmdAllExponents.Line.Transfer
import HilbertUmdAllExponents.Dyadic.Separation

/-!
# Three descriptions of the spaces `X_n` and `Y_n`

The coordinates are indexed by the leaves of a tree, by the numbers `0, …, 2^n - 1`, or by the points
of the dyadic cube.  The norms agree.  The real spaces are contained isometrically in the complex
ones.
-/

open HilbertUMD Finset

namespace HilbertUmdAllExponents

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Recursions -/

theorem hilbertNorm_sq {n : ℕ} (x : Vec 𝕜 n) : hilbertNorm n x ^ 2 = ∑ i, ‖blockSum n x i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (dyadicMap n x)

theorem hilbertNorm_nonneg {n : ℕ} (x : Vec 𝕜 n) : 0 ≤ hilbertNorm n x := apply_nonneg _ _

theorem hilbertNorm_zero_sq (x : Vec 𝕜 0) : hilbertNorm 0 x ^ 2 = ‖total x‖ ^ 2 := by
  rw [hilbertNorm_sq]
  have e : total x = x 0 := Fintype.sum_unique _
  rw [e]
  exact Fintype.sum_unique _

theorem hilbertNorm_succ_sq {n : ℕ} (x : Vec 𝕜 (n + 1)) : hilbertNorm (n + 1) x ^ 2 =
    ‖total x‖ ^ 2 + (hilbertNorm n (left x) ^ 2 + hilbertNorm n (right x) ^ 2) := by
  rw [hilbertNorm_sq, hilbertNorm_sq, hilbertNorm_sq]
  exact (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) (Fintype.sum_unique _)
    (Fintype.sum_sum_type _))

theorem norm_comp_equiv {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (y : J → 𝕜) :
    ‖fun i => y (e i)‖ = ‖y‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm y (e i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
  have := norm_le_pi_norm (fun i => y (e i)) (e.symm j)
  simpa using this

/-- Change of the index set in the infimum norm. -/
theorem iInf_reindex {J : Type*} [Fintype J] {n : ℕ} (e : Leaf n ≃ J) (h : (J → 𝕜) → ℝ)
    (hh : ∀ x : J → 𝕜, h x = hilbertNorm n fun i => x (e i)) (x : J → 𝕜) :
    ⨅ u : J → 𝕜, (∑ i, ‖u i‖ + h (x - u)) = sumNorm n fun i => x (e i) := by
  rw [sumNorm_eq_iInf]
  refine Equiv.iInf_congr (e.symm.arrowCongr (Equiv.refl 𝕜)) fun u => ?_
  have e1 : (e.symm.arrowCongr (Equiv.refl 𝕜)) u = fun i => u (e i) := rfl
  rw [e1, hh]
  exact congrArg₂ (· + ·) (e.sum_comp fun j => ‖u j‖) rfl

/-! ### Numbers as coordinates -/

/-- The position of a leaf. -/
def leafPos : (n : ℕ) → Leaf n → ℕ
  | 0, _ => 0
  | n + 1, Sum.inl i => leafPos n i
  | n + 1, Sum.inr i => 2 ^ n + leafPos n i

theorem leafPos_lt : ∀ (n : ℕ) (i : Leaf n), leafPos n i < 2 ^ n
  | 0, _ => by simp [leafPos]
  | n + 1, Sum.inl i => by have := leafPos_lt n i; simp only [leafPos, pow_succ]; omega
  | n + 1, Sum.inr i => by have := leafPos_lt n i; simp only [leafPos, pow_succ]; omega

theorem leafPos_injective : ∀ n : ℕ, Function.Injective (leafPos n)
  | 0 => fun i j _ => Subsingleton.elim (α := Fin 1) i j
  | n + 1 => by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (leafPos_injective n h)
    · have := leafPos_lt n i; simp only [leafPos] at h; omega
    · have := leafPos_lt n j; simp only [leafPos] at h; omega
    · exact congrArg Sum.inr (leafPos_injective n (Nat.add_left_cancel h))

/-- The enumeration of the leaves. -/
noncomputable def leafFin (n : ℕ) : Leaf n ≃ Fin (2 ^ n) :=
  Equiv.ofBijective (fun i => ⟨leafPos n i, leafPos_lt n i⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => leafPos_injective n (congrArg Fin.val h), by rw [card_leaf, Fintype.card_fin]⟩)

/-- The vector on the leaves with the given coordinates. -/
noncomputable def finVec {n : ℕ} (x : Fin (2 ^ n) → 𝕜) : Vec 𝕜 n := fun i => x (leafFin n i)

theorem left_finVec {n : ℕ} (x : Fin (2 ^ (n + 1)) → 𝕜) : left (finVec x) = finVec (Line.leftHalf x) :=
  rfl

theorem right_finVec {n : ℕ} (x : Fin (2 ^ (n + 1)) → 𝕜) :
    right (finVec x) = finVec (Line.rightHalf x) := rfl

theorem total_finVec {n : ℕ} (x : Fin (2 ^ n) → 𝕜) : total (finVec x) = ∑ j, x j :=
  (leafFin n).sum_comp x

theorem hilbertNorm_finVec : ∀ {n : ℕ} (x : Fin (2 ^ n) → 𝕜), hilbertNorm n (finVec x) = Line.hNorm x := by
  have key : ∀ (n : ℕ) (x : Fin (2 ^ n) → 𝕜), hilbertNorm n (finVec x) ^ 2 = Line.hNorm x ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro x
      rw [hilbertNorm_zero_sq, total_finVec, Line.hNorm_sq]
      simp [Line.blockSum_zero]
    | succ n ih =>
      intro x
      rw [hilbertNorm_succ_sq, Line.hNorm_succ_sq, total_finVec, left_finVec, right_finVec, ih, ih]
  intro n x
  exact (sq_eq_sq₀ (hilbertNorm_nonneg _) (Line.hNorm_nonneg _)).1 (key n x)

theorem sumNorm_finVec {n : ℕ} (x : Fin (2 ^ n) → 𝕜) : sumNorm n (finVec x) = Line.eNorm x :=
  (iInf_reindex (leafFin n) Line.hNorm (fun x => (hilbertNorm_finVec x).symm) x).symm

theorem summation_left {n : ℕ} (x : Fin (2 ^ (n + 1)) → 𝕜) (i : Fin (2 ^ n))
    (h : (i : ℕ) < 2 ^ (n + 1)) :
    Line.summation 𝕜 (n + 1) x ⟨i, h⟩ = Line.summation 𝕜 n (Line.leftHalf x) i := by
  simp only [Line.summation, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Line.sum_halves]
  refine (congrArg₂ (· + ·) rfl (sum_eq_zero fun j _ => ?_)).trans (add_zero _)
  refine ite_eq_right fun h => ?_
  have h1 : 2 ^ n + (j : ℕ) ≤ (i : ℕ) := h
  have := i.2
  omega

theorem summation_right {n : ℕ} (x : Fin (2 ^ (n + 1)) → 𝕜) (i : Fin (2 ^ n))
    (h : 2 ^ n + (i : ℕ) < 2 ^ (n + 1)) : Line.summation 𝕜 (n + 1) x ⟨2 ^ n + i, h⟩ =
      ∑ j, Line.leftHalf x j + Line.summation 𝕜 n (Line.rightHalf x) i := by
  simp only [Line.summation, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Line.sum_halves]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    refine ite_eq_left ?_
    change (j : ℕ) ≤ 2 ^ n + (i : ℕ)
    have := j.2; omega
  · refine sum_congr rfl fun j _ => ?_
    refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    change 2 ^ n + (j : ℕ) ≤ 2 ^ n + (i : ℕ) ↔ (j : ℕ) ≤ (i : ℕ)
    omega

theorem dyadicMatrix_left {n : ℕ} (x : Fin (2 ^ (n + 1)) → 𝕜) (i : Fin (2 ^ n))
    (h : (i : ℕ) < 2 ^ (n + 1)) : Line.dyadicMatrix 𝕜 (n + 1) x ⟨i, h⟩ =
      Line.dyadicMatrix 𝕜 n (Line.leftHalf x) i + (-1) ^ (n + 1) * ∑ j, Line.rightHalf x j := by
  simp only [Line.dyadicMatrix, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Line.sum_halves, mul_sum]
  congr 1
  · exact sum_congr rfl fun j _ => by simp only; rw [Line.dyadicSign_ll i.2 j.2]; rfl
  · refine sum_congr rfl fun j _ => ?_
    simp only
    rw [Line.dyadicSign_lr _ i.2, RCLike.real_smul_eq_coe_mul]; push_cast; rfl

theorem dyadicMatrix_right {n : ℕ} (x : Fin (2 ^ (n + 1)) → 𝕜) (i : Fin (2 ^ n))
    (h : 2 ^ n + (i : ℕ) < 2 ^ (n + 1)) : Line.dyadicMatrix 𝕜 (n + 1) x ⟨2 ^ n + i, h⟩ =
      (-1) ^ (n + 1) * ∑ j, Line.leftHalf x j + Line.dyadicMatrix 𝕜 n (Line.rightHalf x) i := by
  simp only [Line.dyadicMatrix, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Line.sum_halves, mul_sum]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    simp only
    rw [Line.dyadicSign_rl _ j.2, RCLike.real_smul_eq_coe_mul]; push_cast; rfl
  · exact sum_congr rfl fun j _ => by simp only; rw [Line.dyadicSign_rr i.2 j.2]; rfl

theorem summation_finVec : ∀ (n : ℕ) (x : Fin (2 ^ n) → 𝕜) (i : Leaf n),
    summation n (finVec x) i = Line.summation 𝕜 n x (leafFin n i)
  | 0, x, i => by
    have hs : Subsingleton (Fin (2 ^ 0)) := by rw [pow_zero]; infer_instance
    simp only [Line.summation, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fintype.sum_subsingleton _ (leafFin 0 i), ite_eq_left le_rfl]; rfl
  | n + 1, x, Sum.inl i => by
    change summation n (left (finVec x)) i = _
    rw [left_finVec, summation_finVec n]
    exact (summation_left x (leafFin n i) _).symm
  | n + 1, x, Sum.inr i => by
    change total (left (finVec x)) + summation n (right (finVec x)) i = _
    rw [left_finVec, right_finVec, summation_finVec n, total_finVec]
    exact (summation_right x (leafFin n i) _).symm

theorem signedDyadic_finVec : ∀ (n : ℕ) (x : Fin (2 ^ n) → 𝕜) (i : Leaf n),
    signedDyadic n (finVec x) i = Line.dyadicMatrix 𝕜 n x (leafFin n i)
  | 0, x, i => by
    have hs : Subsingleton (Fin (2 ^ 0)) := by rw [pow_zero]; infer_instance
    simp only [Line.dyadicMatrix, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fintype.sum_subsingleton _ (leafFin 0 i)]
    simp only [Line.dyadicSign, one_smul]; rfl
  | n + 1, x, Sum.inl i => by
    change signedDyadic n (left (finVec x)) i + (-1) ^ (n + 1) * total (right (finVec x)) = _
    rw [left_finVec, right_finVec, signedDyadic_finVec n, total_finVec]
    exact (dyadicMatrix_left x (leafFin n i) _).symm
  | n + 1, x, Sum.inr i => by
    change (-1) ^ (n + 1) * total (left (finVec x)) + signedDyadic n (right (finVec x)) i = _
    rw [left_finVec, right_finVec, signedDyadic_finVec n, total_finVec]
    exact (dyadicMatrix_right x (leafFin n i) _).symm

section LineSpaces

variable {n : ℕ} {T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n}
  {T' : (Fin (2 ^ n) → 𝕜) →ₗ[𝕜] (Fin (2 ^ n) → 𝕜)}

/-- The identification of the coordinates `0, …, 2^n - 1` with the leaves. -/
noncomputable def finToLeaf (T' : (Fin (2 ^ n) → 𝕜) →ₗ[𝕜] (Fin (2 ^ n) → 𝕜))
    (T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n) : Line.GraphSpace T' →+ GraphSpace T where
  toFun x := finVec (Line.coords x)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The inverse identification. -/
noncomputable def leafToFin (T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n)
    (T' : (Fin (2 ^ n) → 𝕜) →ₗ[𝕜] (Fin (2 ^ n) → 𝕜)) : GraphSpace T →+ Line.GraphSpace T' where
  toFun x := (fun j => (show Vec 𝕜 n from x) ((leafFin n).symm j) : Fin (2 ^ n) → 𝕜)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem norm_finToLeaf (h : ∀ x i, T (finVec x) i = T' x (leafFin n i)) (x : Line.GraphSpace T') :
    ‖finToLeaf T' T x‖ = ‖x‖ := by
  change max ‖T (finVec (Line.coords x))‖ (sumNorm n (finVec (Line.coords x))) =
    max ‖T' (Line.coords x)‖ (Line.eNorm (Line.coords x))
  rw [sumNorm_finVec, show T (finVec (Line.coords x)) = fun i => T' (Line.coords x) (leafFin n i) from
    funext (h _), norm_comp_equiv]

theorem finToLeaf_leafToFin (x : GraphSpace T) : finToLeaf T' T (leafToFin T T' x) = x :=
  funext fun i => by
    change (x : Vec 𝕜 n) ((leafFin n).symm (leafFin n i)) = (x : Vec 𝕜 n) i
    rw [Equiv.symm_apply_apply]

theorem norm_leafToFin (h : ∀ x i, T (finVec x) i = T' x (leafFin n i)) (x : GraphSpace T) :
    ‖leafToFin T T' x‖ = ‖x‖ := by
  rw [← norm_finToLeaf h, finToLeaf_leafToFin]

end LineSpaces

/-! ### Points of the cube as coordinates -/

/-- The point of the cube which belongs to a leaf. -/
def cubeOf : (n : ℕ) → Leaf n → Dyadic.Cube n
  | 0, _ => fun i => i.elim0
  | n + 1, Sum.inl i => Fin.cons false (cubeOf n i)
  | n + 1, Sum.inr i => Fin.cons true (cubeOf n i)

theorem cubeOf_injective : ∀ n : ℕ, Function.Injective (cubeOf n)
  | 0 => fun i j _ => Subsingleton.elim (α := Fin 1) i j
  | n + 1 => by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (cubeOf_injective n (Fin.cons_injective2 h).2)
    · exact absurd (Fin.cons_injective2 h).1 (by simp)
    · exact absurd (Fin.cons_injective2 h).1 (by simp)
    · exact congrArg Sum.inr (cubeOf_injective n (Fin.cons_injective2 h).2)

/-- The leaves are in bijection with the points of the cube. -/
noncomputable def leafCube (n : ℕ) : Leaf n ≃ Dyadic.Cube n :=
  Equiv.ofBijective (cubeOf n) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨cubeOf_injective n, by rw [card_leaf]; simp⟩)

/-- The vector on the leaves with the given coordinates. -/
noncomputable def cubeVec {n : ℕ} (x : Dyadic.Cube n → 𝕜) : Vec 𝕜 n := fun i => x (leafCube n i)

theorem left_cubeVec {n : ℕ} (x : Dyadic.Cube (n + 1) → 𝕜) :
    left (cubeVec x) = cubeVec fun j => x (Fin.cons false j) := rfl

theorem right_cubeVec {n : ℕ} (x : Dyadic.Cube (n + 1) → 𝕜) :
    right (cubeVec x) = cubeVec fun j => x (Fin.cons true j) := rfl

theorem total_cubeVec {n : ℕ} (x : Dyadic.Cube n → 𝕜) : total (cubeVec x) = ∑ j, x j :=
  (leafCube n).sum_comp x

theorem hilbertNorm_cubeVec {n : ℕ} (x : Dyadic.Cube n → ℂ) :
    hilbertNorm n (cubeVec x) = Dyadic.hNorm x := by
  have key : ∀ (n : ℕ) (x : Dyadic.Cube n → ℂ), hilbertNorm n (cubeVec x) ^ 2 = Dyadic.hSq x := by
    intro n
    induction n with
    | zero => intro x; rw [hilbertNorm_zero_sq, total_cubeVec]; rfl
    | succ n ih =>
      intro x
      rw [hilbertNorm_succ_sq, total_cubeVec, left_cubeVec, right_cubeVec, ih, ih, Dyadic.hSq]; ring
  rw [← sq_eq_sq₀ (hilbertNorm_nonneg _) (Dyadic.hNorm_nonneg _), key, Dyadic.hNorm_sq]

theorem sumNorm_cubeVec {n : ℕ} (x : Dyadic.Cube n → ℂ) : sumNorm n (cubeVec x) = Dyadic.eSum x := by
  rw [Dyadic.eSum, sInf_range]
  exact (iInf_reindex (leafCube n) Dyadic.hNorm (fun x => (hilbertNorm_cubeVec x).symm) x).symm

theorem summation_cubeVec : ∀ (n : ℕ) (x : Dyadic.Cube n → ℂ) (i : Leaf n),
    summation n (cubeVec x) i = Dyadic.sOp x (leafCube n i)
  | 0, x, i => by
    simp only [Dyadic.sOp, Dyadic.leafNum, le_refl, ite_true]
    rw [Fintype.sum_subsingleton _ (leafCube 0 i)]; rfl
  | n + 1, x, Sum.inl i => by
    change summation n (left (cubeVec x)) i = _
    rw [left_cubeVec, summation_cubeVec n]
    exact (Dyadic.sOp_cons_false x (leafCube n i)).symm
  | n + 1, x, Sum.inr i => by
    change total (left (cubeVec x)) + summation n (right (cubeVec x)) i = _
    rw [left_cubeVec, right_cubeVec, summation_cubeVec n, total_cubeVec, add_comm]
    exact (Dyadic.sOp_cons_true x (leafCube n i)).symm

theorem signedDyadic_cubeVec : ∀ (n : ℕ) (x : Dyadic.Cube n → ℂ) (i : Leaf n),
    signedDyadic n (cubeVec x) i = Dyadic.dOp x (leafCube n i)
  | 0, _, _ => rfl
  | n + 1, x, Sum.inl i => by
    change signedDyadic n (left (cubeVec x)) i + (-1) ^ (n + 1) * total (right (cubeVec x)) = _
    rw [left_cubeVec, right_cubeVec, signedDyadic_cubeVec n, total_cubeVec]
    exact (Dyadic.dOp_cons x false (leafCube n i)).symm
  | n + 1, x, Sum.inr i => by
    change (-1) ^ (n + 1) * total (left (cubeVec x)) + signedDyadic n (right (cubeVec x)) i = _
    rw [left_cubeVec, right_cubeVec, signedDyadic_cubeVec n, total_cubeVec, add_comm]
    exact (Dyadic.dOp_cons x true (leafCube n i)).symm

/-- The coordinates on the cube of an element of a graph space. -/
noncomputable def leafToCube {n : ℕ} (T : Vec ℂ n →ₗ[ℂ] Vec ℂ n) :
    GraphSpace T →ₗ[ℂ] (Dyadic.Cube n → ℂ) where
  toFun x := fun j => (show Vec ℂ n from x) ((leafCube n).symm j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The element of a graph space with the given coordinates on the cube. -/
noncomputable def cubeToLeaf {n : ℕ} (T : Vec ℂ n →ₗ[ℂ] Vec ℂ n) :
    (Dyadic.Cube n → ℂ) →ₗ[ℂ] GraphSpace T where
  toFun x := cubeVec x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cubeToLeaf_leafToCube {n : ℕ} (T : Vec ℂ n →ₗ[ℂ] Vec ℂ n) (x : GraphSpace T) :
    cubeToLeaf T (leafToCube T x) = x :=
  funext fun i => congrArg (show Vec ℂ n from x) ((leafCube n).symm_apply_apply i)

theorem norm_cubeToLeaf_X {n : ℕ} (x : Dyadic.Cube n → ℂ) :
    ‖cubeToLeaf (summationLinear n) x‖ = Dyadic.xNorm x := by
  change max ‖summation n (cubeVec x)‖ (sumNorm n (cubeVec x)) = max ‖Dyadic.sOp x‖ (Dyadic.eSum x)
  rw [sumNorm_cubeVec, show summation n (cubeVec x) = fun i => Dyadic.sOp x (leafCube n i) from
    funext (summation_cubeVec n x), norm_comp_equiv]

theorem norm_cubeToLeaf_Y {n : ℕ} (x : Dyadic.Cube n → ℂ) :
    ‖cubeToLeaf (signedDyadicLinear n) x‖ = Dyadic.yNorm x := by
  change max ‖signedDyadic n (cubeVec x)‖ (sumNorm n (cubeVec x)) = max ‖Dyadic.dOp x‖ (Dyadic.eSum x)
  rw [sumNorm_cubeVec, show signedDyadic n (cubeVec x) = fun i => Dyadic.dOp x (leafCube n i) from
    funext (signedDyadic_cubeVec n x), norm_comp_equiv]

/-! ### Real vectors in the complex spaces -/

/-- The complex vector with the same coordinates. -/
def complexVec {n : ℕ} (x : Vec ℝ n) : Vec ℂ n := fun i => (x i : ℂ)

/-- The vector of the real parts. -/
def realPart {n : ℕ} (z : Vec ℂ n) : Vec ℝ n := fun i => (z i).re

theorem total_complexVec {n : ℕ} (x : Vec ℝ n) : total (complexVec x) = ((total x : ℝ) : ℂ) :=
  (Complex.ofReal_sum _ _).symm

theorem total_realPart {n : ℕ} (z : Vec ℂ n) : total (realPart z) = (total z).re :=
  (Complex.re_sum _ _).symm

theorem blockSum_complexVec : ∀ (n : ℕ) (x : Vec ℝ n) (i : Node n),
    blockSum n (complexVec x) i = ((blockSum n x i : ℝ) : ℂ)
  | 0, _, _ => rfl
  | _ + 1, x, Sum.inl _ => total_complexVec x
  | n + 1, x, Sum.inr (Sum.inl i) => blockSum_complexVec n (left x) i
  | n + 1, x, Sum.inr (Sum.inr i) => blockSum_complexVec n (right x) i

theorem blockSum_realPart : ∀ (n : ℕ) (z : Vec ℂ n) (i : Node n),
    blockSum n (realPart z) i = (blockSum n z i).re
  | 0, _, _ => rfl
  | _ + 1, z, Sum.inl _ => total_realPart z
  | n + 1, z, Sum.inr (Sum.inl i) => blockSum_realPart n (left z) i
  | n + 1, z, Sum.inr (Sum.inr i) => blockSum_realPart n (right z) i

theorem hilbertNorm_complexVec {n : ℕ} (x : Vec ℝ n) :
    hilbertNorm n (complexVec x) = hilbertNorm n x := by
  rw [← sq_eq_sq₀ (hilbertNorm_nonneg _) (hilbertNorm_nonneg _), hilbertNorm_sq, hilbertNorm_sq]
  exact sum_congr rfl fun i _ => by rw [blockSum_complexVec, Complex.norm_real]

theorem hilbertNorm_realPart_le {n : ℕ} (z : Vec ℂ n) :
    hilbertNorm n (realPart z) ≤ hilbertNorm n z := by
  rw [← sq_le_sq₀ (hilbertNorm_nonneg _) (hilbertNorm_nonneg _), hilbertNorm_sq, hilbertNorm_sq]
  refine sum_le_sum fun i _ => ?_
  rw [blockSum_realPart]
  exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) 2

theorem sumNorm_complexVec {n : ℕ} (x : Vec ℝ n) : sumNorm n (complexVec x) = sumNorm n x := by
  have hb : ∀ {𝕜 : Type} [RCLike 𝕜] (y : Vec 𝕜 n), BddBelow (Set.range fun u : Vec 𝕜 n =>
      l1Norm n u + hilbertNorm n (y - u)) := fun y =>
    ⟨0, by rintro _ ⟨u, rfl⟩; exact add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)⟩
  rw [sumNorm_eq_iInf, sumNorm_eq_iInf]
  refine le_antisymm (le_ciInf fun u => (ciInf_le (hb _) (complexVec u)).trans (le_of_eq ?_))
    (le_ciInf fun u => (ciInf_le (hb _) (realPart u)).trans ?_)
  · have e : complexVec x - complexVec u = complexVec (x - u) :=
      funext fun i => (Complex.ofReal_sub _ _).symm
    rw [e, hilbertNorm_complexVec]
    refine congrArg (· + _) ?_
    exact sum_congr rfl fun i _ => Complex.norm_real _
  · refine add_le_add (sum_le_sum fun i _ => Complex.abs_re_le_norm (u i)) ?_
    have e : x - realPart u = realPart (complexVec x - u) := rfl
    rw [e]; exact hilbertNorm_realPart_le _

theorem summation_complexVec : ∀ (n : ℕ) (x : Vec ℝ n) (i : Leaf n),
    summation n (complexVec x) i = ((summation n x i : ℝ) : ℂ)
  | 0, _, _ => rfl
  | n + 1, x, Sum.inl i => summation_complexVec n (left x) i
  | n + 1, x, Sum.inr i => by
    have h1 := summation_complexVec n (right x) i
    have h2 := total_complexVec (left x)
    change total (complexVec (left x)) + summation n (complexVec (right x)) i =
      ((total (left x) + summation n (right x) i : ℝ) : ℂ)
    rw [h1, h2]; push_cast; rfl

theorem signedDyadic_complexVec : ∀ (n : ℕ) (x : Vec ℝ n) (i : Leaf n),
    signedDyadic n (complexVec x) i = ((signedDyadic n x i : ℝ) : ℂ)
  | 0, _, _ => rfl
  | n + 1, x, Sum.inl i => by
    have h1 := signedDyadic_complexVec n (left x) i
    have h2 := total_complexVec (right x)
    change signedDyadic n (complexVec (left x)) i + (-1) ^ (n + 1) * total (complexVec (right x)) =
      ((signedDyadic n (left x) i + (-1) ^ (n + 1) * total (right x) : ℝ) : ℂ)
    rw [h1, h2]; push_cast; rfl
  | n + 1, x, Sum.inr i => by
    have h1 := signedDyadic_complexVec n (right x) i
    have h2 := total_complexVec (left x)
    change (-1) ^ (n + 1) * total (complexVec (left x)) + signedDyadic n (complexVec (right x)) i =
      (((-1) ^ (n + 1) * total (left x) + signedDyadic n (right x) i : ℝ) : ℂ)
    rw [h1, h2]; push_cast; rfl

/-- The inclusion of a real graph space into the complex one. -/
def complexify {n : ℕ} (T : Vec ℝ n →ₗ[ℝ] Vec ℝ n) (T' : Vec ℂ n →ₗ[ℂ] Vec ℂ n) :
    GraphSpace T →ₗ[ℝ] GraphSpace T' where
  toFun x := complexVec x
  map_add' x y := funext fun i => Complex.ofReal_add _ _
  map_smul' c x := funext fun i => Complex.ofReal_mul _ _

theorem max_norm_complexVec {n : ℕ} {T : Vec ℝ n →ₗ[ℝ] Vec ℝ n} {T' : Vec ℂ n →ₗ[ℂ] Vec ℂ n}
    (h : ∀ x i, T' (complexVec x) i = (T x i : ℂ)) (y : Vec ℝ n) :
    max ‖T' (complexVec y)‖ (sumNorm n (complexVec y)) = max ‖T y‖ (sumNorm n y) := by
  have e : ∀ i, ‖T' (complexVec y) i‖ = ‖T y i‖ := fun i => by rw [h, Complex.norm_real]
  refine congrArg₂ max ?_ (sumNorm_complexVec y)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  · rw [e]; exact norm_le_pi_norm (T y) i
  · rw [← e]; exact norm_le_pi_norm (T' (complexVec y)) i

/-- The inclusion is isometric. -/
theorem norm_complexify {n : ℕ} {T : Vec ℝ n →ₗ[ℝ] Vec ℝ n} {T' : Vec ℂ n →ₗ[ℂ] Vec ℂ n}
    (h : ∀ x i, T' (complexVec x) i = (T x i : ℂ)) (x : GraphSpace T) : ‖complexify T T' x‖ = ‖x‖ :=
  max_norm_complexVec h x

end HilbertUmdAllExponents
