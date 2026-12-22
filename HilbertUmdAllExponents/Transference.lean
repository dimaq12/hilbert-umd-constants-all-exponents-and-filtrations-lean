import HilbertUmdAllExponents.Filtration
import HilbertUmdAllExponents.Models
import HilbertUmdAllExponents.Dyadic.RowEnergy

/-!
# The unconditionality constants of `X_n` and `Y_n`

The dyadic estimates are transferred between the different descriptions of the spaces, and between
the real and the complex spaces, for all exponents `1 < p < ∞`.
-/

set_option linter.unusedSectionVars false

open Finset HilbertUMD
open HilbertUmdAllExponents.Dyadic
open scoped ENNReal NNReal

namespace HilbertUmdAllExponents

universe u

/-! ### General facts on dyadic estimates -/

section General

variable {p C : ℝ} {𝕜 𝕜' E F : Type*} [RCLike 𝕜] [RCLike 𝕜']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜' F]

theorem trans_intertwine (ι : E →ₗ[ℝ] F) (φ : 𝕜 → 𝕜') (h : ∀ a x, ι (a • x) = φ a • ι x) {n : ℕ}
    (ε : ℕ → 𝕜) (f : Cube n → E) (ω : Cube n) :
    trans (fun k => φ (ε k)) (fun η => ι (f η)) ω = ι (trans ε f ω) := by
  simp only [Dyadic.trans, condAvg_map, map_sum, h, map_sub]

/-- Estimates are inherited by isometrically embedded spaces, also if the field of scalars is
extended. -/
theorem DyadicBound.of_embedding (h : DyadicBound p 𝕜' F C) (ι : E →ₗ[ℝ] F) (φ : 𝕜 → 𝕜')
    (hφ : ∀ a, ‖φ a‖ = ‖a‖) (hι : ∀ a x, ι (a • x) = φ a • ι x) (hn : ∀ x, ‖ι x‖ = ‖x‖) :
    DyadicBound p 𝕜 E C := by
  intro n ε hε f
  have h1 := h n (fun k => φ (ε k)) (fun k => by rw [hφ, hε]) fun η => ι (f η)
  simp only [trans_intertwine ι φ hι, avg_map, ← map_sub, hn] at h1
  exact h1

/-- The estimate for transforms which act also on the initial term. -/
theorem DyadicBound.full (h : DyadicBound p 𝕜 E C) {n : ℕ} {c : 𝕜} (hc : ‖c‖ = 1) {ε : ℕ → 𝕜}
    (hε : ∀ k, ‖ε k‖ = 1) (f : Cube n → E) :
    avg (fun ω => ‖c • avg f + trans ε f ω‖ ^ p) ≤ C ^ p * avg fun ω => ‖f ω‖ ^ p := by
  set F : Cube (n + 1) → E := fun ω => if ω 0 then f (Fin.tail ω) else -f (Fin.tail ω) with hF
  have F1 : ∀ ω : Cube n, F (Fin.cons true ω) = f ω := fun ω => by simp [hF]
  have F2 : ∀ ω : Cube n, F (Fin.cons false ω) = -f ω := fun ω => by simp [hF]
  have an : avg (fun ω => -f ω) = -avg f := avg_map (-(LinearMap.id : E →ₗ[ℝ] E)) f
  have a0 : avg F = 0 := by
    rw [avg_succ]; simp only [F1, F2, an]; simp
  have tn : ∀ ω, trans ε (fun η => -f η) ω = -trans ε f ω := fun ω => by
    have := trans_smul ε (-1) f ω
    simpa only [neg_one_smul] using this
  set δ : ℕ → 𝕜 := fun k => Nat.casesOn k c ε with hδ
  have h1 := h (n + 1) δ (fun k => by cases k <;> simp [hδ, hc, hε]) F
  have T1 : ∀ ω : Cube n, trans δ F (Fin.cons true ω) = c • avg f + trans ε f ω := fun ω => by
    rw [trans_cons, a0, sub_zero]; simp only [F1]; rfl
  have T2 : ∀ ω : Cube n, trans δ F (Fin.cons false ω) = -(c • avg f + trans ε f ω) := fun ω => by
    rw [trans_cons, a0, sub_zero]; simp only [F2]
    change c • avg (fun η => -f η) + trans ε (fun η => -f η) ω = _
    rw [an, tn, smul_neg, neg_add]
  rw [a0, avg_succ, avg_succ (fun ω => ‖F ω - 0‖ ^ p)] at h1
  simp only [T1, T2, F1, F2, norm_neg, sub_zero, smul_eq_mul] at h1
  linarith

theorem DyadicBound.one_le [Nontrivial E] (hp : 0 < p) (hC : 0 ≤ C) (h : DyadicBound p 𝕜 E C) :
    1 ≤ C := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h1 := h.full (n := 0) (c := 1) norm_one (ε := fun _ => 1) (fun _ => norm_one) fun _ => v
  have e : ∀ ω : Cube 0, trans (fun _ => (1 : 𝕜)) (fun _ : Cube 0 => v) ω = 0 := fun ω => by simp [Dyadic.trans]
  simp only [e, add_zero, one_smul] at h1
  simp only [avg_const] at h1
  have h2 : 0 < ‖v‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.2 hv) p
  have h3 : 1 ≤ C ^ p := le_of_mul_le_mul_right (by linarith) h2
  by_contra h4
  exact absurd h3 (not_le.2 (Real.rpow_lt_one hC (not_le.1 h4) hp))

theorem DyadicBound.mono {C' : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) (hCC : C ≤ C') (h : DyadicBound p 𝕜 E C) :
    DyadicBound p 𝕜 E C' := fun n ε hε f =>
  (h n ε hε f).trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hC hCC hp)
    (avg_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _))

end General

/-- The estimate in `L^p` which follows from an estimate in `L²`. -/
theorem dyadicBound_of_transL2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {A : ℝ}
    (hA : 0 ≤ A) (h : TransL2 (normSeminorm ℂ E) A) {p : ℝ} (hp : 1 < p) :
    DyadicBound p ℂ E (cExt p * A) := by
  intro n ε hε f
  have hp0 : 0 < p := by linarith
  have h1 := trans_Lp (normSeminorm ℂ E) hA h hp (fun k => (hε k).le) fun ω => f ω - avg f
  have e : ∀ ω, trans ε (fun η => f η - avg f) ω = trans ε f ω := fun ω => by
    have hc : ∀ k, condAvg k (fun η => f η - avg f) ω = condAvg k f ω - avg f := fun k => by
      simp only [condAvg]; rw [avg_vsub, avg_const]
    simp only [Dyadic.trans, hc, sub_sub_sub_cancel_right]
  simp only [e, coe_normSeminorm] at h1
  have a0 : 0 ≤ avg fun ω => ‖trans ε f ω‖ ^ p := avg_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
  have b0 : 0 ≤ avg fun ω => ‖f ω - avg f‖ ^ p := avg_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg a0 _) h1 hp0.le
  rwa [Real.mul_rpow (mul_nonneg (cExt_nonneg hp) hA) (Real.rpow_nonneg b0 _), ← Real.rpow_mul a0,
    ← Real.rpow_mul b0, one_div_mul_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at h2

/-! ### Upper bounds -/

theorem norm_eq_xNorm {n : ℕ} (x : XSpace ℂ n) : ‖x‖ = xNorm (leafToCube (summationLinear n) x) := by
  rw [← norm_cubeToLeaf_X, cubeToLeaf_leafToCube]

theorem transL2_X (n : ℕ) : TransL2 (normSeminorm ℂ (XSpace ℂ n)) (39 * Real.sqrt (n + 1)) := by
  intro m lam hl f
  have h := xNorm_transL2 n m lam hl fun ω => leafToCube (summationLinear n) (f ω)
  have e : ∀ ω, trans lam (fun η => leafToCube (summationLinear n) (f η)) ω =
      leafToCube (summationLinear n) (trans lam f ω) := fun ω =>
    trans_intertwine ((leafToCube (summationLinear n)).restrictScalars ℝ) (fun a : ℂ => a)
      (fun a x => map_smul (leafToCube (summationLinear n)) a x) lam f ω
  simp only [e] at h
  simp only [coe_normSeminorm, norm_eq_xNorm]
  exact h

theorem norm_graph_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n}
    {T' : (Fin (2 ^ n) → 𝕜) →ₗ[𝕜] (Fin (2 ^ n) → 𝕜)} (h : ∀ x i, T (finVec x) i = T' x (leafFin n i))
    (hT : Line.BoundedOnH T') (x : GraphSpace T) :
    ‖x‖ ≤ Real.sqrt (n + 1) * hilbertNorm n (show Vec 𝕜 n from x) ∧
      hilbertNorm n (show Vec 𝕜 n from x) ≤ Real.sqrt (n + 1) * ‖x‖ := by
  have e : (show Vec 𝕜 n from x) = finVec (Line.coords (leafToFin T T' x)) :=
    (finToLeaf_leafToFin (T' := T') x).symm
  have e1 : ‖x‖ = ‖leafToFin T T' x‖ := (norm_leafToFin h x).symm
  have e2 : hilbertNorm n (show Vec 𝕜 n from x) = Line.hNorm (Line.coords (leafToFin T T' x)) :=
    (congrArg (fun y : Vec 𝕜 n => hilbertNorm n y) e).trans
      (hilbertNorm_finVec (Line.coords (leafToFin T T' x)))
  rw [e1, e2]
  exact ⟨Line.graph_le_hNorm hT _, Line.hNorm_le_graph _⟩

/-- The estimate with constant `n + 1` for every space with a graph norm in between. -/
theorem transL2_graph {n : ℕ} {T : Vec ℂ n →ₗ[ℂ] Vec ℂ n}
    {T' : (Fin (2 ^ n) → ℂ) →ₗ[ℂ] (Fin (2 ^ n) → ℂ)} (h : ∀ x i, T (finVec x) i = T' x (leafFin n i))
    (hT : Line.BoundedOnH T') : TransL2 (normSeminorm ℂ (GraphSpace T)) (n + 1) := by
  intro m lam hl f
  have hs : Real.sqrt ((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  set L : GraphSpace T →ₗ[ℂ] EuclideanSpace ℂ (Node n) := dyadicMap n with hL
  have b1 : ∀ x : GraphSpace T, ‖x‖ ^ 2 ≤ (n + 1) * ‖L x‖ ^ 2 := fun x => by
    have := pow_le_pow_left₀ (norm_nonneg x)
      (show ‖x‖ ≤ Real.sqrt (n + 1) * ‖L x‖ from (norm_graph_le h hT x).1) 2
    rwa [mul_pow, hs] at this
  have b2 : ∀ x : GraphSpace T, ‖L x‖ ^ 2 ≤ (n + 1) * ‖x‖ ^ 2 := fun x => by
    have := pow_le_pow_left₀ (norm_nonneg (L x))
      (show ‖L x‖ ≤ Real.sqrt (n + 1) * ‖x‖ from (norm_graph_le h hT x).2) 2
    rwa [mul_pow, hs] at this
  have e : ∀ ω, trans lam (fun η => L (f η)) ω = L (trans lam f ω) := fun ω =>
    trans_intertwine (L.restrictScalars ℝ) (fun a : ℂ => a) (fun a x => map_smul L a x) lam f ω
  have h1 := avg_sq_norm_trans_le hl fun ω => L (f ω)
  simp only [e] at h1
  have h2 := avg_mono fun ω => b1 (trans lam f ω)
  have h3 := avg_mono fun ω => b2 (f ω)
  rw [avg_const_mul] at h2 h3
  have h4 := sq_nonneg ‖avg fun ω => L (f ω)‖
  have hn : (0 : ℝ) ≤ n + 1 := by positivity
  simp only [coe_normSeminorm]
  calc _ ≤ _ := h2
    _ ≤ (n + 1) * ((n + 1) * avg fun ω => ‖f ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hn
    _ = _ := by ring

theorem cExt_two : cExt 2 = 1 := by
  rw [cExt, ite_eq_right (lt_irrefl _), ite_eq_left rfl]

/-- The inclusion of the real spaces into the complex ones transfers estimates. -/
theorem DyadicBound.real_of_complex {n : ℕ} {T : Vec ℝ n →ₗ[ℝ] Vec ℝ n} {T' : Vec ℂ n →ₗ[ℂ] Vec ℂ n}
    (hT : ∀ x i, T' (complexVec x) i = (T x i : ℂ)) {p C : ℝ}
    (h : DyadicBound p ℂ (GraphSpace T') C) : DyadicBound p ℝ (GraphSpace T) C :=
  h.of_embedding (complexify T T') (fun a => (a : ℂ)) (fun a => Complex.norm_real a)
    (fun a x => funext fun _ => Complex.ofReal_mul _ _) (norm_complexify hT)

theorem dyadicBound_X_complex {p : ℝ} (hp : 1 < p) (n : ℕ) :
    DyadicBound p ℂ (XSpace ℂ n) (cExt p * (39 * Real.sqrt (n + 1))) :=
  dyadicBound_of_transL2 (by positivity) (transL2_X n) hp

theorem dyadicBound_Y_complex {p : ℝ} (hp : 1 < p) (n : ℕ) :
    DyadicBound p ℂ (YSpace ℂ n) (cExt p * (n + 1)) :=
  dyadicBound_of_transL2 (by positivity)
    (transL2_graph (signedDyadic_finVec n) (Line.dyadicMatrix_bounded n)) hp

/-! ### Lower bounds -/

/-- The unit vectors as elements of a real graph space. -/
noncomputable def unitVec {n : ℕ} (T : Vec ℝ n →ₗ[ℝ] Vec ℝ n) (ω : Cube n) : GraphSpace T :=
  (fun i => if leafCube n i = ω then 1 else 0 : Vec ℝ n)

/-- The signs of the test martingale. -/
noncomputable def realSign (n k : ℕ) : ℝ := (-1) ^ (n - 1 - k)

theorem norm_test {n : ℕ} {T : Vec ℝ n →ₗ[ℝ] Vec ℝ n} {T' : Vec ℂ n →ₗ[ℂ] Vec ℂ n}
    (hT : ∀ x i, T' (complexVec x) i = (T x i : ℂ)) (ω : Cube n) :
    ‖unitVec T ω‖ = ‖cubeToLeaf T' (leafVec ω)‖ ∧
    ‖(-1 : ℝ) ^ n • avg (unitVec T) + trans (realSign n) (unitVec T) ω‖ =
      ‖cubeToLeaf T' (transFull ((-1) ^ n) (altSign n) leafVec ω)‖ := by
  have e : ∀ η, complexify T T' (unitVec T η) = cubeToLeaf T' (leafVec η) := fun η =>
    funext fun i => by
      change (((if leafCube n i = η then 1 else 0 : ℝ)) : ℂ) = leafVec η (leafCube n i)
      unfold leafVec; split_ifs <;> simp
  refine ⟨by rw [← norm_complexify hT, e], ?_⟩
  rw [← norm_complexify hT]
  congr 1
  have h1 : complexify T T' (avg (unitVec T)) = cubeToLeaf T' (avg leafVec) := by
    rw [← avg_map (complexify T T')]
    simp only [e]
    exact avg_map ((cubeToLeaf T').restrictScalars ℝ) leafVec
  have h2 : complexify T T' (trans (realSign n) (unitVec T) ω) =
      cubeToLeaf T' (trans (altSign n) leafVec ω) := by
    rw [← trans_intertwine (complexify T T') (fun a : ℝ => (a : ℂ))
      (fun a x => funext fun _ => Complex.ofReal_mul _ _)]
    simp only [e]
    have h3 : (fun k => ((realSign n k : ℝ) : ℂ)) = altSign n := by
      funext k; simp [realSign, altSign]
    rw [h3]
    exact trans_intertwine ((cubeToLeaf T').restrictScalars ℝ) (fun a : ℂ => a)
      (fun a x => map_smul (cubeToLeaf T') a x) (altSign n) leafVec ω
  rw [map_add, map_smul, h1, h2, transFull, map_add, map_smul]
  congr 1
  rw [← Complex.coe_smul]; push_cast; rfl

theorem norm_realSign (n k : ℕ) : ‖realSign n k‖ = 1 := by simp [realSign]

theorem lower_of_test {n : ℕ} {T : Vec ℝ n →ₗ[ℝ] Vec ℝ n} {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (h : DyadicBound p ℝ (GraphSpace T) C) (h1 : ∀ ω, ‖unitVec T ω‖ ≤ 1) :
    avg (fun ω => ‖(-1 : ℝ) ^ n • avg (unitVec T) + trans (realSign n) (unitVec T) ω‖ ^ p) ≤ C ^ p := by
  refine (h.full (by simp) (norm_realSign n) (unitVec T)).trans ?_
  have := avg_mono fun ω => Real.rpow_le_one (norm_nonneg _) (h1 ω) hp.le
  rw [avg_const] at this
  exact mul_le_of_le_one_right (Real.rpow_nonneg hC p) this

theorem lower_Y {n : ℕ} {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (h : DyadicBound p ℝ (YSpace ℝ n) C) :
    2 * (n : ℝ) / 3 ≤ C := by
  have t := norm_test (T := signedDyadicLinear n) (T' := signedDyadicLinear n)
    (signedDyadic_complexVec n)
  have h1 := lower_of_test hp hC h fun ω => by
    rw [(t ω).1, norm_cubeToLeaf_Y]; exact yNorm_leafVec_le ω
  have h0 : (0 : ℝ) ≤ 2 * n / 3 := by positivity
  have h2 : (2 * (n : ℝ) / 3) ^ p ≤ C ^ p := by
    refine le_trans ?_ h1
    have := avg_mono fun ω : Cube n => Real.rpow_le_rpow h0 (yNorm_transFull_ge ω) hp.le
    rw [avg_const] at this
    refine this.trans (le_of_eq ?_)
    congr 1; funext ω
    rw [(t ω).2, norm_cubeToLeaf_Y]
  exact (Real.rpow_le_rpow_iff h0 hC hp).1 h2

instance nontrivial_graphSpace {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (T : Vec 𝕜 n →ₗ[𝕜] Vec 𝕜 n) :
    Nontrivial (GraphSpace T) := by
  have : Nonempty (Leaf n) := ⟨(leafFin n).symm ⟨0, Nat.two_pow_pos n⟩⟩
  exact inferInstanceAs (Nontrivial (Leaf n → 𝕜))

/-- The moments of the test martingale are controlled by the constant of `X_n`. -/
theorem moment_le {n : ℕ} {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (h : DyadicBound p ℝ (XSpace ℝ n) C) :
    avg (fun ω : Cube n => |rowValue ω| ^ p) ≤ C ^ p := by
  have t := norm_test (T := summationLinear n) (T' := summationLinear n) (summation_complexVec n)
  have h1 := lower_of_test hp hC h fun ω => by
    rw [(t ω).1, norm_cubeToLeaf_X]; exact xNorm_leafVec_le ω
  refine le_trans (avg_mono fun ω => ?_) h1
  rw [(t ω).2, norm_cubeToLeaf_X]
  exact Real.rpow_le_rpow (abs_nonneg _) (abs_rowValue_le ω) hp.le

theorem lower_X_two {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (h : DyadicBound 2 ℝ (XSpace ℝ n) C) :
    Real.sqrt n / 6 ≤ C := by
  rw [div_le_iff₀ (by norm_num)]
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  by_cases hn : n < 25
  · have h1 := h.one_le two_pos hC
    have h2 : (n : ℝ) ≤ 25 := by exact_mod_cast hn.le
    nlinarith
  · have h1 := moment_le two_pos hC h
    simp only [Real.rpow_two, sq_abs] at h1
    have h2 := rowValue_sq_ge n (not_lt.1 hn)
    nlinarith

end HilbertUmdAllExponents
