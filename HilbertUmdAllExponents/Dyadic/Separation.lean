import HilbertUmdAllExponents.Dyadic.Extrapolation

/-!
# Separation in `L^p`

For every `p` in `(1, ∞)` the dyadic UMD constants in `L^p` of the spaces attached to the matrix of
partial sums are at most a multiple of `√(n+1)`, whereas those of the spaces attached to the sign
matrices `D_n` are at least `2n/3`.

The matrices `D_n` and the function used for the lower bound are those of E. Lorist and J. van Neerven,
arXiv:2609.10444, Section 3.
-/

open Finset

namespace HilbertUmdAllExponents.Dyadic

/-! ### Upper bounds -/

/-- The constant of the extrapolation from `L²` to `L^p`. -/
noncomputable def cExt (p : ℝ) : ℝ :=
  if p < 2 then Real.sqrt 5 * (p / (p - 1)) else if p = 2 then 1 else
    8 * p * Real.sqrt (p / (p - 2))

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  (N : Seminorm ℂ V)

/-- Extrapolation from `L²` to `L^p`, `1 < p < ∞`, for transforms without the initial term. -/
theorem trans_Lp {A : ℝ} (hA : 0 ≤ A) (h : TransL2 N A) {p : ℝ} (hp : 1 < p) {n : ℕ}
    {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1) (f : Cube n → V) :
    avg (fun ω => N (trans lam f ω) ^ p) ^ (1 / p) ≤
      cExt p * A * avg (fun ω => N (f ω) ^ p) ^ (1 / p) := by
  rcases lt_trichotomy p 2 with h2 | h2 | h2
  · rw [cExt, ite_eq_left h2]; exact trans_Lp_of_lt_two N hA h hp h2 hl f
  · subst h2
    rw [cExt, ite_eq_right (lt_irrefl _), ite_eq_left rfl, one_mul]
    simp only [Real.rpow_two]
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    refine (Real.sqrt_le_sqrt (h n lam hl f)).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA]
  · rw [cExt, ite_eq_right (not_lt.2 h2.le), ite_eq_right h2.ne']
    exact trans_Lp_of_two_lt N hA h h2 hl f

theorem cExt_nonneg {p : ℝ} (hp : 1 < p) : 0 ≤ cExt p := by
  have h1 : 0 < p - 1 := by linarith
  unfold cExt
  split_ifs
  · positivity
  · exact zero_le_one
  · positivity

/-- Extrapolation from `L²` to `L^p`, `1 < p < ∞`, for transforms with the initial term. -/
theorem transFull_Lp {A : ℝ} (hA : 0 ≤ A) (h : TransL2 N A) {p : ℝ} (hp : 1 < p) {n : ℕ}
    {c : ℂ} (hc : ‖c‖ ≤ 1) {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1) (f : Cube n → V) :
    avg (fun ω => N (transFull c lam f ω) ^ p) ^ (1 / p) ≤
      cExt p * A * avg (fun ω => N (f ω) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hC : 0 ≤ cExt p * A := mul_nonneg (cExt_nonneg hp) hA
  have a0 : ∀ {m : ℕ} (g : Cube m → V), 0 ≤ avg fun ω => N (g ω) ^ p := fun g =>
    avg_nonneg fun ω => Real.rpow_nonneg (apply_nonneg N _) _
  have key := transFull_le (Φ := fun x => N x ^ p) (K := (cExt p * A) ^ p)
    (fun x => by rw [map_neg_eq_map]) (fun m lam hl f => by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (a0 _) _) (trans_Lp N hA h hp hl f) hp0.le
      rwa [Real.mul_rpow hC (Real.rpow_nonneg (a0 f) _), ← Real.rpow_mul (a0 _),
        ← Real.rpow_mul (a0 f), one_div_mul_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at h1)
    hc hl f
  have h2 := Real.rpow_le_rpow (a0 _) key (by positivity : 0 ≤ 1 / p)
  rwa [Real.mul_rpow (Real.rpow_nonneg hC _) (a0 f), ← Real.rpow_mul hC,
    mul_one_div_cancel hp0.ne', Real.rpow_one] at h2

end

theorem xNorm_transL2 (n : ℕ) : TransL2 (tSemi (sLin n)) (39 * Real.sqrt (n + 1)) := by
  intro m lam hl f
  have h := dyadic_umd_bound (c := 0) (by simp) hl f
  have e : ∀ ω, transFull 0 lam f ω = trans lam f ω := fun ω => by simp [transFull]
  simp only [e] at h
  have h1 : 0 ≤ avg fun ω => xNorm (trans lam f ω) ^ 2 := avg_nonneg fun ω => sq_nonneg _
  have h2 : 0 ≤ avg fun ω => xNorm (f ω) ^ 2 := avg_nonneg fun ω => sq_nonneg _
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2] at h3
  exact h3

/-- **Upper bound in `L^p`.**  For `1 < p < ∞` the dyadic UMD constant in `L^p` of the space with
norm `xNorm` is at most `39 cExt(p) √(n+1)`. -/
theorem dyadic_umd_bound_Lp {p : ℝ} (hp : 1 < p) {m n : ℕ} {c : ℂ} (hc : ‖c‖ ≤ 1) {lam : ℕ → ℂ}
    (hl : ∀ k, ‖lam k‖ ≤ 1) (f : Cube m → Cube n → ℂ) :
    avg (fun ω => xNorm (transFull c lam f ω) ^ p) ^ (1 / p) ≤
      cExt p * (39 * Real.sqrt (n + 1)) * avg (fun ω => xNorm (f ω) ^ p) ^ (1 / p) :=
  transFull_Lp (tSemi (sLin n)) (by positivity) (xNorm_transL2 n) hp hc hl f

/-! ### Lower bounds -/

/-- The sign matrices `D_0 = (1)`, `D_{n+1} = [[D_n, ε J], [ε J, D_n]]` with `ε = (-1)^{n+1}`. -/
def dOp : ∀ {n : ℕ}, (Cube n → ℂ) → Cube n → ℂ
  | 0, x, i => x i
  | n + 1, x, i => dOp (fun j => x (Fin.cons (i 0) j)) (Fin.tail i) +
      (-1) ^ (n + 1) * ∑ j, x (Fin.cons (!(i 0)) j)

theorem dOp_cons {n : ℕ} (x : Cube (n + 1) → ℂ) (b : Bool) (i : Cube n) :
    dOp x (Fin.cons b i) = dOp (fun j => x (Fin.cons b j)) i +
      (-1) ^ (n + 1) * ∑ j, x (Fin.cons (!b) j) := by
  simp only [dOp, Fin.cons_zero, Fin.tail_cons]

theorem dOp_add : ∀ {n : ℕ} (x y : Cube n → ℂ) (i : Cube n),
    dOp (fun j => x j + y j) i = dOp x i + dOp y i
  | 0, _, _, _ => rfl
  | n + 1, x, y, i => by
    simp only [dOp]; rw [dOp_add, sum_add_distrib]; ring

theorem dOp_smul : ∀ {n : ℕ} (c : ℂ) (x : Cube n → ℂ) (i : Cube n),
    dOp (fun j => c * x j) i = c * dOp x i
  | 0, _, _, _ => rfl
  | n + 1, c, x, i => by
    simp only [dOp]; rw [dOp_smul, ← mul_sum]; ring

/-- The sign matrix as a linear map. -/
noncomputable def dLin (n : ℕ) : (Cube n → ℂ) →ₗ[ℂ] (Cube n → ℂ) where
  toFun x := dOp x
  map_add' x y := funext fun i => dOp_add x y i
  map_smul' c x := funext fun i => dOp_smul c x i

/-- The norm of the space `Y_n`. -/
noncomputable def yNorm {n : ℕ} (x : Cube n → ℂ) : ℝ := max ‖dOp x‖ (eSum x)

/-- The unit vector at a leaf. -/
def leafVec {n : ℕ} (ω i : Cube n) : ℂ := if i = ω then 1 else 0

theorem leafVec_cons_same {n : ℕ} (b : Bool) (ω i : Cube n) :
    leafVec (Fin.cons b ω : Cube (n + 1)) (Fin.cons b i) = leafVec ω i := by
  unfold leafVec
  simp only [Fin.cons_right_injective (α := fun _ : Fin (n + 1) => Bool) b |>.eq_iff]

theorem leafVec_cons_not {n : ℕ} (b : Bool) (ω i : Cube n) :
    leafVec (Fin.cons b ω : Cube (n + 1)) (Fin.cons (!b) i) = 0 := by
  unfold leafVec
  refine ite_eq_right fun h => ?_
  have := congrFun h 0
  simp only [Fin.cons_zero] at this
  cases b <;> simp at this

theorem sum_leafVec {n : ℕ} (ω : Cube n) : ∑ i, leafVec ω i = 1 := by simp [leafVec]

theorem dOp_zero {n : ℕ} (i : Cube n) : dOp (fun _ => 0) i = 0 := by
  have := dOp_smul 0 (fun _ => 0) i; simpa using this

theorem norm_dOp_leafVec : ∀ {n : ℕ} (ω i : Cube n), ‖dOp (leafVec ω) i‖ ≤ 1
  | 0, ω, i => by simp only [dOp, leafVec]; split_ifs <;> simp
  | n + 1, ω, i => by
    obtain ⟨b, ω, rfl⟩ : ∃ b ω', ω = Fin.cons b ω' := ⟨ω 0, Fin.tail ω, by simp⟩
    obtain ⟨c, i, rfl⟩ : ∃ c i', i = Fin.cons c i' := ⟨i 0, Fin.tail i, by simp⟩
    rw [dOp_cons]
    rcases eq_or_ne c b with rfl | h
    · simp only [leafVec_cons_same, leafVec_cons_not, sum_const_zero, mul_zero, add_zero]
      exact norm_dOp_leafVec ω i
    · obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
      simp only [leafVec_cons_not, Bool.not_not, leafVec_cons_same, dOp_zero, sum_leafVec]
      simp

theorem yNorm_leafVec_le {n : ℕ} (ω : Cube n) : yNorm (leafVec ω) ≤ 1 := by
  refine max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 (norm_dOp_leafVec ω)) ?_
  have h := eSum_le (leafVec ω) (leafVec ω)
  have h1 : hNorm (fun i => leafVec ω i - leafVec ω i) = 0 := by
    have := hNorm_smul 0 (leafVec ω)
    simpa using this
  have h2 : ∑ i, ‖leafVec ω i‖ = 1 := by
    have : ∀ i, ‖leafVec ω i‖ = if i = ω then 1 else 0 := fun i => by
      unfold leafVec; split_ifs <;> simp
    simp only [this, sum_ite_eq', mem_univ, ite_true]
  rw [h1, h2, add_zero] at h
  exact h

/-- The averages of the rows of the sign matrices. -/
noncomputable def rowMean (n : ℕ) : ℂ := ((-1) ^ n + 2 * (1 / 2) ^ n) / 3

theorem dOp_const : ∀ {n : ℕ} (i : Cube n), dOp (fun _ => (1 / 2 : ℂ) ^ n) i = rowMean n
  | 0, i => by simp only [dOp, rowMean]; norm_num
  | n + 1, i => by
    have h : (fun _ : Cube n => (1 / 2 : ℂ) ^ (n + 1)) = fun _ => 1 / 2 * (1 / 2 : ℂ) ^ n := by
      funext _; ring
    have hc : ((2 : ℂ) ^ n) * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
    simp only [dOp, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    rw [h, dOp_smul (1 / 2) (fun _ => (1 / 2 : ℂ) ^ n), dOp_const]
    push_cast
    simp only [rowMean, pow_succ]
    linear_combination (-(-1 : ℂ) ^ n / 2) * hc

theorem avg_leafVec (n : ℕ) : avg (leafVec (n := n)) = fun _ => (1 / 2 : ℂ) ^ n := by
  funext i
  have h : avg (leafVec (n := n)) i = avg fun ω => leafVec ω i :=
    (avg_map (LinearMap.proj (R := ℝ) (φ := fun _ : Cube n => ℂ) i) (leafVec (n := n))).symm
  rw [h, avg]
  have h2 : ∑ ω : Cube n, leafVec ω i = 1 := by simp [leafVec]
  rw [h2, Complex.real_smul]
  push_cast
  rw [mul_one, one_div, inv_pow]

/-- The signs `(-1)^{n-1-k}`. -/
def altSign (n k : ℕ) : ℂ := (-1) ^ (n - 1 - k)

theorem norm_altSign (n k : ℕ) : ‖altSign n k‖ = 1 := by simp [altSign]

theorem dOp_trans_leafVec : ∀ {n : ℕ} (ω : Cube n), dOp (trans (altSign n) leafVec ω) ω =
    2 * n / 3 + 2 / 9 * (1 - (-1 / 2) ^ n)
  | 0, ω => by simp [dOp, trans]
  | n + 1, ω => by
    obtain ⟨b, ω, rfl⟩ : ∃ b ω', ω = Fin.cons b ω' := ⟨ω 0, Fin.tail ω, by simp⟩
    set u : Cube (n + 1) → ℂ := avg fun η : Cube n => leafVec (Fin.cons b η : Cube (n + 1)) with hu
    set v : Cube (n + 1) → ℂ :=
      trans (altSign n) (fun η : Cube n => leafVec (Fin.cons b η : Cube (n + 1))) ω with hv
    have pr : ∀ (g : Cube n → Cube (n + 1) → ℂ) (i : Cube (n + 1)),
        avg g i = avg fun ω => g ω i := fun g i =>
      (avg_map (LinearMap.proj (R := ℝ) (φ := fun _ : Cube (n + 1) => ℂ) i) g).symm
    have e0 : trans (altSign (n + 1)) leafVec (Fin.cons b ω) = fun i =>
        (-1) ^ n * (u i + -1 * (1 / 2 : ℂ) ^ (n + 1)) + v i := by
      rw [trans_cons, avg_leafVec]
      funext i
      have a1 : altSign (n + 1) 0 = (-1) ^ n := by simp [altSign]
      have a2 : (fun k => altSign (n + 1) (k + 1)) = altSign n := by
        funext k; unfold altSign; congr 1; omega
      rw [a1, a2]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hu1 : ∀ j, u (Fin.cons b j) = (1 / 2 : ℂ) ^ n := fun j => by
      rw [hu, pr]
      simp only [leafVec_cons_same]
      have := congrFun (avg_leafVec n) j
      rw [← this]
      exact avg_map (LinearMap.proj (R := ℝ) (φ := fun _ : Cube n => ℂ) j) (leafVec (n := n))
    have hu2 : ∀ j, u (Fin.cons (!b) j) = 0 := fun j => by
      rw [hu, pr]; simp only [leafVec_cons_not]; exact avg_const 0
    have hv1 : ∀ j, v (Fin.cons b j) = trans (altSign n) leafVec ω j := fun j => by
      rw [hv, trans_apply, trans_apply]; simp only [leafVec_cons_same]
    have hv2 : ∀ j, v (Fin.cons (!b) j) = 0 := fun j => by
      rw [hv, trans_apply]; simp only [leafVec_cons_not]
      have := trans_smul (altSign n) 0 (fun _ : Cube n => (0 : ℂ)) ω
      simpa using this
    have du : dOp u (Fin.cons b ω) = rowMean n := by
      rw [dOp_cons]; simp only [hu1, hu2, dOp_const, sum_const_zero, mul_zero, add_zero]
    have dv : dOp v (Fin.cons b ω) = 2 * n / 3 + 2 / 9 * (1 - (-1 / 2) ^ n) := by
      rw [dOp_cons]; simp only [hv1, hv2, sum_const_zero, mul_zero, add_zero]
      exact dOp_trans_leafVec ω
    rw [e0, dOp_add, dOp_smul, dOp_add, dOp_smul (-1) (fun _ => (1 / 2 : ℂ) ^ (n + 1)), dOp_const,
      du, dv]
    have h1 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    have h2 : ((-1 / 2 : ℂ)) ^ n = (-1) ^ n * (1 / 2) ^ n := by rw [← mul_pow]; norm_num
    simp only [rowMean, pow_succ, h2]
    push_cast
    linear_combination (2 / 3 : ℂ) * h1

/-- **Lower bound.**  There is a function whose values have norm at most one in the space with norm
`yNorm`, and a transform with signs whose values have norm at least `2n/3` everywhere. -/
theorem yNorm_lower {n : ℕ} (ω : Cube n) :
    2 * (n : ℝ) / 3 ≤ yNorm (trans (altSign n) leafVec ω) := by
  refine le_trans ?_ ((norm_le_pi_norm (dOp (trans (altSign n) leafVec ω)) ω).trans
    (le_max_left _ _))
  rw [dOp_trans_leafVec]
  have e : (2 * (n : ℂ) / 3 + 2 / 9 * (1 - (-1 / 2) ^ n)) =
      ((2 * (n : ℝ) / 3 + 2 / 9 * (1 - (-1 / 2) ^ n) : ℝ) : ℂ) := by push_cast; ring
  have h : (-1 / 2 : ℝ) ^ n ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (by norm_num [abs_div])
  rw [e, Complex.norm_real]
  refine le_trans ?_ (le_abs_self _)
  linarith

/-- **Lower bound in `L^p`.**  For every `p > 0` the dyadic UMD constant in `L^p` of the space with
norm `yNorm` is at least `2n/3`.  It suffices to consider signs and functions with real
coordinates. -/
theorem dyadic_umd_lower_Lp {p : ℝ} (hp : 0 < p) {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (lam : ℕ → ℝ), (∀ k, lam k = 1 ∨ lam k = -1) → ∀ f : Cube n → Cube n → ℝ,
      avg (fun ω => yNorm (trans (fun k => (lam k : ℂ)) (fun η i => (f η i : ℂ)) ω) ^ p) ^
        (1 / p) ≤ C * avg (fun ω => yNorm (fun i => (f ω i : ℂ)) ^ p) ^ (1 / p)) :
    2 * (n : ℝ) / 3 ≤ C := by
  have h1 := h (fun k => (-1) ^ (n - 1 - k)) (fun k => neg_one_pow_eq_or ℝ _)
    (fun η i => if i = η then 1 else 0)
  have e1 : (fun k => (((-1 : ℝ) ^ (n - 1 - k) : ℝ) : ℂ)) = altSign n := by
    funext k; simp [altSign]
  have e2 : (fun η i : Cube n => (((if i = η then 1 else 0 : ℝ)) : ℂ)) = leafVec := by
    funext η i; unfold leafVec; split_ifs <;> simp
  have e3 : ∀ ω : Cube n, (fun i : Cube n => (((if i = ω then 1 else 0 : ℝ)) : ℂ)) = leafVec ω :=
    fun ω => congrFun e2 ω
  simp only [e1, e2, e3] at h1
  have y0 : ∀ x : Cube n → ℂ, 0 ≤ yNorm x := fun x => (norm_nonneg _).trans (le_max_left _ _)
  have h0 : (0 : ℝ) ≤ 2 * n / 3 := by positivity
  have h2 : 2 * (n : ℝ) / 3 ≤ avg (fun ω : Cube n => yNorm (trans (altSign n) leafVec ω) ^ p) ^
      (1 / p) := by
    have h3 : (2 * (n : ℝ) / 3) ^ p ≤
        avg fun ω : Cube n => yNorm (trans (altSign n) leafVec ω) ^ p := by
      have := avg_mono fun ω : Cube n => Real.rpow_le_rpow h0 (yNorm_lower ω) hp.le
      rwa [avg_const] at this
    have h4 := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h3 (by positivity : 0 ≤ 1 / p)
    rwa [← Real.rpow_mul h0, mul_one_div_cancel hp.ne', Real.rpow_one] at h4
  have h5 : avg (fun ω : Cube n => yNorm (leafVec ω) ^ p) ^ (1 / p) ≤ 1 := by
    have h6 : avg (fun ω : Cube n => yNorm (leafVec ω) ^ p) ≤ 1 := by
      have := avg_mono fun ω : Cube n => Real.rpow_le_one (y0 _) (yNorm_leafVec_le ω) hp.le
      rwa [avg_const] at this
    exact Real.rpow_le_one (avg_nonneg fun ω => Real.rpow_nonneg (y0 _) _) h6 (by positivity)
  calc _ ≤ _ := h2.trans h1
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left h5 hC
    _ = C := mul_one C

end HilbertUmdAllExponents.Dyadic
