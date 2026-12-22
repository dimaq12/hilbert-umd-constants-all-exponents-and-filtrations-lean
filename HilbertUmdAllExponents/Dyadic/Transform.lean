import HilbertUmdAllExponents.Dyadic.Doob

/-!
# Martingale transforms on the dyadic cube

The transform with multipliers `lam` is `U f = ∑ₖ lam k • (E_{k+1} f - E_k f)`.
-/

open Finset

namespace HilbertUmdAllExponents.Dyadic

section linear
variable {F G : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

theorem avg_map (L : F →ₗ[ℝ] G) {n : ℕ} (f : Cube n → F) : avg (fun ω => L (f ω)) = L (avg f) := by
  simp only [avg, map_smul, map_sum]

theorem condAvg_map (L : F →ₗ[ℝ] G) {n : ℕ} (k : ℕ) (f : Cube n → F) (ω : Cube n) :
    condAvg k (fun η => L (f η)) ω = L (condAvg k f ω) := avg_map L _

theorem avg_add {n : ℕ} (f g : Cube n → F) : avg (fun ω => f ω + g ω) = avg f + avg g := by
  simp only [avg, sum_add_distrib, smul_add]

theorem avg_vsub {n : ℕ} (f g : Cube n → F) : avg (fun ω => f ω - g ω) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, smul_sub]

theorem avg_vsum {ι : Type*} (s : Finset ι) {n : ℕ} (f : ι → Cube n → F) :
    avg (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, avg (f i) := by
  simp only [avg, ← smul_sum]
  rw [sum_comm]

theorem avg_const {n : ℕ} (c : F) : avg (fun _ : Cube n => c) = c := by
  have h : ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n = 1 := inv_mul_cancel₀ (by positivity)
  simp only [avg, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  push_cast
  rw [h, one_smul]

theorem avg_const_add {n : ℕ} (c : F) (f : Cube n → F) : avg (fun ω => c + f ω) = c + avg f := by
  rw [avg_add, avg_const]

theorem condAvg_const_add {n : ℕ} (k : ℕ) (c : F) (f : Cube n → F) (ω : Cube n) :
    condAvg k (fun η => c + f η) ω = c + condAvg k f ω := avg_const_add c _

theorem avg_eq_zero_dim (f : Cube 0 → F) : avg f = f default := avg_zero_dim f default

end linear

section transform
variable {𝕜 : Type*} [RCLike 𝕜] {F G : Type*} [AddCommGroup F] [Module ℝ F] [Module 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] [AddCommGroup G] [Module ℝ G] [Module 𝕜 G] [IsScalarTower ℝ 𝕜 G]

/-- The dyadic martingale transform with multipliers `lam 0, lam 1, …`. -/
noncomputable def trans {n : ℕ} (lam : ℕ → 𝕜) (f : Cube n → F) (ω : Cube n) : F :=
  ∑ k ∈ range n, lam k • (condAvg (k + 1) f ω - condAvg k f ω)

theorem avg_smul {n : ℕ} (c : 𝕜) (f : Cube n → F) : avg (fun ω => c • f ω) = c • avg f := by
  simp only [avg, ← smul_sum]
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_comm]

theorem trans_map (L : F →ₗ[𝕜] G) {n : ℕ} (lam : ℕ → 𝕜) (f : Cube n → F) (ω : Cube n) :
    trans lam (fun η => L (f η)) ω = L (trans lam f ω) := by
  have h : ∀ k, condAvg k (fun η => L (f η)) ω = L (condAvg k f ω) := fun k =>
    condAvg_map (L.restrictScalars ℝ) k f ω
  simp only [trans, h, map_sum, map_smul, map_sub]

omit [IsScalarTower ℝ 𝕜 F] in
theorem trans_cons {n : ℕ} (lam : ℕ → 𝕜) (f : Cube (n + 1) → F) (b : Bool) (ω : Cube n) :
    trans lam f (Fin.cons b ω) = lam 0 • (avg (fun η => f (Fin.cons b η)) - avg f) +
      trans (fun k => lam (k + 1)) (fun η => f (Fin.cons b η)) ω := by
  unfold trans
  rw [sum_range_succ', add_comm]
  congr 1
  · rw [condAvg_succ, condAvg_zero, condAvg_zero]
  · refine sum_congr rfl fun k _ => ?_
    rw [condAvg_succ, condAvg_succ]

omit [IsScalarTower ℝ 𝕜 F] in
theorem trans_add {n : ℕ} (lam : ℕ → 𝕜) (f g : Cube n → F) (ω : Cube n) :
    trans lam (fun η => f η + g η) ω = trans lam f ω + trans lam g ω := by
  have h : ∀ k, condAvg k (fun η => f η + g η) ω = condAvg k f ω + condAvg k g ω := fun k =>
    avg_add _ _
  simp only [trans, h, ← sum_add_distrib, ← smul_add]
  refine sum_congr rfl fun k _ => ?_
  congr 1; abel

omit [IsScalarTower ℝ 𝕜 F] in
theorem trans_sub {n : ℕ} (lam : ℕ → 𝕜) (f g : Cube n → F) (ω : Cube n) :
    trans lam (fun η => f η - g η) ω = trans lam f ω - trans lam g ω := by
  have h : ∀ k, condAvg k (fun η => f η - g η) ω = condAvg k f ω - condAvg k g ω := fun k =>
    avg_vsub _ _
  simp only [trans, h, ← sum_sub_distrib, ← smul_sub]
  refine sum_congr rfl fun k _ => ?_
  congr 1; abel

theorem trans_smul {n : ℕ} (lam : ℕ → 𝕜) (c : 𝕜) (f : Cube n → F) (ω : Cube n) :
    trans lam (fun η => c • f η) ω = c • trans lam f ω := by
  have h : ∀ k, condAvg k (fun η => c • f η) ω = c • condAvg k f ω := fun k => avg_smul c _
  simp only [trans, h, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← smul_sub, smul_comm]

omit [IsScalarTower ℝ 𝕜 F] in
theorem avg_trans : ∀ {n : ℕ} (lam : ℕ → 𝕜) (f : Cube n → F), avg (trans lam f) = 0
  | 0, lam, f => by rw [avg_eq_zero_dim]; simp [trans]
  | n + 1, lam, f => by
    have h : ∀ b, avg (fun ω : Cube n => trans lam f (Fin.cons b ω)) =
        lam 0 • (avg (fun η => f (Fin.cons b η)) - avg f) := by
      intro b
      simp only [trans_cons]
      rw [avg_const_add]
      have := avg_trans (fun k => lam (k + 1)) (fun η : Cube n => f (Fin.cons b η))
      rw [show avg (fun ω => trans (fun k => lam (k + 1)) (fun η : Cube n => f (Fin.cons b η)) ω) = 0
        from this, add_zero]
    rw [avg_succ, h, h, ← smul_add, avg_succ f]
    have e : ∀ x y : F, x - (1 / 2 : ℝ) • (x + y) + (y - (1 / 2 : ℝ) • (x + y)) = 0 := by
      intro x y; module
    rw [e, smul_zero, smul_zero]

omit [IsScalarTower ℝ 𝕜 F] in
/-- The increments of a transform. -/
theorem condAvg_trans_sub : ∀ {n : ℕ} (lam : ℕ → 𝕜) (f : Cube n → F) (ω : Cube n) (k : ℕ)
    (_ : k < n), condAvg (k + 1) (trans lam f) ω - condAvg k (trans lam f) ω =
      lam k • (condAvg (k + 1) f ω - condAvg k f ω)
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, lam, f, ω, 0, _ => by
    have e : ∀ g : Cube (n + 1) → F, condAvg (0 + 1) g ω =
        avg (fun η => g (Fin.cons (ω 0) η)) := by
      intro g
      have := condAvg_succ 0 g (ω 0) (Fin.tail ω)
      rwa [Fin.cons_self_tail, condAvg_zero] at this
    rw [condAvg_zero, avg_trans, sub_zero, e, e, condAvg_zero]
    simp only [trans_cons]
    rw [avg_const_add]
    have := avg_trans (fun k => lam (k + 1)) (fun η : Cube n => f (Fin.cons (ω 0) η))
    rw [show avg (fun ω' => trans (fun k => lam (k + 1)) (fun η : Cube n => f (Fin.cons (ω 0) η)) ω')
      = 0 from this, add_zero]
  | n + 1, lam, f, ω, k + 1, hk => by
    have e : ∀ (j : ℕ) (g : Cube (n + 1) → F), condAvg (j + 1) g ω =
        condAvg j (fun η => g (Fin.cons (ω 0) η)) (Fin.tail ω) := by
      intro j g
      have := condAvg_succ j g (ω 0) (Fin.tail ω)
      rwa [Fin.cons_self_tail] at this
    rw [e, e, e, e]
    simp only [trans_cons]
    rw [condAvg_const_add, condAvg_const_add, add_sub_add_left_eq_sub]
    exact condAvg_trans_sub (fun k => lam (k + 1)) (fun η => f (Fin.cons (ω 0) η)) (Fin.tail ω) k
      (by omega)

end transform

/-- Transforms are symmetric for the bilinear pairing. -/
theorem avg_trans_mul {𝕜 : Type*} [RCLike 𝕜] : ∀ {n : ℕ} (lam : ℕ → 𝕜) (f h : Cube n → 𝕜),
    avg (fun ω => trans lam f ω * h ω) = avg (fun ω => f ω * trans lam h ω)
  | 0, lam, f, h => by simp [avg_eq_zero_dim, trans]
  | n + 1, lam, f, h => by
    have cm : ∀ (c : 𝕜) (g : Cube n → 𝕜), avg (fun ω => c * g ω) = c * avg g := fun c g =>
      avg_smul c g
    have mc : ∀ (c : 𝕜) (g : Cube n → 𝕜), avg (fun ω => g ω * c) = avg g * c := fun c g => by
      simp only [mul_comm _ c]; rw [cm]
    have ih := fun b => avg_trans_mul (fun k => lam (k + 1)) (fun η : Cube n => f (Fin.cons b η))
      (fun η => h (Fin.cons b η))
    rw [avg_succ, avg_succ (fun ω => f ω * trans lam h ω)]
    simp only [trans_cons, add_mul, mul_add, avg_add, smul_eq_mul, cm, mc, ih, avg_succ f,
      avg_succ h]
    simp only [RCLike.real_smul_eq_coe_mul]
    push_cast
    ring

section norms
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]

theorem sqFun_nonneg {n : ℕ} (f : Cube n → E) (ω : Cube n) : 0 ≤ sqFun f ω := Real.sqrt_nonneg _

omit [IsScalarTower ℝ 𝕜 E] in
theorem sqFun_trans_le {n : ℕ} {lam : ℕ → 𝕜} (hl : ∀ k, ‖lam k‖ ≤ 1) (f : Cube n → E)
    (ω : Cube n) : sqFun (trans lam f) ω ≤ sqFun f ω := by
  unfold sqFun
  refine Real.sqrt_le_sqrt (add_le_add ?_ (sum_le_sum fun k hk => ?_))
  · rw [condAvg_zero, avg_trans, norm_zero, zero_pow two_ne_zero]; positivity
  · rw [condAvg_trans_sub lam f ω k (mem_range.1 hk), norm_smul]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact mul_le_of_le_one_left (norm_nonneg _) (hl k)

theorem norm_avg_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (f : Cube n → F) :
    ‖avg f‖ ≤ avg (fun ω => ‖f ω‖) := by
  unfold avg
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

theorem norm_condAvg_le_maxFun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (f : Cube n → F) (ω : Cube n) (k : ℕ) (hk : k ≤ n) :
    ‖condAvg k f ω‖ ≤ maxFun (fun η => ‖f η‖) ω := by
  refine (norm_avg_le _).trans ?_
  have := condAvg_le_runMax (fun η => ‖f η‖) le_rfl ω k hk
  rwa [runMax_avg] at this

theorem le_maxFun {n : ℕ} (g : Cube n → ℝ) (ω : Cube n) : g ω ≤ maxFun g ω := by
  have := condAvg_le_runMax g le_rfl ω n le_rfl
  rwa [condAvg_self, runMax_avg] at this

omit [IsScalarTower ℝ 𝕜 E] in
/-- Transforms with multipliers in the unit disc are contractions on `L²`. -/
theorem avg_sq_norm_trans_le : ∀ {n : ℕ} {lam : ℕ → 𝕜} (_ : ∀ k, ‖lam k‖ ≤ 1) (f : Cube n → E),
    avg (fun ω => ‖trans lam f ω‖ ^ 2) + ‖avg f‖ ^ 2 ≤ avg (fun ω => ‖f ω‖ ^ 2)
  | 0, lam, _, f => by simp [avg_eq_zero_dim, trans]
  | n + 1, lam, hl, f => by
    have key : ∀ (c : E) (g : Cube n → E), avg g = 0 →
        avg (fun ω => ‖c + g ω‖ ^ 2) = ‖c‖ ^ 2 + avg (fun ω => ‖g ω‖ ^ 2) := by
      intro c g hg
      have h1 : avg (fun ω => inner ℝ c (g ω)) = 0 := by
        have := avg_map (innerₛₗ ℝ c) g
        simp only [innerₛₗ_apply_apply] at this
        rw [this, hg, inner_zero_right]
      have h2 : ∀ ω, ‖c + g ω‖ ^ 2 = ‖c‖ ^ 2 + 2 * inner ℝ c (g ω) + ‖g ω‖ ^ 2 := fun ω =>
        norm_add_sq_real c (g ω)
      simp only [h2]
      rw [avg_add, avg_add, avg_const, avg_const_mul, h1]; ring
    have hb : ∀ b, avg (fun ω : Cube n => ‖trans lam f (Fin.cons b ω)‖ ^ 2) +
        ‖avg fun η : Cube n => f (Fin.cons b η)‖ ^ 2 ≤
        ‖(avg fun η : Cube n => f (Fin.cons b η)) - avg f‖ ^ 2 +
        avg (fun ω : Cube n => ‖f (Fin.cons b ω)‖ ^ 2) := by
      intro b
      have ih := avg_sq_norm_trans_le (fun k => hl (k + 1)) (fun η : Cube n => f (Fin.cons b η))
      simp only [trans_cons]
      rw [key _ _ (avg_trans _ _)]
      have h3 : ‖lam 0 • ((avg fun η : Cube n => f (Fin.cons b η)) - avg f)‖ ^ 2 ≤
          ‖(avg fun η : Cube n => f (Fin.cons b η)) - avg f‖ ^ 2 := by
        rw [norm_smul]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_of_le_one_left (norm_nonneg _) (hl 0)) 2
      linarith
    have h1 := hb true
    have h2 := hb false
    rw [avg_succ, avg_succ (fun ω => ‖f ω‖ ^ 2), smul_eq_mul, smul_eq_mul]
    set x := avg fun η : Cube n => f (Fin.cons true η)
    set y := avg fun η : Cube n => f (Fin.cons false η)
    have hf : avg f = (1 / 2 : ℝ) • (x + y) := avg_succ f
    have e : ‖x - avg f‖ ^ 2 + ‖y - avg f‖ ^ 2 + 2 * ‖avg f‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      have a1 : x - avg f = (1 / 2 : ℝ) • (x - y) := by rw [hf]; module
      have a2 : y - avg f = -((1 / 2 : ℝ) • (x - y)) := by rw [hf]; module
      have p := parallelogram_law_with_norm ℝ x y
      rw [a2, norm_neg, a1, hf, norm_smul, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      nlinarith
    linarith

end norms

end HilbertUmdAllExponents.Dyadic
