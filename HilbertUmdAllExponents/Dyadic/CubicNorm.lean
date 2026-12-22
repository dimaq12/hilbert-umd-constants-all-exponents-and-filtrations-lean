import HilbertUmdAllExponents.Dyadic.Transform

/-!
# Estimates in `L³` for Hilbert space valued dyadic martingales

The square function, the maximal function and martingale transforms are bounded in `L³` with the
constants `√(3/2)`, `3` and `3/√2`, uniformly over all Hilbert spaces.
-/

open Finset

namespace HilbertUmdAllExponents.Dyadic

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem half_parallelogram (x₁ x₂ : E) :
    ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = 2 * ‖(1 / 2 : ℝ) • (x₁ + x₂)‖ ^ 2 + 2 * ‖(1 / 2 : ℝ) • (x₁ - x₂)‖ ^ 2 := by
  have h := parallelogram_law_with_norm ℝ x₁ x₂
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  nlinarith

/-- One step for the square function in `L³`. -/
theorem sq_cube_step (x₁ x₂ : E) {S S' : ℝ} (hS : 0 ≤ S)
    (hS' : S' = Real.sqrt (S ^ 2 + ‖(1 / 2 : ℝ) • (x₁ - x₂)‖ ^ 2)) :
    (S' ^ 3 - 3 / 2 * (S' * ‖x₁‖ ^ 2)) + (S' ^ 3 - 3 / 2 * (S' * ‖x₂‖ ^ 2)) ≤
      2 * (S ^ 3 - 3 / 2 * (S * ‖(1 / 2 : ℝ) • (x₁ + x₂)‖ ^ 2)) := by
  have hp := half_parallelogram x₁ x₂
  set X := ‖(1 / 2 : ℝ) • (x₁ + x₂)‖
  set δ := ‖(1 / 2 : ℝ) • (x₁ - x₂)‖
  have h0 : 0 ≤ S' := hS' ▸ Real.sqrt_nonneg _
  have h2 : S' ^ 2 = S ^ 2 + δ ^ 2 := by rw [hS', Real.sq_sqrt (by positivity)]
  have hle : S ≤ S' := by
    rw [hS']; exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg δ])
  have e1 : S' * ‖x₁‖ ^ 2 + S' * ‖x₂‖ ^ 2 = 2 * (S' * X ^ 2) + 2 * (S' * (S' ^ 2 - S ^ 2)) := by
    rw [← mul_add, hp, h2]; ring
  have e2 : 0 ≤ (S' - S) ^ 2 * (S' + 2 * S) := by positivity
  have e3 : S * X ^ 2 ≤ S' * X ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  nlinarith

/-- One step for the comparison of a martingale with its square function in `L³`. -/
theorem norm_cube_step (x₁ x₂ : E) {S S' : ℝ}
    (hS' : S' = Real.sqrt (S ^ 2 + ‖(1 / 2 : ℝ) • (x₁ - x₂)‖ ^ 2)) :
    (‖x₁‖ ^ 3 - 3 * (‖x₁‖ * S' ^ 2)) + (‖x₂‖ ^ 3 - 3 * (‖x₂‖ * S' ^ 2)) ≤
      2 * (‖(1 / 2 : ℝ) • (x₁ + x₂)‖ ^ 3 - 3 * (‖(1 / 2 : ℝ) • (x₁ + x₂)‖ * S ^ 2)) := by
  have hp := half_parallelogram x₁ x₂
  have hX : ‖(1 / 2 : ℝ) • (x₁ + x₂)‖ ≤ (‖x₁‖ + ‖x₂‖) / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [norm_add_le x₁ x₂]
  set X := ‖(1 / 2 : ℝ) • (x₁ + x₂)‖ with hXdef
  set δ := ‖(1 / 2 : ℝ) • (x₁ - x₂)‖
  have h2 : S' ^ 2 = S ^ 2 + δ ^ 2 := by rw [hS', Real.sq_sqrt (by positivity)]
  have hX0 : 0 ≤ X := norm_nonneg _
  set p := ‖x₁‖
  set q := ‖x₂‖
  set a := (p + q) / 2 with ha
  have hd : δ ^ 2 = (p ^ 2 + q ^ 2) / 2 - X ^ 2 := by linarith
  have hcub : p ^ 3 + q ^ 3 = 3 * a * (p ^ 2 + q ^ 2) - 4 * a ^ 3 := by rw [ha]; ring
  have hsum : p + q = 2 * a := by rw [ha]; ring
  have e1 : p * S' ^ 2 + q * S' ^ 2 = 2 * a * (S ^ 2 + ((p ^ 2 + q ^ 2) / 2 - X ^ 2)) := by
    rw [← add_mul, hsum, h2, hd]
  have e2 : 0 ≤ (a - X) * S ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have e3 : 0 ≤ (a - X) * (2 * a ^ 2 + 2 * a * X - X ^ 2) := by
    refine mul_nonneg (by linarith) ?_
    nlinarith [mul_nonneg hX0 (sub_nonneg.2 hX), mul_nonneg hX0 hX0, sq_nonneg (a - X)]
  nlinarith

theorem runSq_cons {n : ℕ} (S : ℝ) (f : Cube (n + 1) → E) (b : Bool) (ω : Cube n) :
    runSq S f (Fin.cons b ω) =
      runSq (Real.sqrt (S ^ 2 + ‖(1 / 2 : ℝ) • ((avg fun η : Cube n => f (Fin.cons true η)) -
        avg fun η : Cube n => f (Fin.cons false η))‖ ^ 2)) (fun η => f (Fin.cons b η)) ω := by
  have e : ‖avg (fun η : Cube n => f (Fin.cons b η)) - avg f‖ =
      ‖(1 / 2 : ℝ) • ((avg fun η : Cube n => f (Fin.cons true η)) -
        avg fun η : Cube n => f (Fin.cons false η))‖ := by
    rw [avg_succ f]
    cases b
    · rw [← norm_neg]; congr 1; module
    · congr 1; module
  simp only [runSq, Fin.cons_zero, Fin.tail_cons, e]

theorem runSq_nonneg : ∀ {n : ℕ} {S : ℝ} (_ : 0 ≤ S) (f : Cube n → E) (ω : Cube n), 0 ≤ runSq S f ω
  | 0, _, h, _, _ => h
  | _ + 1, _, _, _, _ => by rw [runSq]; exact runSq_nonneg (Real.sqrt_nonneg _) _ _

/-- A function of the state `(x, S)` which decreases on average in one step decreases on average
along the martingale and its square function. -/
theorem avg_runSq_le {V : E → ℝ → ℝ}
    (hV : ∀ (x₁ x₂ : E) (S : ℝ), 0 ≤ S →
      V x₁ (Real.sqrt (S ^ 2 + ‖(1 / 2 : ℝ) • (x₁ - x₂)‖ ^ 2)) +
        V x₂ (Real.sqrt (S ^ 2 + ‖(1 / 2 : ℝ) • (x₁ - x₂)‖ ^ 2)) ≤
        2 * V ((1 / 2 : ℝ) • (x₁ + x₂)) S) :
    ∀ {n : ℕ} (f : Cube n → E) {S : ℝ} (_ : 0 ≤ S),
      avg (fun ω => V (f ω) (runSq S f ω)) ≤ V (avg f) S
  | 0, f, S, _ => by rw [avg_eq_zero_dim, avg_eq_zero_dim]; simp [runSq]
  | n + 1, f, S, hS => by
    have hb := fun b => avg_runSq_le hV (fun η : Cube n => f (Fin.cons b η))
      (S := Real.sqrt (S ^ 2 + ‖(1 / 2 : ℝ) • ((avg fun η : Cube n => f (Fin.cons true η)) -
        avg fun η : Cube n => f (Fin.cons false η))‖ ^ 2)) (Real.sqrt_nonneg _)
    have h1 := hb true
    have h2 := hb false
    have h3 := hV (avg fun η : Cube n => f (Fin.cons true η))
      (avg fun η : Cube n => f (Fin.cons false η)) S hS
    rw [avg_succ, avg_succ f, smul_eq_mul]
    simp only [runSq_cons]
    linarith

/-- `E S(f)³ ≤ (3/2) E S(f) ‖f‖²`. -/
theorem avg_sqFun_cube_le {n : ℕ} (f : Cube n → E) :
    avg (fun ω => sqFun f ω ^ 3) ≤ 3 / 2 * avg (fun ω => sqFun f ω * ‖f ω‖ ^ 2) := by
  have h := avg_runSq_le (V := fun x S => S ^ 3 - 3 / 2 * (S * ‖x‖ ^ 2))
    (fun x₁ x₂ S hS => sq_cube_step x₁ x₂ hS rfl) f (norm_nonneg (avg f))
  simp only [runSq_avg] at h
  rw [avg_sub, avg_const_mul] at h
  have : 0 ≤ ‖avg f‖ ^ 3 := by positivity
  nlinarith

/-- `E ‖f‖³ ≤ 3 E ‖f‖ S(f)²`. -/
theorem avg_norm_cube_le {n : ℕ} (f : Cube n → E) :
    avg (fun ω => ‖f ω‖ ^ 3) ≤ 3 * avg (fun ω => ‖f ω‖ * sqFun f ω ^ 2) := by
  have h := avg_runSq_le (V := fun x S => ‖x‖ ^ 3 - 3 * (‖x‖ * S ^ 2))
    (fun x₁ x₂ S _ => norm_cube_step x₁ x₂ rfl) f (norm_nonneg (avg f))
  simp only [runSq_avg] at h
  rw [avg_sub, avg_const_mul] at h
  have : 0 ≤ ‖avg f‖ ^ 3 := by positivity
  nlinarith

theorem young_cube {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b ^ 2 ≤ 1 / 3 * a ^ 3 + 2 / 3 * b ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (a - b)) (by linarith : 0 ≤ a + 2 * b)]

/-- The constant `√(3/2)`. -/
noncomputable def cS : ℝ := Real.sqrt (3 / 2)

/-- The constant `3/√2`. -/
noncomputable def cU : ℝ := Real.sqrt (9 / 2)

theorem cS_sq : cS ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)

theorem cU_sq : cU ^ 2 = 9 / 2 := Real.sq_sqrt (by norm_num)

theorem cS_pos : 0 < cS := Real.sqrt_pos.2 (by norm_num)

theorem cU_pos : 0 < cU := Real.sqrt_pos.2 (by norm_num)

/-- The square function is bounded in `L³` with constant `√(3/2)`. -/
theorem sqFun_L3 {n : ℕ} (f : Cube n → E) :
    avg (fun ω => sqFun f ω ^ 3) ≤ cS ^ 3 * avg (fun ω => ‖f ω‖ ^ 3) := by
  have h1 := avg_sqFun_cube_le f
  have h2 : 3 / 2 * avg (fun ω => sqFun f ω * ‖f ω‖ ^ 2) ≤
      1 / 3 * avg (fun ω => sqFun f ω ^ 3) + 2 / 3 * (cS ^ 3 * avg (fun ω => ‖f ω‖ ^ 3)) := by
    rw [← avg_const_mul, ← avg_const_mul (1 / 3), ← avg_const_mul (cS ^ 3), ← avg_const_mul (2 / 3),
      ← avg_add]
    refine avg_mono fun ω => ?_
    have := young_cube (sqFun_nonneg f ω) (mul_nonneg cS_pos.le (norm_nonneg (f ω)))
    rw [mul_pow, cS_sq, mul_pow] at this
    linarith
  linarith

/-- Transforms with multipliers in the unit disc are bounded in `L³` with constant `3/√2`. -/
theorem trans_L3 {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] {n : ℕ}
    {lam : ℕ → 𝕜} (hl : ∀ k, ‖lam k‖ ≤ 1) (f : Cube n → E) :
    avg (fun ω => ‖trans lam f ω‖ ^ 3) ≤ cU ^ 3 * avg (fun ω => ‖f ω‖ ^ 3) := by
  set r := Real.sqrt 3 with hr
  have hr2 : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have h1 := avg_norm_cube_le (trans lam f)
  have h2 : 3 * avg (fun ω => ‖trans lam f ω‖ * sqFun (trans lam f) ω ^ 2) ≤
      1 / 3 * avg (fun ω => ‖trans lam f ω‖ ^ 3) + 2 / 3 * (r ^ 3 * avg (fun ω => sqFun f ω ^ 3)) := by
    rw [← avg_const_mul, ← avg_const_mul (1 / 3), ← avg_const_mul (r ^ 3), ← avg_const_mul (2 / 3),
      ← avg_add]
    refine avg_mono fun ω => ?_
    have a := young_cube (norm_nonneg (trans lam f ω)) (mul_nonneg hr0 (sqFun_nonneg f ω))
    rw [mul_pow, hr2, mul_pow] at a
    have b : sqFun (trans lam f) ω ^ 2 ≤ sqFun f ω ^ 2 :=
      pow_le_pow_left₀ (sqFun_nonneg _ _) (sqFun_trans_le hl f ω) 2
    have c := mul_le_mul_of_nonneg_left b (norm_nonneg (trans lam f ω))
    linarith
  have h3 := mul_le_mul_of_nonneg_left (sqFun_L3 f) (pow_nonneg hr0 3)
  have h4 : r ^ 3 * (cS ^ 3 * avg (fun ω => ‖f ω‖ ^ 3)) = cU ^ 3 * avg (fun ω => ‖f ω‖ ^ 3) := by
    have : r * cS = cU := by
      rw [hr, cS, cU, ← Real.sqrt_mul (by norm_num)]; norm_num
    rw [← mul_assoc, ← mul_pow, this]
  linarith

end

/-! ### The vector-valued maximal inequality -/

section maximal
variable {ι : Type*} [Fintype ι]

/-- The Euclidean norm of a finite real family. -/
noncomputable def eNorm (m : ι → ℝ) : ℝ := Real.sqrt (∑ j, m j ^ 2)

theorem eNorm_nonneg (m : ι → ℝ) : 0 ≤ eNorm m := Real.sqrt_nonneg _

theorem eNorm_sq (m : ι → ℝ) : eNorm m ^ 2 = ∑ j, m j ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem eNorm_mono {m m' : ι → ℝ} (h0 : ∀ j, 0 ≤ m j) (h : ∀ j, m j ≤ m' j) : eNorm m ≤ eNorm m' :=
  Real.sqrt_le_sqrt (sum_le_sum fun j _ => pow_le_pow_left₀ (h0 j) (h j) 2)

theorem sum_mul_le_eNorm (a b : ι → ℝ) : ∑ j, a j * b j ≤ eNorm a * eNorm b := by
  unfold eNorm
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq univ a b)

theorem eNorm_add_le (a b : ι → ℝ) : eNorm (fun j => a j + b j) ≤ eNorm a + eNorm b := by
  have h := sum_mul_le_eNorm a b
  unfold eNorm
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (eNorm_nonneg a) (eNorm_nonneg b), ?_⟩
  change _ ≤ (eNorm a + eNorm b) ^ 2
  have e : ∑ j, (a j + b j) ^ 2 = ∑ j, a j ^ 2 + 2 * ∑ j, a j * b j + ∑ j, b j ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e, ← eNorm_sq, ← eNorm_sq]
  nlinarith

/-- The auxiliary function of the vector-valued maximal inequality. -/
noncomputable def maxPhi (x m : ι → ℝ) : ℝ := eNorm m ^ 3 - 3 * (eNorm m * ∑ j, m j * x j)

theorem maxPhi_max_le {x m : ι → ℝ} (hx : ∀ j, 0 ≤ x j) (hm : ∀ j, 0 ≤ m j) :
    maxPhi x (fun j => max (m j) (x j)) ≤ maxPhi x m := by
  unfold maxPhi
  set m' : ι → ℝ := fun j => max (m j) (x j) with hm'
  have h1 : eNorm m ≤ eNorm m' := eNorm_mono hm fun j => le_max_left _ _
  have h2 : eNorm m' ^ 2 - eNorm m ^ 2 ≤ 2 * (∑ j, m' j * x j - ∑ j, m j * x j) := by
    rw [eNorm_sq, eNorm_sq, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun j _ => ?_
    simp only [hm']
    rcases le_total (m j) (x j) with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (x j - m j)]
    · rw [max_eq_left h]; linarith
  have h3 : 0 ≤ ∑ j, m j * x j := sum_nonneg fun j _ => mul_nonneg (hm j) (hx j)
  have h0 := eNorm_nonneg m
  have h4 := mul_le_mul_of_nonneg_left h2 (h0.trans h1)
  have h5 := mul_le_mul_of_nonneg_right h1 h3
  have h6 : 0 ≤ (eNorm m' - eNorm m) ^ 2 * (eNorm m' + 2 * eNorm m) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

theorem runMax_cons {n : ℕ} (m : ℝ) (g : Cube (n + 1) → ℝ) (b : Bool) (ω : Cube n) :
    runMax m g (Fin.cons b ω) = runMax (max m (avg fun η : Cube n => g (Fin.cons b η)))
      (fun η => g (Fin.cons b η)) ω := by
  simp only [runMax, Fin.cons_zero, Fin.tail_cons]

theorem avg_maxPhi_le : ∀ {n : ℕ} (x : Cube n → ι → ℝ) (_ : ∀ ω j, 0 ≤ x ω j) {m : ι → ℝ}
    (_ : ∀ j, 0 ≤ m j),
    avg (fun ω => maxPhi (x ω) (fun j => runMax (m j) (fun η => x η j) ω)) ≤
      maxPhi (fun j => avg fun ω => x ω j) m
  | 0, x, _, m, _ => by
    rw [avg_eq_zero_dim]; simp only [avg_eq_zero_dim, runMax]; exact le_rfl
  | n + 1, x, hx, m, hm => by
    have hb : ∀ b, avg (fun ω : Cube n => maxPhi (x (Fin.cons b ω))
        (fun j => runMax (m j) (fun η => x η j) (Fin.cons b ω))) ≤
        maxPhi (fun j => avg fun ω : Cube n => x (Fin.cons b ω) j) m := by
      intro b
      have h0 : ∀ j, 0 ≤ avg fun ω : Cube n => x (Fin.cons b ω) j := fun j =>
        avg_nonneg fun ω => hx _ j
      have h := avg_maxPhi_le (fun ω : Cube n => x (Fin.cons b ω)) (fun ω j => hx _ j)
        (m := fun j => max (m j) (avg fun ω : Cube n => x (Fin.cons b ω) j))
        (fun j => (hm j).trans (le_max_left _ _))
      simp only [runMax_cons]
      exact h.trans (maxPhi_max_le h0 hm)
    have h1 := hb true
    have h2 := hb false
    have e : maxPhi (fun j => avg fun ω => x ω j) m =
        1 / 2 * (maxPhi (fun j => avg fun ω : Cube n => x (Fin.cons true ω) j) m +
          maxPhi (fun j => avg fun ω : Cube n => x (Fin.cons false ω) j) m) := by
      have a : ∀ j, avg (fun ω => x ω j) = 1 / 2 * ((avg fun ω : Cube n => x (Fin.cons true ω) j) +
          avg fun ω : Cube n => x (Fin.cons false ω) j) := fun j => by rw [avg_succ, smul_eq_mul]
      have b : ∑ j, m j * avg (fun ω => x ω j) =
          1 / 2 * ((∑ j, m j * avg fun ω : Cube n => x (Fin.cons true ω) j) +
            ∑ j, m j * avg fun ω : Cube n => x (Fin.cons false ω) j) := by
        rw [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun j _ => by rw [a]; ring
      unfold maxPhi
      rw [b]; ring
    rw [avg_succ, smul_eq_mul, e]
    linarith

/-- **Vector-valued maximal inequality in `L³`**, with constant `3`. -/
theorem maxFun_L3 {n : ℕ} (x : Cube n → ι → ℝ) (hx : ∀ ω j, 0 ≤ x ω j) :
    avg (fun ω => eNorm (fun j => maxFun (fun η => x η j) ω) ^ 3) ≤
      27 * avg (fun ω => eNorm (x ω) ^ 3) := by
  have h0 : ∀ j, 0 ≤ avg fun ω => x ω j := fun j => avg_nonneg fun ω => hx ω j
  have h := avg_maxPhi_le x hx h0
  simp only [runMax_avg] at h
  have hs : maxPhi (fun j => avg fun ω => x ω j) (fun j => avg fun ω => x ω j) ≤ 0 := by
    unfold maxPhi
    have e : ∑ j, (avg fun ω => x ω j) * (avg fun ω => x ω j) =
        eNorm (fun j => avg fun ω => x ω j) ^ 2 := by
      rw [eNorm_sq]; exact sum_congr rfl fun j _ => by ring
    rw [e]
    nlinarith [pow_nonneg (eNorm_nonneg (fun j => avg fun ω => x ω j)) 3]
  have hpt : ∀ ω, 1 / 3 * eNorm (fun j => maxFun (fun η => x η j) ω) ^ 3 - 9 * eNorm (x ω) ^ 3 ≤
      maxPhi (x ω) (fun j => maxFun (fun η => x η j) ω) := by
    intro ω
    unfold maxPhi
    set M := eNorm (fun j => maxFun (fun η => x η j) ω)
    set X := eNorm (x ω)
    have hM : 0 ≤ M := eNorm_nonneg _
    have hX : 0 ≤ X := eNorm_nonneg _
    have c : ∑ j, maxFun (fun η => x η j) ω * x ω j ≤ M * X := sum_mul_le_eNorm _ _
    have c' := mul_le_mul_of_nonneg_left c hM
    have y := young_cube (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hX) hM
    nlinarith
  have h1 := (avg_mono hpt).trans (h.trans hs)
  rw [avg_sub, avg_const_mul, avg_const_mul] at h1
  linarith

/-- A trilinear Hölder inequality in normalised form. -/
theorem avg_mul_three_le {n : ℕ} {a b c : Cube n → ℝ} (ha : ∀ ω, 0 ≤ a ω) (hb : ∀ ω, 0 ≤ b ω)
    (hc : ∀ ω, 0 ≤ c ω) {α β γ Q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h1 : avg (fun ω => a ω ^ 3) ≤ α ^ 3 * Q) (h2 : avg (fun ω => b ω ^ 3) ≤ β ^ 3 * Q)
    (h3 : avg (fun ω => c ω ^ 3) ≤ γ ^ 3 * Q) :
    avg (fun ω => a ω * b ω * c ω) ≤ α * β * γ * Q := by
  have key : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 3 * (x * y * z) ≤ x ^ 3 + y ^ 3 + z ^ 3 := by
    intro x y z hx hy hz
    nlinarith [mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
      (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - z))) (sq_nonneg (z - x)))]
  have hpt : ∀ ω, a ω * b ω * c ω ≤
      α * β * γ / 3 / α ^ 3 * a ω ^ 3 + α * β * γ / 3 / β ^ 3 * b ω ^ 3 +
        α * β * γ / 3 / γ ^ 3 * c ω ^ 3 := by
    intro ω
    have k := key (a ω / α) (b ω / β) (c ω / γ) (div_nonneg (ha ω) hα.le) (div_nonneg (hb ω) hβ.le)
      (div_nonneg (hc ω) hγ.le)
    have k' := mul_le_mul_of_nonneg_left k (show 0 ≤ α * β * γ / 3 by positivity)
    have e1 : α * β * γ / 3 * (3 * (a ω / α * (b ω / β) * (c ω / γ))) = a ω * b ω * c ω := by
      field_simp
    have e2 : α * β * γ / 3 * ((a ω / α) ^ 3 + (b ω / β) ^ 3 + (c ω / γ) ^ 3) =
        α * β * γ / 3 / α ^ 3 * a ω ^ 3 + α * β * γ / 3 / β ^ 3 * b ω ^ 3 +
        α * β * γ / 3 / γ ^ 3 * c ω ^ 3 := by
      rw [div_pow, div_pow, div_pow]; ring
    rwa [e1, e2] at k'
  refine (avg_mono hpt).trans ?_
  rw [avg_add, avg_add, avg_const_mul, avg_const_mul, avg_const_mul]
  have g : ∀ t : ℝ, 0 < t → α * β * γ / 3 / t ^ 3 * (t ^ 3 * Q) = α * β * γ / 3 * Q := by
    intro t ht; field_simp
  have k1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ α * β * γ / 3 / α ^ 3 by positivity)
  have k2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ α * β * γ / 3 / β ^ 3 by positivity)
  have k3 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ α * β * γ / 3 / γ ^ 3 by positivity)
  rw [g α hα] at k1
  rw [g β hβ] at k2
  rw [g γ hγ] at k3
  linarith

end maximal

end HilbertUmdAllExponents.Dyadic
