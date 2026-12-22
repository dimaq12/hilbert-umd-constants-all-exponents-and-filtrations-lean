import HilbertUmdAllExponents.Dyadic.Davis

/-!
# Doob's inequality in `L³` and the vector-valued square function estimate in `L^{3/2}`
-/

open Finset

namespace HilbertUmdAllExponents.Dyadic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The auxiliary function `3 m² (m - 3 w / 2)`. -/
noncomputable def doobU (w m : ℝ) : ℝ := 3 * m ^ 2 * (m - 3 / 2 * w)

theorem doobU_max_le {w m : ℝ} (hm : 0 ≤ m) : doobU w (max m w) ≤ doobU w m := by
  rcases le_total w m with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h]
    unfold doobU
    nlinarith [mul_nonneg (sq_nonneg (w - m)) (by linarith : 0 ≤ w + 2 * m)]

theorem avg_doobU_le : ∀ {n : ℕ} (g : Cube n → ℝ) (_ : ∀ ω, 0 ≤ g ω) {m : ℝ} (_ : avg g ≤ m),
    avg (fun ω => doobU (g ω) (runMax m g ω)) ≤ doobU (avg g) m
  | 0, g, _, m, _ => by
    rw [avg_zero_dim _ default, avg_zero_dim g default]; simp [runMax]
  | n + 1, g, hg, m, hm => by
    have hm0 : 0 ≤ m := (avg_nonneg hg).trans hm
    set w : Bool → ℝ := fun b => avg fun η => g (Fin.cons b η) with hw
    have hbr : ∀ b, avg (fun ω : Cube n => doobU (g (Fin.cons b ω)) (runMax m g (Fin.cons b ω))) ≤
        doobU (w b) m := by
      intro b
      have h := avg_doobU_le (fun η => g (Fin.cons b η)) (fun _ => hg _) (m := max m (w b))
        (le_max_right _ _)
      refine (le_of_eq ?_).trans (h.trans (doobU_max_le hm0))
      refine congrArg avg (funext fun ω => ?_)
      simp only [runMax, Fin.cons_zero, Fin.tail_cons]
      rfl
    have h1 := hbr true
    have h2 := hbr false
    have hgs : avg g = 1 / 2 * (w true + w false) := by rw [avg_succ, smul_eq_mul]
    rw [avg_succ, smul_eq_mul, hgs]
    have e : doobU (1 / 2 * (w true + w false)) m =
        1 / 2 * (doobU (w true) m + doobU (w false) m) := by unfold doobU; ring
    rw [e]; linarith

/-- **Doob's inequality in `L³`** with the constant `3/2`. -/
theorem doob_three {n : ℕ} (g : Cube n → ℝ) (hg : ∀ ω, 0 ≤ g ω) :
    avg (fun ω => maxFun g ω ^ 3) ≤ 27 / 8 * avg (fun ω => g ω ^ 3) := by
  have h := avg_doobU_le g hg le_rfl
  have h0 : doobU (avg g) (avg g) ≤ 0 := by
    have hw : 0 ≤ avg g := avg_nonneg hg
    unfold doobU
    nlinarith [pow_nonneg hw 3]
  have hpt : ∀ ω, maxFun g ω ^ 3 - 27 / 8 * g ω ^ 3 ≤ doobU (g ω) (runMax (avg g) g ω) := by
    intro ω
    rw [runMax_avg]
    have hgm : g ω ≤ maxFun g ω := by
      rw [← runMax_avg]
      have := condAvg_le_runMax g le_rfl ω n le_rfl
      rwa [condAvg_self] at this
    have hm : 0 ≤ maxFun g ω := (hg ω).trans hgm
    unfold doobU
    nlinarith [mul_nonneg (sq_nonneg (maxFun g ω - 3 / 2 * g ω))
      (by linarith [hg ω] : 0 ≤ 2 * maxFun g ω + 3 / 2 * g ω)]
  have h1 := (avg_mono hpt).trans (h.trans h0)
  rw [avg_sub, avg_const_mul] at h1
  linarith

theorem avg_holder {n : ℕ} (F G : Cube n → ℝ) (hF : ∀ ω, 0 ≤ F ω) (hG : ∀ ω, 0 ≤ G ω) :
    avg (fun ω => F ω * G ω) ≤
      avg (fun ω => F ω ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) * avg (fun ω => G ω ^ 3) ^ (1 / 3 : ℝ) := by
  have hpq : Real.HolderConjugate (3 / 2) 3 := by
    rw [Real.holderConjugate_iff]; norm_num
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq (f := F) (g := G) (fun ω _ => hF ω)
    (fun ω _ => hG ω)
  have h3 : ∀ ω, G ω ^ (3 : ℝ) = G ω ^ 3 := fun ω => by
    rw [← Real.rpow_natCast]; norm_num
  simp only [h3] at h
  set c : ℝ := ((2 : ℝ) ^ n)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hs1 : 0 ≤ ∑ ω, F ω ^ (3 / 2 : ℝ) := sum_nonneg fun ω _ => Real.rpow_nonneg (hF ω) _
  have hs2 : 0 ≤ ∑ ω, G ω ^ 3 := sum_nonneg fun ω _ => pow_nonneg (hG ω) _
  have hcc : c ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) = c := by
    rw [← Real.rpow_add hc0]; norm_num
  unfold avg
  simp only [smul_eq_mul, ← hc]
  rw [Real.mul_rpow hc0.le hs1, Real.mul_rpow hc0.le hs2]
  have e : (1 : ℝ) / (3 / 2) = 2 / 3 := by norm_num
  rw [e] at h
  calc c * ∑ ω, F ω * G ω
      ≤ c * ((∑ ω, F ω ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) * (∑ ω, G ω ^ 3) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left h hc0.le
    _ = (c ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ)) *
        ((∑ ω, F ω ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) * (∑ ω, G ω ^ 3) ^ (1 / 3 : ℝ)) := by rw [hcc]
    _ = _ := by ring

/-- **Square function estimate in `L^{3/2}(ℓ¹)`.**  For every finite family of functions on the
dyadic cube, `‖(f_j)‖_{L^{3/2}(ℓ¹)} ≤ 3√2 ‖(S f_j)‖_{L^{3/2}(ℓ¹)}`. -/
theorem norm_le_sqFun {n d : ℕ} (f : Fin d → Cube n → E) :
    avg (fun ω => (∑ j, ‖f j ω‖) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
      3 * Real.sqrt 2 * avg (fun ω => (∑ j, sqFun (f j) ω) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  set F : Cube n → ℝ := fun ω => ∑ j, ‖f j ω‖ with hF
  set G : Cube n → ℝ := fun ω => ∑ j, sqFun (f j) ω with hG
  set g : Cube n → ℝ := fun ω => Real.sqrt (F ω) with hg
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω => sum_nonneg fun _ _ => norm_nonneg _
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω => sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => Real.sqrt_nonneg _
  have hM0 : ∀ ω, 0 ≤ maxFun g ω := fun ω => by
    have := condAvg_le_runMax g le_rfl ω n le_rfl
    rw [condAvg_self, runMax_avg] at this
    exact (hg0 ω).trans this
  have e1 : ∀ ω, F ω * g ω = F ω ^ (3 / 2 : ℝ) := fun ω => by
    simp only [hg]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (hF0 ω) (by norm_num)]; norm_num
  have e2 : ∀ ω, g ω ^ 3 = F ω ^ (3 / 2 : ℝ) := fun ω => by
    rw [← e1]
    have := Real.sq_sqrt (hF0 ω)
    simp only [hg]
    rw [pow_succ, this]
  set L := avg fun ω => F ω ^ (3 / 2 : ℝ) with hL
  set A := avg fun ω => G ω ^ (3 / 2 : ℝ) with hA
  have hL0 : 0 ≤ L := avg_nonneg fun ω => Real.rpow_nonneg (hF0 ω) _
  have hA0 : 0 ≤ A := avg_nonneg fun ω => Real.rpow_nonneg (hG0 ω) _
  have h1 : L ≤ 2 * Real.sqrt 2 * avg (fun ω => G ω * maxFun g ω) := by
    calc L = ∑ j, avg (fun ω => ‖f j ω‖ * g ω) := by
          rw [hL, ← avg_sum]
          congr 1; funext ω
          rw [← e1, hF, sum_mul]
      _ ≤ ∑ j, 2 * Real.sqrt 2 * avg (fun ω => sqFun (f j) ω * maxFun g ω) :=
          sum_le_sum fun j _ => weighted_davis (f j) g hg0
      _ = 2 * Real.sqrt 2 * avg (fun ω => G ω * maxFun g ω) := by
          rw [← mul_sum, ← avg_sum]
          congr 2; funext ω
          rw [hG, sum_mul]
  have h2 := avg_holder G (maxFun g) hG0 hM0
  have h3 : avg (fun ω => maxFun g ω ^ 3) ^ (1 / 3 : ℝ) ≤ 3 / 2 * L ^ (1 / 3 : ℝ) := by
    have h4 := doob_three g hg0
    simp only [e2] at h4
    calc avg (fun ω => maxFun g ω ^ 3) ^ (1 / 3 : ℝ) ≤ (27 / 8 * L) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (avg_nonneg fun ω => pow_nonneg (hM0 ω) 3) h4 (by norm_num)
      _ = 3 / 2 * L ^ (1 / 3 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hL0]
          congr 1
          rw [show (27 / 8 : ℝ) = (3 / 2) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hA23 : 0 ≤ A ^ (2 / 3 : ℝ) := Real.rpow_nonneg hA0 _
  have h5 : L ≤ 3 * Real.sqrt 2 * A ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) := by
    calc L ≤ 2 * Real.sqrt 2 * (A ^ (2 / 3 : ℝ) * (3 / 2 * L ^ (1 / 3 : ℝ))) := by
          refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity))
          exact mul_le_mul_of_nonneg_left h3 hA23
      _ = _ := by ring
  rcases hL0.eq_or_lt with h6 | h6
  · rw [← h6, Real.zero_rpow (by norm_num)]; positivity
  · have h7 : 0 < L ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos h6 _
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h5) h7
    rw [← Real.rpow_add h6]; norm_num

end HilbertUmdAllExponents.Dyadic
