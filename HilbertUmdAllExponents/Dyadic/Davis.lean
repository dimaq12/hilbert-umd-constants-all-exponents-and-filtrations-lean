import HilbertUmdAllExponents.Dyadic.Cube

/-!
# A weighted Davis inequality for dyadic martingales

For a function `f` on the dyadic cube with values in a real inner product space and a weight
`g ≥ 0`, the mean of `‖f‖ g` is at most `2√2` times the mean of `S(f) g*`.

The proof uses the function
`V(x, S, w, m) = w (‖x‖² + S²)^{1/2} - √2 S (w² / m + m)`,
which decreases on average along the martingale.
-/

open Finset

namespace HilbertUmdAllExponents.Dyadic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The auxiliary function of the weighted inequality. -/
noncomputable def davisV (x : E) (S w m : ℝ) : ℝ :=
  w * Real.sqrt (‖x‖ ^ 2 + S ^ 2) - Real.sqrt 2 * (S * (w ^ 2 / m + m))

theorem sqrt_sq_add_le (a b s : ℝ) :
    Real.sqrt (a ^ 2 + s ^ 2) ≤ Real.sqrt (b ^ 2 + s ^ 2) + |a - b| := by
  have hB := Real.sqrt_nonneg (b ^ 2 + s ^ 2)
  have hB2 := Real.sq_sqrt (show 0 ≤ b ^ 2 + s ^ 2 by positivity)
  have hb : |b| ≤ Real.sqrt (b ^ 2 + s ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg s])
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : b * (a - b) ≤ |b| * |a - b| := by rw [← abs_mul]; exact le_abs_self _
  have h2 := mul_le_mul_of_nonneg_right hb (abs_nonneg (a - b))
  have h3 := sq_abs (a - b)
  nlinarith

/-- The weight part of the one-step estimate. -/
theorem weight_step {w₁ w₂ m : ℝ} (hm : 0 < m) (hw : (w₁ + w₂) / 2 ≤ m) :
    2 * (((w₁ + w₂) / 2) ^ 2 / m + m) + ((w₁ - w₂) / 2) ^ 2 / m ≤
      (w₁ ^ 2 / max m w₁ + max m w₁) + (w₂ ^ 2 / max m w₂ + max m w₂) := by
  have hbase : ∀ w : ℝ, w ≤ m → w ^ 2 / max m w + max m w = w ^ 2 / m + m := fun w h => by
    rw [max_eq_left h]
  have hbig : ∀ w : ℝ, m < w → w ^ 2 / max m w + max m w = w ^ 2 / m + m - (w - m) ^ 2 / m := by
    intro w h
    have hw0 : 0 < w := hm.trans h
    rw [max_eq_right h.le]
    field_simp; ring
  have hsum : w₁ ^ 2 / m + w₂ ^ 2 / m =
      2 * (((w₁ + w₂) / 2) ^ 2 / m) + 2 * (((w₁ - w₂) / 2) ^ 2 / m) := by ring
  have hone : ∀ t : ℝ, 0 ≤ t → t ≤ |(w₁ - w₂) / 2| → t ^ 2 / m ≤ ((w₁ - w₂) / 2) ^ 2 / m := by
    intro t h0 ht
    have := pow_le_pow_left₀ h0 ht 2
    rw [sq_abs] at this
    exact div_le_div_of_nonneg_right this hm.le
  have he : 0 ≤ ((w₁ - w₂) / 2) ^ 2 / m := by positivity
  rcases le_or_gt w₁ m with h1 | h1 <;> rcases le_or_gt w₂ m with h2 | h2
  · rw [hbase _ h1, hbase _ h2]; linarith
  · have := hone (w₂ - m) (by linarith) ((by linarith : w₂ - m ≤ -((w₁ - w₂) / 2)).trans
      (neg_le_abs _))
    rw [hbase _ h1, hbig _ h2]; linarith
  · have := hone (w₁ - m) (by linarith) ((by linarith : w₁ - m ≤ (w₁ - w₂) / 2).trans
      (le_abs_self _))
    rw [hbig _ h1, hbase _ h2]; linarith
  · linarith

set_option maxHeartbeats 1000000 in
/-- The one-step estimate. -/
theorem davisV_step (x₁ x₂ : E) {S w₁ w₂ m : ℝ} (_hS : 0 ≤ S) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂)
    (hw : (w₁ + w₂) / 2 ≤ m) {S' : ℝ}
    (hS' : S' = Real.sqrt (S ^ 2 + ‖(1 / 2 : ℝ) • (x₁ - x₂)‖ ^ 2)) :
    davisV x₁ S' w₁ (max m w₁) + davisV x₂ S' w₂ (max m w₂) ≤
      2 * davisV ((1 / 2 : ℝ) • (x₁ + x₂)) S ((w₁ + w₂) / 2) m := by
  rcases (show 0 ≤ m by linarith).eq_or_lt with hm | hm
  · obtain rfl : w₁ = 0 := by linarith
    obtain rfl : w₂ = 0 := by linarith
    simp [davisV, ← hm]
  set δ := ‖(1 / 2 : ℝ) • (x₁ - x₂)‖ with hδ
  set x := (1 / 2 : ℝ) • (x₁ + x₂) with hx
  set w := (w₁ + w₂) / 2 with hwdef
  set e := (w₁ - w₂) / 2 with hedef
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hw0 : 0 ≤ w := by positivity
  have hS'0 : 0 ≤ S' := hS' ▸ Real.sqrt_nonneg _
  have hS'2 : S' ^ 2 = S ^ 2 + δ ^ 2 := by rw [hS', Real.sq_sqrt (by positivity)]
  have hSS' : S ≤ S' := by nlinarith [sq_nonneg δ]
  have hpar : ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * δ ^ 2 := by
    have h := parallelogram_law_with_norm ℝ x₁ x₂
    rw [hx, hδ, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith
  have hdiff : |‖x₁‖ - ‖x₂‖| ≤ 2 * δ := by
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [hδ, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
  set A₁ := Real.sqrt (‖x₁‖ ^ 2 + S' ^ 2) with hA₁
  set A₂ := Real.sqrt (‖x₂‖ ^ 2 + S' ^ 2) with hA₂
  set A := Real.sqrt (‖x‖ ^ 2 + S ^ 2) with hA
  have hA₁2 : A₁ ^ 2 = ‖x₁‖ ^ 2 + S' ^ 2 := Real.sq_sqrt (by positivity)
  have hA₂2 : A₂ ^ 2 = ‖x₂‖ ^ 2 + S' ^ 2 := Real.sq_sqrt (by positivity)
  have hA2 : A ^ 2 = ‖x‖ ^ 2 + S ^ 2 := Real.sq_sqrt (by positivity)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hSA : S ≤ A := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
  have hd12 : |A₁ - A₂| ≤ 2 * δ := by
    have a1 : A₁ ≤ A₂ + |‖x₁‖ - ‖x₂‖| := sqrt_sq_add_le ‖x₁‖ ‖x₂‖ S'
    have a2 : A₂ ≤ A₁ + |‖x₂‖ - ‖x₁‖| := sqrt_sq_add_le ‖x₂‖ ‖x₁‖ S'
    rw [abs_sub_comm] at a2
    rw [abs_le]; constructor <;> linarith
  -- the mean of the two square roots
  set D := S' - S with hD
  have hD0 : 0 ≤ D := by linarith
  have hδD : δ ^ 2 = D * (S' + S) := by rw [hD]; linarith [hS'2]
  have hmean : A₁ + A₂ ≤ 2 * (A + 2 * D) := by
    have h1 : (A₁ + A₂) ^ 2 ≤ (2 * (A + 2 * D)) ^ 2 := by
      have h2 : (A₁ + A₂) ^ 2 ≤ 2 * (A₁ ^ 2 + A₂ ^ 2) := by nlinarith [sq_nonneg (A₁ - A₂)]
      have h3 : A₁ ^ 2 + A₂ ^ 2 = 2 * A ^ 2 + 4 * δ ^ 2 := by
        rw [hA₁2, hA₂2, hA2, hS'2]; linarith
      have h4 : S' = S + D := by rw [hD]; ring
      have h5 : δ ^ 2 ≤ 2 * A * D + D ^ 2 := by
        rw [hδD, h4]; nlinarith [mul_le_mul_of_nonneg_right hSA hD0]
      nlinarith [sq_nonneg D]
    exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
  -- the cross term
  set c := Real.sqrt 2 with hc
  have hc2 : c * c = 2 := Real.mul_self_sqrt (by norm_num)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hcross : |e| * δ ≤ c / 2 * (m * D) + c * (S' * (e ^ 2 / (2 * m))) := by
    have h1 : 0 ≤ c / 2 * (m * D) + c * (S' * (e ^ 2 / (2 * m))) := by positivity
    refine (abs_le_of_sq_le_sq' ?_ h1).2
    have h2 : (|e| * δ) ^ 2 ≤ 4 * (c / 2 * (m * D)) * (c * (S' * (e ^ 2 / (2 * m)))) := by
      have h3 : 4 * (c / 2 * (m * D)) * (c * (S' * (e ^ 2 / (2 * m)))) = e ^ 2 * (2 * S' * D) := by
        have h4 : m * (e ^ 2 / (2 * m)) = e ^ 2 / 2 := by field_simp
        linear_combination 2 * (m * D * S' * (e ^ 2 / (2 * m))) * hc2 + 4 * D * S' * h4
      rw [h3, mul_pow, sq_abs, hδD]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg e)
      linarith [mul_le_mul_of_nonneg_left hSS' hD0]
    refine h2.trans ?_
    linarith [sq_nonneg (c / 2 * (m * D) - c * (S' * (e ^ 2 / (2 * m))))]
  have hwt : 2 * (w ^ 2 / m + m) + e ^ 2 / m ≤
      (w₁ ^ 2 / max m w₁ + max m w₁) + (w₂ ^ 2 / max m w₂ + max m w₂) := weight_step hm hw
  have hF : 4 * w + c * m ≤ 2 * (c * (w ^ 2 / m + m)) := by
    have hy : w ^ 2 / m * m = w ^ 2 := div_mul_cancel₀ _ hm.ne'
    have h : c * (m - c * w) ^ 2 = m * (2 * (c * (w ^ 2 / m + m)) - (4 * w + c * m)) := by
      linear_combination (c * w ^ 2 - 2 * w * m) * hc2 - 2 * c * hy
    have h' : 0 ≤ m * (2 * (c * (w ^ 2 / m + m)) - (4 * w + c * m)) := by rw [← h]; positivity
    linarith [(mul_nonneg_iff_of_pos_left hm).1 h']
  have h6 : w₁ * A₁ + w₂ * A₂ = w * (A₁ + A₂) + e * (A₁ - A₂) := by
    rw [hwdef, hedef]; ring
  have h7 : e * (A₁ - A₂) ≤ |e| * (2 * δ) := by
    calc e * (A₁ - A₂) ≤ |e * (A₁ - A₂)| := le_abs_self _
      _ = |e| * |A₁ - A₂| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hd12 (abs_nonneg e)
  have h8 := mul_le_mul_of_nonneg_left hmean hw0
  have h9 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwt hS'0) hc0
  have h10 := mul_le_mul_of_nonneg_left hF hD0
  have h11 : S' * (e ^ 2 / (2 * m)) * 2 = S' * (e ^ 2 / m) := by field_simp
  have h12 : S' = S + D := by rw [hD]; ring
  unfold davisV
  rw [← hA₁, ← hA₂, ← hA]
  set F := w ^ 2 / m + m
  set F₁ := w₁ ^ 2 / max m w₁ + max m w₁
  set F₂ := w₂ ^ 2 / max m w₂ + max m w₂
  set G := e ^ 2 / m
  have h14 : c * (S' * F) = c * (S * F) + D * (c * F) := by rw [h12]; ring
  have h16 : c * (S' * (e ^ 2 / (2 * m))) * 2 = c * (S' * G) := by rw [mul_assoc, h11]
  linarith

/-- The function `V` decreases on average along the martingale. -/
theorem avg_davisV_le : ∀ {n : ℕ} (f : Cube n → E) (g : Cube n → ℝ) (_ : ∀ ω, 0 ≤ g ω) {S m : ℝ}
    (_ : 0 ≤ S) (_ : avg g ≤ m),
    avg (fun ω => davisV (f ω) (runSq S f ω) (g ω) (runMax m g ω)) ≤
      davisV (avg f) S (avg g) m
  | 0, f, g, _, S, m, _, _ => by
    rw [avg_zero_dim _ default, avg_zero_dim f default, avg_zero_dim g default]
    simp [runSq, runMax]
  | n + 1, f, g, hg, S, m, hS, hm => by
    have hgs := avg_succ g
    rw [smul_eq_mul] at hgs
    set x : Bool → E := fun b => avg fun η => f (Fin.cons b η) with hx
    set w : Bool → ℝ := fun b => avg fun η => g (Fin.cons b η) with hw
    have hw0 : ∀ b, 0 ≤ w b := fun b => avg_nonneg fun _ => hg _
    have hfs : avg f = (1 / 2 : ℝ) • (x true + x false) := avg_succ f
    have hinc : ∀ b, ‖x b - avg f‖ = ‖(1 / 2 : ℝ) • (x true - x false)‖ := by
      intro b
      cases b
      · rw [hfs, ← norm_neg]; congr 1; module
      · rw [hfs]; congr 1; module
    set S' := Real.sqrt (S ^ 2 + ‖(1 / 2 : ℝ) • (x true - x false)‖ ^ 2) with hS'
    have hbr : ∀ b, avg (fun ω : Cube n => davisV (f (Fin.cons b ω)) (runSq S f (Fin.cons b ω))
        (g (Fin.cons b ω)) (runMax m g (Fin.cons b ω))) ≤ davisV (x b) S' (w b) (max m (w b)) := by
      intro b
      have h := avg_davisV_le (fun η => f (Fin.cons b η)) (fun η => g (Fin.cons b η))
        (fun _ => hg _) (S := S') (m := max m (w b)) (Real.sqrt_nonneg _) (le_max_right _ _)
      refine le_trans (le_of_eq ?_) h
      congr 1; funext ω
      have e : ‖avg (fun η : Cube n => f (Fin.cons b η)) - avg f‖ =
        ‖(1 / 2 : ℝ) • (x true - x false)‖ := hinc b
      simp only [runSq, runMax, Fin.cons_zero, Fin.tail_cons, e]
      rfl
    have hstep := davisV_step (x true) (x false) (S := S) (w₁ := w true) (w₂ := w false) (m := m)
      hS (hw0 _) (hw0 _) (by
        have : avg g = (w true + w false) / 2 := by rw [hgs]; simp only [hw]; ring
        linarith) hS'
    rw [avg_succ, hfs, hgs, smul_eq_mul]
    have e : (1 / 2 : ℝ) * (avg (fun ω => g (Fin.cons true ω)) + avg fun ω => g (Fin.cons false ω)) =
        (w true + w false) / 2 := by simp only [hw]; ring
    rw [e]
    have := hbr true
    have := hbr false
    linarith

/-- **Weighted Davis inequality.**  For `f` with values in a real inner product space and `g ≥ 0`
on the dyadic cube, `E ‖f‖ g ≤ 2√2 E S(f) g*`. -/
theorem weighted_davis {n : ℕ} (f : Cube n → E) (g : Cube n → ℝ) (hg : ∀ ω, 0 ≤ g ω) :
    avg (fun ω => ‖f ω‖ * g ω) ≤
      2 * Real.sqrt 2 * avg (fun ω => sqFun f ω * maxFun g ω) := by
  have hc0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have h := avg_davisV_le f g hg (S := ‖avg f‖) (m := avg g) (norm_nonneg _) le_rfl
  have h0 : davisV (avg f) ‖avg f‖ (avg g) (avg g) ≤ 0 := by
    have hw : 0 ≤ avg g := avg_nonneg hg
    have hx : 0 ≤ ‖avg f‖ := norm_nonneg _
    have h1 : Real.sqrt (‖avg f‖ ^ 2 + ‖avg f‖ ^ 2) = Real.sqrt 2 * ‖avg f‖ := by
      rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq hx]
    have h2 : 0 ≤ Real.sqrt 2 * (‖avg f‖ * (avg g ^ 2 / avg g)) := by positivity
    unfold davisV
    rw [h1]
    linarith
  have hpt : ∀ ω, ‖f ω‖ * g ω - 2 * Real.sqrt 2 * (sqFun f ω * maxFun g ω) ≤
      davisV (f ω) (runSq ‖avg f‖ f ω) (g ω) (runMax (avg g) g ω) := by
    intro ω
    rw [runSq_avg, runMax_avg]
    have hS : 0 ≤ sqFun f ω := Real.sqrt_nonneg _
    have hgm : g ω ≤ maxFun g ω := by
      rw [← runMax_avg]
      have := condAvg_le_runMax g le_rfl ω n le_rfl
      rwa [condAvg_self] at this
    have hm : 0 ≤ maxFun g ω := (hg ω).trans hgm
    have h1 : ‖f ω‖ ≤ Real.sqrt (‖f ω‖ ^ 2 + sqFun f ω ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (sqFun f ω)])
    have h2 : g ω ^ 2 / maxFun g ω ≤ maxFun g ω := by
      refine div_le_of_le_mul₀ hm hm ?_
      linarith [pow_le_pow_left₀ (hg ω) hgm 2, sq (maxFun g ω)]
    unfold davisV
    have h3 := mul_le_mul_of_nonneg_left h1 (hg ω)
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hS) hc0
    linarith
  have h1 := (avg_mono hpt).trans (h.trans h0)
  rw [avg_sub, avg_const_mul] at h1
  linarith

end HilbertUmdAllExponents.Dyadic
