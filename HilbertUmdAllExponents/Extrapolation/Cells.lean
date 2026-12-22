import HilbertUmdAllExponents.Dyadic.Extrapolation

/-!
# Averages over the dyadic subintervals

The averages of a continuous function over the `2^n` equal subintervals of an interval are regarded as
a function on the dyadic cube.  If the mean oscillations of the function are controlled, then so is
its norm in `L^q`.
-/

open MeasureTheory Set Filter
open HilbertUmdAllExponents.Dyadic
open scoped ENNReal NNReal Topology

namespace HilbertUmdAllExponents.Extrapolation

theorem add_rpow_le_two_mul {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 1 ≤ q) :
    (u + v) ^ q ≤ 2 ^ (q - 1) * (u ^ q + v ^ q) := by
  lift u to ℝ≥0 using hu
  lift v to ℝ≥0 using hv
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow u v hq

/-- The left end point of a dyadic subinterval of `[a, a + L]`. -/
noncomputable def cellPt : (n : ℕ) → ℝ → ℝ → Cube n → ℝ
  | 0, a, _, _ => a
  | n + 1, a, L, ω => cellPt n (if ω 0 then a + L / 2 else a) (L / 2) (Fin.tail ω)

theorem cell_subset : ∀ (n : ℕ) (a L : ℝ) (ω : Cube n), 0 < L →
    Ioo (cellPt n a L ω) (cellPt n a L ω + L / 2 ^ n) ⊆ Ioo a (a + L)
  | 0, a, L, _, _ => by simp [cellPt]
  | n + 1, a, L, ω, hL => by
    have h := cell_subset n (if ω 0 then a + L / 2 else a) (L / 2) (Fin.tail ω) (half_pos hL)
    have e : L / 2 ^ (n + 1) = L / 2 / 2 ^ n := by rw [pow_succ]; field_simp
    rw [cellPt, e]
    refine h.trans fun x hx => ?_
    split_ifs at hx
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact ⟨hx.1, by linarith [hx.2]⟩

/-- A lower bound for an integral by its values on the subintervals. -/
theorem sum_cells {Φ : ℝ → ℝ≥0∞} : ∀ (n : ℕ) (a L : ℝ), 0 < L → ∀ F : Cube n → ℝ, (∀ ω, 0 ≤ F ω) →
    (∀ ω, ∀ x ∈ Ioo (cellPt n a L ω) (cellPt n a L ω + L / 2 ^ n), ENNReal.ofReal (F ω) ≤ Φ x) →
    ENNReal.ofReal (L * avg F) ≤ ∫⁻ x in Ioo a (a + L), Φ x
  | 0, a, L, hL, F, _, h => by
    have h0 := h default
    simp only [cellPt, pow_zero, div_one] at h0
    calc ENNReal.ofReal (L * avg F) = ∫⁻ _ in Ioo a (a + L), ENNReal.ofReal (F default) := by
          rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_mul hL.le, mul_comm,
            avg_zero_dim F default]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo h0
  | n + 1, a, L, hL, F, hF, h => by
    have e : L / 2 ^ (n + 1) = L / 2 / 2 ^ n := by rw [pow_succ]; field_simp
    have h1 := sum_cells n (a + L / 2) (L / 2) (half_pos hL) (fun ω => F (Fin.cons true ω)) (fun ω => hF _)
      fun ω x hx => h (Fin.cons true ω) x (by
        rw [cellPt, e]; simpa only [Fin.cons_zero, ite_true, Fin.tail_cons] using hx)
    have h2 := sum_cells n a (L / 2) (half_pos hL) (fun ω => F (Fin.cons false ω)) (fun ω => hF _)
      fun ω x hx => h (Fin.cons false ω) x (by
        rw [cellPt, e]; simpa only [Fin.cons_zero, Bool.false_eq_true, ite_false, Fin.tail_cons] using hx)
    have n1 : 0 ≤ avg fun ω : Cube n => F (Fin.cons true ω) := avg_nonneg fun ω => hF _
    have n2 : 0 ≤ avg fun ω : Cube n => F (Fin.cons false ω) := avg_nonneg fun ω => hF _
    have hd : Disjoint (Ioo (a + L / 2) (a + L / 2 + L / 2)) (Ioo a (a + L / 2)) :=
      Set.disjoint_left.2 fun x hx hx' => by linarith [hx.1, hx'.2]
    rw [avg_succ, smul_eq_mul, show ∀ u v : ℝ, L * (1 / 2 * (u + v)) = L / 2 * u + L / 2 * v from
      fun u v => by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (add_le_add h1 h2).trans ?_
    rw [← lintegral_union measurableSet_Ioo hd]
    refine lintegral_mono_set ?_
    rintro x (hx | hx)
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact ⟨hx.1, by linarith [hx.2]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The mean value over `[a, a + L]`. -/
noncomputable def mean (h : ℝ → E) (a L : ℝ) : E := L⁻¹ • ∫ x in a..(a + L), h x

/-- The mean values over the dyadic subintervals. -/
noncomputable def cellAvg (h : ℝ → E) : (n : ℕ) → ℝ → ℝ → Cube n → E
  | 0, a, L, _ => mean h a L
  | n + 1, a, L, ω => cellAvg h n (if ω 0 then a + L / 2 else a) (L / 2) (Fin.tail ω)

theorem cellAvg_true (h : ℝ → E) (n : ℕ) (a L : ℝ) (ω : Cube n) :
    cellAvg h (n + 1) a L (Fin.cons true ω) = cellAvg h n (a + L / 2) (L / 2) ω := by
  simp only [cellAvg, Fin.cons_zero, ite_true, Fin.tail_cons]

theorem cellAvg_false (h : ℝ → E) (n : ℕ) (a L : ℝ) (ω : Cube n) :
    cellAvg h (n + 1) a L (Fin.cons false ω) = cellAvg h n a (L / 2) ω := by
  simp only [cellAvg, Fin.cons_zero, Bool.false_eq_true, ite_false, Fin.tail_cons]

theorem mean_halves {h : ℝ → E} (hc : Continuous h) (a L : ℝ) :
    (1 / 2 : ℝ) • (mean h (a + L / 2) (L / 2) + mean h a (L / 2)) = mean h a L := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a (a + L / 2))
    (hc.intervalIntegrable (a + L / 2) (a + L)) (μ := volume)
  rw [mean, mean, mean, ← h1, show a + L / 2 + L / 2 = a + L by ring, ← smul_add, smul_smul,
    show (1 / 2 : ℝ) * (L / 2)⁻¹ = L⁻¹ by rw [inv_div]; field_simp, add_comm]

theorem avg_cellAvg {h : ℝ → E} (hc : Continuous h) : ∀ (n : ℕ) (a L : ℝ),
    avg (cellAvg h n a L) = mean h a L
  | 0, a, L => avg_zero_dim _ default
  | n + 1, a, L => by
    rw [avg_succ]; simp only [cellAvg_true, cellAvg_false]
    rw [show (avg fun ω => cellAvg h n (a + L / 2) (L / 2) ω) = _ from avg_cellAvg hc n _ _,
      show (avg fun ω => cellAvg h n a (L / 2) ω) = _ from avg_cellAvg hc n _ _, mean_halves hc]

theorem mean_sub_const {h : ℝ → E} (hc : Continuous h) {L : ℝ} (hL : 0 < L) (a : ℝ) (c : E) :
    mean (fun x => h x - c) a L = mean h a L - c := by
  rw [mean, mean, intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_sub, smul_smul,
    add_sub_cancel_left, inv_mul_cancel₀ hL.ne', one_smul]

theorem norm_mean_le {h : ℝ → E} {L : ℝ} (hL : 0 < L) (a : ℝ) :
    ‖mean h a L‖ ≤ mean (fun x => ‖h x‖) a L := by
  rw [mean, mean, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm (by linarith))
    (inv_nonneg.2 hL.le)

theorem mean_norm_nonneg (h : ℝ → E) {L : ℝ} (hL : 0 < L) (a : ℝ) : 0 ≤ mean (fun x => ‖h x‖) a L :=
  (norm_nonneg (mean h a L)).trans (norm_mean_le hL a)

theorem avg_norm_cellAvg_sub {h : ℝ → E} (hc : Continuous h) (c : E) : ∀ (n : ℕ) (a L : ℝ), 0 < L →
    avg (fun ω => ‖cellAvg h n a L ω - c‖) ≤ mean (fun x => ‖h x - c‖) a L
  | 0, a, L, hL => by
    rw [avg_zero_dim _ default]
    change ‖mean h a L - c‖ ≤ _
    rw [← mean_sub_const hc hL]; exact norm_mean_le hL a
  | n + 1, a, L, hL => by
    have hc' : Continuous fun x => ‖h x - c‖ := (hc.sub continuous_const).norm
    rw [avg_succ, ← mean_halves hc']
    simp only [cellAvg_true, cellAvg_false, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (avg_norm_cellAvg_sub hc c n _ _ (half_pos hL))
      (avg_norm_cellAvg_sub hc c n _ _ (half_pos hL))) (by norm_num)

/-- The oscillations of the averages are controlled by those of the function. -/
theorem osc_cellAvg {h : ℝ → E} (hc : Continuous h) {P : ℝ → ℝ → Prop}
    (hP : ∀ a L, 0 < L → ∀ x ∈ Ioo a (a + L), P (mean (fun y => ‖h y - mean h a L‖) a L) x)
    (hPm : ∀ u v x, u ≤ v → P v x → P u x) :
    ∀ (n : ℕ) (a L : ℝ), 0 < L → ∀ k ≤ n, ∀ ω : Cube n,
      ∀ x ∈ Ioo (cellPt n a L ω) (cellPt n a L ω + L / 2 ^ n),
        P (condAvg k (fun η => ‖cellAvg h n a L η - condAvg k (cellAvg h n a L) ω‖) ω) x
  | n, a, L, hL, 0, _, ω, x, hx => by
    rw [condAvg_zero, condAvg_zero, avg_cellAvg hc]
    exact hPm _ _ _ (avg_norm_cellAvg_sub hc _ n a L hL) (hP a L hL x (cell_subset n a L ω hL hx))
  | 0, _, _, _, k + 1, hk, _, _, _ => absurd hk (by omega)
  | n + 1, a, L, hL, k + 1, hk, ω, x, hx => by
    obtain ⟨b, ω, rfl⟩ : ∃ b ω', ω = Fin.cons b ω' := ⟨ω 0, Fin.tail ω, by simp⟩
    have e : L / 2 ^ (n + 1) = L / 2 / 2 ^ n := by rw [pow_succ]; field_simp
    rw [condAvg_succ, condAvg_succ]
    cases b
    · simp only [cellAvg_false]
      refine osc_cellAvg hc hP hPm n a (L / 2) (half_pos hL) k (by omega) ω x ?_
      rw [cellPt, e] at hx
      simpa only [Fin.cons_zero, Bool.false_eq_true, ite_false, Fin.tail_cons] using hx
    · simp only [cellAvg_true]
      refine osc_cellAvg hc hP hPm n (a + L / 2) (L / 2) (half_pos hL) k (by omega) ω x ?_
      rw [cellPt, e] at hx
      simpa only [Fin.cons_zero, ite_true, Fin.tail_cons] using hx

/-- The integral of a power is controlled by the averages, up to the oscillation on the small
intervals. -/
theorem integral_rpow_le_cells {h : ℝ → E} (hc : Continuous h) {q ε : ℝ} (hq : 0 ≤ q) :
    ∀ (n : ℕ) (a L : ℝ), 0 < L →
    (∀ x ∈ Icc a (a + L), ∀ y ∈ Icc a (a + L), |x - y| ≤ L / 2 ^ n → ‖h x - h y‖ ≤ ε) →
    ∫ x in a..(a + L), ‖h x‖ ^ q ≤ L * avg fun ω => (‖cellAvg h n a L ω‖ + ε) ^ q
  | 0, a, L, hL, hε => by
    rw [avg_zero_dim _ default]
    change _ ≤ L * (‖mean h a L‖ + ε) ^ q
    have hcq : Continuous fun x => ‖h x‖ ^ q := hc.norm.rpow_const fun _ => Or.inr hq
    have key : ∀ x ∈ Icc a (a + L), ‖h x‖ ^ q ≤ (‖mean h a L‖ + ε) ^ q := fun x hx => by
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq
      have h1 : ‖mean h a L - h x‖ ≤ ε := by
        rw [← mean_sub_const hc hL, mean, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le)]
        have h2 : ‖∫ y in a..(a + L), (h y - h x)‖ ≤ ε * |a + L - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => by
            rw [uIoc_of_le (by linarith)] at hy
            have hy' : y ∈ Icc a (a + L) := ⟨hy.1.le, hy.2⟩
            refine hε y hy' x hx ?_
            rw [pow_zero, div_one, abs_le]
            constructor <;> linarith [hx.1, hx.2, hy'.1, hy'.2]
        rw [add_sub_cancel_left, abs_of_pos hL] at h2
        rw [inv_mul_le_iff₀ hL]; linarith
      have h3 := norm_sub_norm_le (h x) (mean h a L)
      rw [norm_sub_rev] at h3
      linarith
    calc ∫ x in a..(a + L), ‖h x‖ ^ q ≤ ∫ _ in a..(a + L), (‖mean h a L‖ + ε) ^ q :=
          intervalIntegral.integral_mono_on (by linarith) (hcq.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) key
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
  | n + 1, a, L, hL, hε => by
    have hcq : Continuous fun x => ‖h x‖ ^ q := hc.norm.rpow_const fun _ => Or.inr hq
    have e : L / 2 ^ (n + 1) = L / 2 / 2 ^ n := by rw [pow_succ]; field_simp
    rw [e] at hε
    have h1 := integral_rpow_le_cells hc hq n (a + L / 2) (L / 2) (half_pos hL) fun x hx y hy hxy =>
      hε x ⟨by linarith [hx.1], by linarith [hx.2]⟩ y ⟨by linarith [hy.1], by linarith [hy.2]⟩ hxy
    have h2 := integral_rpow_le_cells hc hq n a (L / 2) (half_pos hL) fun x hx y hy hxy =>
      hε x ⟨hx.1, by linarith [hx.2]⟩ y ⟨hy.1, by linarith [hy.2]⟩ hxy
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcq.intervalIntegrable a (a + L / 2))
      (hcq.intervalIntegrable (a + L / 2) (a + L)), avg_succ]
    simp only [cellAvg_true, cellAvg_false, smul_eq_mul]
    rw [show a + L / 2 + L / 2 = a + L by ring] at h1
    linarith

/-- **The norm in `L^q` on an interval is controlled by the mean oscillations.** -/
theorem integral_rpow_le_of_oscillation {h : ℝ → E} (hc : Continuous h) {q : ℝ} (hq : 1 < q)
    {Φ : ℝ → ℝ≥0∞} {B : ℝ} (hB : 0 ≤ B) (hΦ : ∫⁻ x, Φ x ≤ ENNReal.ofReal B)
    (hosc : ∀ a L, 0 < L → ∀ x ∈ Ioo a (a + L),
      ENNReal.ofReal (mean (fun y => ‖h y - mean h a L‖) a L ^ q) ≤ Φ x) (a : ℝ) {L : ℝ} (hL : 0 < L) :
    ∫ x in a..(a + L), ‖h x‖ ^ q ≤ 2 ^ (q - 1) * ((8 * q) ^ q * B + L * ‖mean h a L‖ ^ q) := by
  have hq0 : 0 < q := by linarith
  set c := mean h a L with hcdef
  have key : ∀ ε : ℝ, 0 < ε → ∫ x in a..(a + L), ‖h x‖ ^ q ≤
      2 ^ (q - 1) * ((8 * q) ^ q * B + L * (‖c‖ + ε) ^ q) := by
    intro ε hε
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff_le.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn (s := Icc a (a + L))) ε hε
    obtain ⟨n, hn⟩ : ∃ n : ℕ, L / 2 ^ n ≤ δ := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (L / δ) (one_lt_two (α := ℝ))
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ hδ] at hn
      rw [div_le_iff₀ (by positivity)]; linarith
    have h1 := integral_rpow_le_cells hc hq0.le n a L hL (ε := ε) fun x hx y hy hxy => by
      have := hu x hx y hy (by rw [Real.dist_eq]; exact hxy.trans hn)
      rwa [dist_eq_norm] at this
    set y := cellAvg h n a L with hy
    set osc : ℕ → Cube n → ℝ := fun k ω => condAvg k (fun η => ‖y η - condAvg k y ω‖) ω with hoscdef
    have osc0 : ∀ k ω, 0 ≤ osc k ω := fun k ω => avg_nonneg fun η => norm_nonneg _
    set s : Cube n → ℝ := fun ω => (Finset.range (n + 1)).sup' ⟨0, by simp⟩ fun k => osc k ω with hs
    have hs1 : ∀ k ≤ n, ∀ ω, osc k ω ≤ s ω := fun k hk ω =>
      Finset.le_sup' (fun k => osc k ω) (Finset.mem_range.2 (by omega))
    have hs0 : ∀ ω, 0 ≤ s ω := fun ω => (osc0 0 ω).trans (hs1 0 (Nat.zero_le _) ω)
    have ay : avg (fun ω => y ω - c) = 0 := by
      rw [avg_vsub, avg_const, hy, avg_cellAvg hc, hcdef, sub_self]
    have h2 := avg_rpow_of_oscillation (N := fun x : E => ‖x‖) norm_nonneg norm_add_le
      (fun f => norm_avg_le f) hq (fun ω => y ω - c) s ay hs0 fun k hk ω => by
        refine le_trans (le_of_eq ?_) (hs1 k hk ω)
        have : condAvg k (fun ω => y ω - c) ω = condAvg k y ω - c := by
          have := avg_vsub (fun η => y (splice k ω η)) fun _ => c
          rw [avg_const] at this
          exact this
        simp only [this, sub_sub_sub_cancel_right, hoscdef]
    have h3 : ENNReal.ofReal (L * avg fun ω => s ω ^ q) ≤ ENNReal.ofReal B := by
      refine (sum_cells (Φ := Φ) n a L hL (fun ω => s ω ^ q) (fun ω => Real.rpow_nonneg (hs0 ω) _)
        fun ω x hx => ?_).trans ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hΦ)
      obtain ⟨k, hk, hks⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (n + 1)) ⟨0, by simp⟩
        fun k => osc k ω
      have hk := Finset.mem_range.1 hk
      have h4 := osc_cellAvg hc (P := fun u x => ENNReal.ofReal ((max u 0) ^ q) ≤ Φ x)
        (fun a L hL x hx => by
          rw [max_eq_left]
          · exact hosc a L hL x hx
          · exact mean_norm_nonneg _ hL a)
        (fun u v x huv hv => (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_right _ _)
          (max_le_max_right 0 huv) hq0.le)).trans hv) n a L hL k (by omega) ω x hx
      rw [max_eq_left (osc0 k ω)] at h4
      change ENNReal.ofReal (((Finset.range (n + 1)).sup' _ fun k => osc k ω) ^ q) ≤ Φ x
      rw [hks]; exact h4
    have h3' : L * avg (fun ω => s ω ^ q) ≤ B := (ENNReal.ofReal_le_ofReal_iff hB).1 h3
    have a0 : 0 ≤ avg fun ω => ‖y ω - c‖ ^ q := avg_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
    have b0 : 0 ≤ avg fun ω => s ω ^ q := avg_nonneg fun ω => Real.rpow_nonneg (hs0 ω) _
    have h5 : avg (fun ω => ‖y ω - c‖ ^ q) ≤ (8 * q) ^ q * avg fun ω => s ω ^ q := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg a0 _) h2 hq0.le
      rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg b0 _), ← Real.rpow_mul a0,
        ← Real.rpow_mul b0, one_div_mul_cancel hq0.ne', Real.rpow_one, Real.rpow_one] at this
    have h6 : avg (fun ω => (‖y ω‖ + ε) ^ q) ≤
        2 ^ (q - 1) * (avg (fun ω => ‖y ω - c‖ ^ q) + (‖c‖ + ε) ^ q) := by
      have h7 : ∀ ω, (‖y ω‖ + ε) ^ q ≤ 2 ^ (q - 1) * (‖y ω - c‖ ^ q + (‖c‖ + ε) ^ q) := fun ω => by
        refine le_trans (Real.rpow_le_rpow (by positivity) ?_ hq0.le)
          (add_rpow_le_two_mul (norm_nonneg _) (by positivity) hq.le)
        have := norm_sub_norm_le (y ω) c
        linarith
      have h8 := avg_mono h7
      rwa [avg_const_mul, avg_add, avg_const] at h8
    refine h1.trans ((mul_le_mul_of_nonneg_left h6 hL.le).trans ?_)
    have h9 : L * avg (fun ω => ‖y ω - c‖ ^ q) ≤ (8 * q) ^ q * B := by
      calc _ ≤ L * ((8 * q) ^ q * avg fun ω => s ω ^ q) := mul_le_mul_of_nonneg_left h5 hL.le
        _ = (8 * q) ^ q * (L * avg fun ω => s ω ^ q) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3' (by positivity)
    have h10 : (0 : ℝ) ≤ 2 ^ (q - 1) := by positivity
    have := mul_le_mul_of_nonneg_left (add_le_add_left h9 (L * (‖c‖ + ε) ^ q)) h10
    refine le_trans (le_of_eq ?_) this
    ring
  have hlim : Tendsto (fun ε : ℝ => 2 ^ (q - 1) * ((8 * q) ^ q * B + L * (‖c‖ + ε) ^ q)) (𝓝[>] 0)
      (𝓝 (2 ^ (q - 1) * ((8 * q) ^ q * B + L * (‖c‖ + 0) ^ q))) := by
    have hcont : Continuous fun ε : ℝ => 2 ^ (q - 1) * ((8 * q) ^ q * B + L * (‖c‖ + ε) ^ q) :=
      continuous_const.mul (continuous_const.add (continuous_const.mul
        ((continuous_const.add continuous_id).rpow_const fun _ => Or.inr hq0.le)))
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε

end HilbertUmdAllExponents.Extrapolation
