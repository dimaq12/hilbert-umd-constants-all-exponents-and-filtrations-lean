import HilbertUmdAllExponents.Dyadic.Transform

/-!
# A concave function attached to dyadic martingale transforms

An estimate for all transforms of dyadic martingales with values in a Banach space `E` produces a
function on `E × E` which is concave in all directions `(d, ε d)` with `|ε| = 1`, dominates
`‖y‖^p - C^p ‖x‖^p` and is not positive at the origin.  The idea goes back to D. L. Burkholder.
-/

set_option linter.unusedSectionVars false

open Finset
open HilbertUmdAllExponents.Dyadic

namespace HilbertUmdAllExponents

/-- The estimate with constant `C` in `L^p` for all transforms of dyadic martingales by
deterministic scalars of modulus one. -/
def DyadicBound (p : ℝ) (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] (C : ℝ) : Prop :=
  ∀ (n : ℕ) (ε : ℕ → 𝕜), (∀ k, ‖ε k‖ = 1) → ∀ f : Cube n → E,
    avg (fun ω => ‖trans ε f ω‖ ^ p) ≤ C ^ p * avg fun ω => ‖f ω - avg f‖ ^ p

section Reach

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]

/-- The mean values of `V` along the zigzag martingales with the given list of signs, started at
`(x, y)`. -/
def reach (V : E → E → ℝ) : List 𝕜 → E → E → Set ℝ
  | [], x, y => {V x y}
  | ε :: l, x, y => {c | ∃ d : E, ∃ a ∈ reach V l (x + d) (y + ε • d),
      ∃ b ∈ reach V l (x - d) (y - ε • d), c = (a + b) / 2}

/-- Further steps can be inserted, since a step may be zero. -/
theorem reach_mono (V : E → E → ℝ) {l l' : List 𝕜} (h : l.Sublist l') :
    ∀ x y : E, reach V l x y ⊆ reach V l' x y := by
  induction h with
  | slnil => exact fun _ _ => subset_rfl
  | cons ε _ ih =>
    intro x y a ha
    exact ⟨0, a, by simpa using ih x y ha, a, by simpa using ih x y ha, by ring⟩
  | cons_cons ε _ ih =>
    rintro x y _ ⟨d, a, ha, b, hb, rfl⟩
    exact ⟨d, a, ih _ _ ha, b, ih _ _ hb, rfl⟩

theorem reach_neg {V : E → E → ℝ} (hV : ∀ x y, V (-x) (-y) = V x y) :
    ∀ (l : List 𝕜) (x y : E) (c : ℝ), c ∈ reach V l x y → c ∈ reach V l (-x) (-y)
  | [], x, y, c, h => by
    have h : c = V x y := h
    exact h.trans (hV x y).symm
  | ε :: l, x, y, c, ⟨d, a, ha, b, hb, h⟩ => by
    refine ⟨-d, a, ?_, b, ?_, h⟩
    · have := reach_neg hV l _ _ a ha
      rwa [neg_add, neg_add, ← smul_neg] at this
    · have := reach_neg hV l _ _ b hb
      rwa [neg_sub', neg_sub', ← smul_neg] at this

/-- The mean values are attained by functions on the dyadic cube. -/
theorem reach_cube (V : E → E → ℝ) : ∀ (l : List 𝕜) (x y : E) (c : ℝ), c ∈ reach V l x y →
    ∃ f : Cube l.length → E, avg f = x ∧
      c = avg fun ω => V (f ω) (y + trans (fun k => l.getD k 1) f ω)
  | [], x, y, c, h => by
    have h : c = V x y := h
    refine ⟨fun _ => x, avg_const x, ?_⟩
    have e : ∀ ω : Cube 0, trans (fun k => ([] : List 𝕜).getD k 1) (fun _ : Cube 0 => x) ω = 0 :=
      fun ω => by simp [Dyadic.trans]
    change c = avg fun ω : Cube 0 => V x (y + trans (fun k => ([] : List 𝕜).getD k 1) (fun _ => x) ω)
    simp only [e, add_zero]
    rw [avg_const, h]
  | ε :: l, x, y, c, ⟨d, a, ha, b, hb, h⟩ => by
    obtain ⟨f, hf, rfl⟩ := reach_cube V l _ _ a ha
    obtain ⟨g, hg, rfl⟩ := reach_cube V l _ _ b hb
    set F : Cube (l.length + 1) → E := fun ω => if ω 0 then f (Fin.tail ω) else g (Fin.tail ω) with hF
    have F1 : ∀ ω : Cube l.length, F (Fin.cons true ω) = f ω := fun ω => by simp [hF]
    have F2 : ∀ ω : Cube l.length, F (Fin.cons false ω) = g ω := fun ω => by simp [hF]
    have hx : avg F = x := by
      rw [avg_succ]; simp only [F1, F2]
      rw [hf, hg]; module
    have e0 : (fun k => (ε :: l).getD (k + 1) 1) = fun k => l.getD k 1 := rfl
    have T1 : ∀ ω : Cube l.length, trans (fun k => (ε :: l).getD k 1) F (Fin.cons true ω) =
        ε • d + trans (fun k => l.getD k 1) f ω := fun ω => by
      rw [trans_cons, hx, e0]; simp only [F1]
      rw [hf, add_sub_cancel_left]; rfl
    have T2 : ∀ ω : Cube l.length, trans (fun k => (ε :: l).getD k 1) F (Fin.cons false ω) =
        -(ε • d) + trans (fun k => l.getD k 1) g ω := fun ω => by
      rw [trans_cons, hx, e0]; simp only [F2]
      rw [hg, sub_sub_cancel_left, smul_neg]; rfl
    refine ⟨F, hx, ?_⟩
    change c = avg fun ω : Cube (l.length + 1) => V (F ω) (y + trans (fun k => (ε :: l).getD k 1) F ω)
    rw [avg_succ, h]
    simp only [F1, F2, T1, T2, smul_eq_mul, ← add_assoc, ← sub_eq_add_neg]
    ring

end Reach

/-! ### The concave function -/

section Bellman

variable (p : ℝ) (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace 𝕜 E] (C : ℝ)

/-- The function `‖y‖^p - C^p ‖x‖^p`. -/
noncomputable def gain (x y : E) : ℝ := ‖y‖ ^ p - C ^ p * ‖x‖ ^ p

/-- All mean values of the gain along zigzag martingales started at `(x, y)`. -/
def gainSet (x y : E) : Set ℝ :=
  {c | ∃ l : List 𝕜, (∀ ε ∈ l, ‖ε‖ = 1) ∧ c ∈ reach (gain p C) l x y}

/-- The least upper bound of these mean values. -/
noncomputable def bellman (z : E × E) : ℝ := sSup (gainSet p 𝕜 C z.1 z.2)

variable {p 𝕜 C}

theorem gain_neg (x y : E) : gain p C (-x) (-y) = gain p C x y := by simp only [gain, norm_neg]

theorem gain_mem (x y : E) : gain p C x y ∈ gainSet p 𝕜 C x y := ⟨[], by simp, rfl⟩

theorem gainSet_zero_le (h : DyadicBound p 𝕜 E C) {c : ℝ} (hc : c ∈ gainSet p 𝕜 C (0 : E) 0) :
    c ≤ 0 := by
  obtain ⟨l, hl, hc⟩ := hc
  obtain ⟨f, hf, rfl⟩ := reach_cube _ l _ _ _ hc
  have hs : ∀ k, ‖l.getD k 1‖ = 1 := fun k => by
    rcases lt_or_ge k l.length with hk | hk
    · rw [List.getD_eq_getElem _ _ hk]; exact hl _ (List.getElem_mem hk)
    · rw [List.getD_eq_default _ _ hk, norm_one]
  have h1 := h l.length (fun k => l.getD k 1) hs f
  simp only [hf, sub_zero] at h1
  simp only [gain, zero_add]
  rw [avg_sub, avg_const_mul]
  linarith

/-- The upper bound, by two steps which lead from the origin to `(x, y)` and to `(y, x)`. -/
theorem gainSet_le (h : DyadicBound p 𝕜 E C) {x y : E} {c : ℝ} (hc : c ∈ gainSet p 𝕜 C x y) :
    c ≤ C ^ p * ‖y‖ ^ p - ‖x‖ ^ p := by
  obtain ⟨l, hl, hc⟩ := hc
  set d : E := (1 / 2 : ℝ) • (x + y) with hd
  set e : E := (1 / 2 : ℝ) • (x - y) with he
  have e1 : d + e = x := by rw [hd, he]; module
  have e2 : d - e = y := by rw [hd, he]; module
  have h1 : (c + gain p C y x) / 2 ∈ reach (gain p C) ((-1 : 𝕜) :: l) d d := by
    refine ⟨e, c, ?_, gain p C y x, ?_, rfl⟩
    · rwa [neg_one_smul, ← sub_eq_add_neg, e1, e2]
    · rw [neg_one_smul, sub_neg_eq_add, e1, e2]
      exact reach_mono _ (List.nil_sublist l) y x rfl
  have h2 := reach_neg gain_neg _ _ _ _ h1
  have h3 : (c + gain p C y x) / 2 ∈ gainSet p 𝕜 C (0 : E) 0 := by
    refine ⟨1 :: (-1) :: l, ?_, d, _, ?_, _, ?_, (add_self_div_two _).symm⟩
    · simp only [List.mem_cons]
      rintro ε (rfl | rfl | h)
      · exact norm_one
      · rw [norm_neg, norm_one]
      · exact hl ε h
    · rwa [zero_add, zero_add, one_smul]
    · rwa [zero_sub, zero_sub, one_smul]
  have h4 := gainSet_zero_le h h3
  simp only [gain] at h4
  linarith

theorem bddAbove_gainSet (h : DyadicBound p 𝕜 E C) (x y : E) : BddAbove (gainSet p 𝕜 C x y) :=
  ⟨_, fun _ hc => gainSet_le h hc⟩

theorem gain_le_bellman (h : DyadicBound p 𝕜 E C) (z : E × E) :
    gain p C z.1 z.2 ≤ bellman p 𝕜 C z :=
  le_csSup (bddAbove_gainSet h _ _) (gain_mem _ _)

theorem bellman_le (h : DyadicBound p 𝕜 E C) (z : E × E) :
    bellman p 𝕜 C z ≤ C ^ p * ‖z.2‖ ^ p - ‖z.1‖ ^ p :=
  csSup_le ⟨_, gain_mem _ _⟩ fun _ hc => gainSet_le h hc

/-- Concavity at midpoints in the directions `(d, ε d)`. -/
theorem bellman_midpoint (h : DyadicBound p 𝕜 E C) {ε : 𝕜} (hε : ‖ε‖ = 1) (z : E × E) (d : E) :
    (bellman p 𝕜 C (z + (d, ε • d)) + bellman p 𝕜 C (z - (d, ε • d))) / 2 ≤ bellman p 𝕜 C z := by
  have key : ∀ a ∈ gainSet p 𝕜 C (z.1 + d) (z.2 + ε • d),
      ∀ b ∈ gainSet p 𝕜 C (z.1 - d) (z.2 - ε • d), (a + b) / 2 ≤ bellman p 𝕜 C z := by
    rintro a ⟨l, hl, ha⟩ b ⟨l', hl', hb⟩
    refine le_csSup (bddAbove_gainSet h _ _) ⟨ε :: (l ++ l'), ?_, d, a, ?_, b, ?_, rfl⟩
    · simp only [List.mem_cons, List.mem_append]
      rintro ε' (rfl | h | h)
      · exact hε
      · exact hl _ h
      · exact hl' _ h
    · exact reach_mono _ (List.sublist_append_left l l') _ _ ha
    · exact reach_mono _ (List.sublist_append_right l l') _ _ hb
  have h1 : ∀ b ∈ gainSet p 𝕜 C (z.1 - d) (z.2 - ε • d),
      bellman p 𝕜 C (z + (d, ε • d)) ≤ 2 * bellman p 𝕜 C z - b := fun b hb =>
    csSup_le ⟨_, gain_mem _ _⟩ fun a ha => by linarith [key a ha b hb]
  have h2 : bellman p 𝕜 C (z - (d, ε • d)) ≤
      2 * bellman p 𝕜 C z - bellman p 𝕜 C (z + (d, ε • d)) :=
    csSup_le ⟨_, gain_mem _ _⟩ fun b hb => by linarith [h1 b hb]
  linarith

theorem abs_bellman_le (hp : 0 ≤ p) (hC : 0 ≤ C) (h : DyadicBound p 𝕜 E C) (z : E × E) :
    |bellman p 𝕜 C z| ≤ C ^ p * ‖z‖ ^ p := by
  have hc := Real.rpow_nonneg hC p
  have h1 := gain_le_bellman h z
  have h2 := bellman_le h z
  have a1 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (norm_fst_le z) hp) hc
  have a2 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (norm_snd_le z) hp) hc
  have a3 := Real.rpow_nonneg (norm_nonneg z.1) p
  have a4 := Real.rpow_nonneg (norm_nonneg z.2) p
  rw [gain] at h1
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem bellman_zero (hp : 0 < p) (h : DyadicBound p 𝕜 E C) : bellman p 𝕜 C (0 : E × E) ≤ 0 := by
  have := bellman_le h (0 : E × E)
  simpa [Real.zero_rpow hp.ne'] using this

end Bellman

/-! ### Midpoint concavity and continuity -/

/-- Growth of a midpoint concave function on the line. -/
theorem midpoint_step {ψ : ℝ → ℝ} (h : ∀ t s, (ψ (t + s) + ψ (t - s)) / 2 ≤ ψ t) (t s : ℝ) :
    ∀ k : ℕ, (ψ (t + 2 ^ k * s) - ψ t) / 2 ^ k ≤ ψ (t + s) - ψ t
  | 0 => by simp
  | k + 1 => by
    refine le_trans ?_ (midpoint_step h t s k)
    have h1 := h (t + 2 ^ k * s) (2 ^ k * s)
    have e1 : t + 2 ^ k * s + 2 ^ k * s = t + 2 ^ (k + 1) * s := by ring
    have e2 : t + 2 ^ k * s - 2 ^ k * s = t := by ring
    rw [e1, e2] at h1
    rw [pow_succ, ← div_div, div_right_comm]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [pow_succ] at h1
    linarith

theorem abs_midpoint_step {ψ : ℝ → ℝ} (h : ∀ t s, (ψ (t + s) + ψ (t - s)) / 2 ≤ ψ t) {M : ℝ} (k : ℕ)
    (hM : ∀ t, |t| ≤ 2 ^ k + 1 → |ψ t| ≤ M) : |ψ 1 - ψ 0| ≤ 2 * M / 2 ^ k := by
  have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have a1 := midpoint_step h 0 1 k
  have a2 := midpoint_step h 1 (-1) k
  have b0 := abs_le.1 (hM 0 (by rw [abs_zero]; linarith))
  have b1 := abs_le.1 (hM 1 (by rw [abs_one]; linarith))
  have b2 := abs_le.1 (hM (0 + 2 ^ k * 1) (by rw [zero_add, mul_one, abs_of_pos] <;> linarith))
  have b3 := abs_le.1 (hM (1 + 2 ^ k * (-1)) (by rw [abs_le]; constructor <;> linarith))
  have c1 : -(2 * M / 2 ^ k) ≤ (ψ (0 + 2 ^ k * 1) - ψ 0) / 2 ^ k := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have c2 : -(2 * M / 2 ^ k) ≤ (ψ (1 + 2 ^ k * (-1)) - ψ 1) / 2 ^ k := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [show (0 : ℝ) + 1 = 1 from zero_add 1] at a1
  rw [show (1 : ℝ) + -1 = 0 by norm_num] at a2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A continuous midpoint concave function is concave. -/
theorem concaveOn_of_midpoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → ℝ}
    (hc : Continuous g) (h : ∀ x d, (g (x + d) + g (x - d)) / 2 ≤ g x) : ConcaveOn ℝ Set.univ g := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  set φ : ℝ → ℝ := fun t => g (x + t • (y - x)) - ((1 - t) * g x + t * g y) with hφ
  have hφc : Continuous φ := by fun_prop
  have h0 : φ 0 = 0 := by simp [hφ]
  have h1 : φ 1 = 0 := by simp [hφ]
  have hm : ∀ t s, (φ (t + s) + φ (t - s)) / 2 ≤ φ t := fun t s => by
    have := h (x + t • (y - x)) (s • (y - x))
    rw [show x + t • (y - x) + s • (y - x) = x + (t + s) • (y - x) by module,
      show x + t • (y - x) - s • (y - x) = x + (t - s) • (y - x) by module] at this
    simp only [hφ]; linarith
  have key : 0 ≤ φ b := by
    by_contra hneg
    push Not at hneg
    have hbI : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨b, hbI⟩ hφc.continuousOn
    have hm0 : φ t₀ < 0 := (hmin hbI).trans_lt hneg
    have hK : IsCompact (Set.Icc (0 : ℝ) 1 ∩ φ ⁻¹' {φ t₀}) :=
      isCompact_Icc.inter_right (isClosed_singleton.preimage hφc)
    obtain ⟨t₁, ⟨ht₁, hφ₁⟩, hleast⟩ := hK.exists_isLeast ⟨t₀, ht₀, rfl⟩
    have hφ₁ : φ t₁ = φ t₀ := hφ₁
    have p0 : t₁ ≠ 0 := fun h => by rw [h, h0] at hφ₁; linarith
    have p1 : t₁ ≠ 1 := fun h => by rw [h, h1] at hφ₁; linarith
    have q0 : 0 < t₁ := lt_of_le_of_ne ht₁.1 p0.symm
    have q1 : t₁ < 1 := lt_of_le_of_ne ht₁.2 p1
    set s := min t₁ (1 - t₁) with hs
    have s0 : 0 < s := lt_min q0 (by linarith)
    have s1 : s ≤ t₁ := min_le_left _ _
    have s2 : s ≤ 1 - t₁ := min_le_right _ _
    have i1 : t₁ + s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have i2 : t₁ - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have j1 : φ t₀ ≤ φ (t₁ + s) := hmin i1
    have j2 : φ t₀ ≤ φ (t₁ - s) := hmin i2
    have j3 := hm t₁ s
    have j4 : φ (t₁ - s) = φ t₀ := by linarith
    have := hleast ⟨i2, j4⟩
    linarith
  have ea : a = 1 - b := by linarith
  have e : a • x + b • y = x + b • (y - x) := by rw [ea]; module
  rw [e]
  simp only [smul_eq_mul, hφ] at key ⊢
  rw [ea]; linarith

section Continuity

variable {p : ℝ} {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace 𝕜 E] {C : ℝ}

theorem continuous_bellman (hp : 0 ≤ p) (hC : 0 ≤ C) (h : DyadicBound p 𝕜 E C) :
    Continuous (bellman (E := E) p 𝕜 C) := by
  set G := bellman (E := E) p 𝕜 C with hG
  -- midpoint concavity along the two diagonals
  have hdir : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ (z : E × E) (d : E) (t s : ℝ),
      (G (z + (t + s) • (d, σ • d)) + G (z + (t - s) • (d, σ • d))) / 2 ≤
        G (z + t • (d, σ • d)) := by
    intro σ hσ z d t s
    obtain ⟨ε, hε, hεσ⟩ : ∃ ε : 𝕜, ‖ε‖ = 1 ∧ ∀ v : E, ε • v = σ • v := by
      rcases hσ with rfl | rfl
      · exact ⟨1, norm_one, fun v => by rw [one_smul, one_smul]⟩
      · exact ⟨-1, by rw [norm_neg, norm_one], fun v => by rw [neg_one_smul, neg_one_smul]⟩
    have := bellman_midpoint h hε (z + t • (d, σ • d)) (s • d)
    rw [hεσ] at this
    have e : ((s • d, σ • s • d) : E × E) = s • (d, σ • d) := by
      rw [Prod.smul_mk, smul_comm]
    rw [e] at this
    rwa [add_smul, sub_smul, ← add_assoc, ← add_sub_assoc]
  refine Metric.continuous_iff.2 fun z ε hε => ?_
  set M : ℝ := C ^ p * (‖z‖ + 1) ^ p with hM
  have hball : ∀ w : E × E, ‖w - z‖ ≤ 1 → |G w| ≤ M := fun w hw => by
    refine (abs_bellman_le hp hC h w).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) ?_ hp) (Real.rpow_nonneg hC p))
    have := norm_add_le z (w - z)
    rw [add_sub_cancel] at this; linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 4 * M / 2 ^ k < ε := by
    have ht : Filter.Tendsto (fun k : ℕ => 4 * M * (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (4 * M)
    obtain ⟨k, hk⟩ := (ht.eventually_lt_const hε).exists
    refine ⟨k, ?_⟩
    rwa [one_div, inv_pow, ← div_eq_mul_inv] at hk
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨1 / (2 ^ k + 2), by positivity, fun w hw => ?_⟩
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hw
  set r := ‖w - z‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  set a : E := (1 / 2 : ℝ) • ((w - z).1 + (w - z).2) with ha
  set b : E := (1 / 2 : ℝ) • ((w - z).1 - (w - z).2) with hb
  have na : ‖((a, (1 : ℝ) • a) : E × E)‖ ≤ r := by
    rw [one_smul, Prod.norm_mk, max_self, ha, norm_smul]
    have := norm_add_le (w - z).1 (w - z).2
    have h3 := norm_fst_le (w - z)
    have h4 := norm_snd_le (w - z)
    rw [Real.norm_of_nonneg (by norm_num)]; linarith
  have nb : ‖((b, (-1 : ℝ) • b) : E × E)‖ ≤ r := by
    rw [neg_one_smul, Prod.norm_mk, norm_neg, max_self, hb, norm_smul]
    have := norm_sub_le (w - z).1 (w - z).2
    have h3 := norm_fst_le (w - z)
    have h4 := norm_snd_le (w - z)
    rw [Real.norm_of_nonneg (by norm_num)]; linarith
  set u : E × E := z + (a, (1 : ℝ) • a) with hu
  have hw' : w = u + (b, (-1 : ℝ) • b) := by
    have h5 : w = z + (w - z) := by abel
    rw [hu, add_assoc]
    conv_lhs => rw [h5]
    congr 1
    ext
    · simp only [Prod.mk_add_mk, ha, hb]; module
    · simp only [Prod.mk_add_mk, ha, hb]; module
  have s1 : |G u - G z| ≤ 2 * M / 2 ^ k := by
    have := abs_midpoint_step (ψ := fun t => G (z + t • (a, (1 : ℝ) • a)))
      (fun t s => hdir 1 (Or.inl rfl) z a t s) (M := M) k fun t ht => hball _ (by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have := mul_le_mul ht na (norm_nonneg _) (by positivity)
        linarith)
    simpa only [one_smul, zero_smul, add_zero, hu] using this
  have s2 : |G w - G u| ≤ 2 * M / 2 ^ k := by
    have := abs_midpoint_step (ψ := fun t => G (u + t • (b, (-1 : ℝ) • b)))
      (fun t s => hdir (-1) (Or.inr rfl) u b t s) (M := M) k fun t ht => hball _ (by
        have e : u + t • (b, (-1 : ℝ) • b) - z = (a, (1 : ℝ) • a) + t • (b, (-1 : ℝ) • b) := by
          rw [hu]; abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        have := mul_le_mul ht nb (norm_nonneg _) (by positivity)
        linarith)
    rw [hw']
    simpa only [one_smul, zero_smul, add_zero] using this
  rw [Real.dist_eq]
  have e : G w - G z = (G w - G u) + (G u - G z) := by ring
  rw [e]
  refine (abs_add_le _ _).trans_lt (lt_of_le_of_lt (add_le_add s2 s1) (lt_of_le_of_lt (le_of_eq ?_) hk))
  ring

/-- Concavity in the directions `(d, ε d)`. -/
theorem concaveOn_bellman (hp : 0 ≤ p) (hC : 0 ≤ C) (h : DyadicBound p 𝕜 E C) {ε : 𝕜} (hε : ‖ε‖ = 1)
    (z : E × E) : ConcaveOn ℝ Set.univ fun d : E => bellman p 𝕜 C (z + (d, ε • d)) := by
  refine concaveOn_of_midpoint ((continuous_bellman hp hC h).comp (by fun_prop)) fun x d => ?_
  have := bellman_midpoint h hε (z + (x, ε • x)) d
  have e1 : z + (x, ε • x) + (d, ε • d) = z + (x + d, ε • (x + d)) := by
    rw [smul_add, add_assoc, ← Prod.mk_add_mk]
  have e2 : z + (x, ε • x) - (d, ε • d) = z + (x - d, ε • (x - d)) := by
    rw [smul_sub, add_sub_assoc, ← Prod.mk_sub_mk]
  rwa [e1, e2] at this

end Continuity

end HilbertUmdAllExponents
