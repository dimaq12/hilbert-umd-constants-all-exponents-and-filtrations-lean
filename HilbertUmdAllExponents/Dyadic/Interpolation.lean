import HilbertUmdAllExponents.Dyadic.Energy
import Mathlib.Analysis.Complex.Hadamard

/-!
# From the cubic energy estimate to `L²`

The cubic energy estimate gives bounds for the antisymmetric summation operator composed with a
martingale transform, first from `L³(ℓ¹)` to `L³(ℓ^∞)`, then by antisymmetry from `L^{3/2}(ℓ¹)` to
`L^{3/2}(ℓ^∞)`.  The three lines theorem yields the bound from `L²(ℓ¹)` to `L²(ℓ^∞)`.

The passage from the energy estimate to the bound on `L³` for non-negative functions follows Lemma 3.2
of E. Lorist and J. van Neerven, arXiv:2609.10444.
-/

open Finset ComplexConjugate

namespace HilbertUmdAllExponents.Dyadic

section kOp

theorem kOp_map {V V' : Type*} [AddCommGroup V] [AddCommGroup V'] (L : V →+ V') :
    ∀ {n : ℕ} (x : Cube n → V) (i : Cube n), kOp (fun j => L (x j)) i = L (kOp x i)
  | 0, _, _ => (map_zero L).symm
  | n + 1, x, i => by
    simp only [kOp]
    rw [kOp_map L, map_add]
    split_ifs <;> simp only [map_sum, map_neg]

theorem kOp_add {V : Type*} [AddCommGroup V] : ∀ {n : ℕ} (x y : Cube n → V) (i : Cube n),
    kOp (fun j => x j + y j) i = kOp x i + kOp y i
  | 0, _, _, _ => (add_zero 0).symm
  | n + 1, x, y, i => by
    simp only [kOp]
    rw [kOp_add]
    split_ifs
    · rw [sum_add_distrib]; abel
    · rw [sum_add_distrib]; abel

theorem kOp_smul {n : ℕ} (c : ℂ) (x : Cube n → ℂ) (i : Cube n) :
    kOp (fun j => c * x j) i = c * kOp x i :=
  kOp_map (AddMonoidHom.mulLeft c) x i

/-- The summation matrix as a linear map. -/
noncomputable def kLin (n : ℕ) : (Cube n → ℂ) →ₗ[ℂ] (Cube n → ℂ) where
  toFun x := kOp x
  map_add' x y := funext fun i => kOp_add x y i
  map_smul' c x := funext fun i => kOp_smul c x i

/-- The summation matrix is antisymmetric. -/
theorem sum_mul_kOp : ∀ {n : ℕ} (x y : Cube n → ℂ),
    ∑ i, y i * kOp x i = -∑ i, x i * kOp y i
  | 0, _, _ => by simp [kOp]
  | n + 1, x, y => by
    rw [sum_cube_succ, sum_cube_succ (fun i => x i * kOp y i)]
    simp only [kOp_cons_true, kOp_cons_false, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
      ← sum_mul]
    rw [sum_mul_kOp, sum_mul_kOp (fun j => x (Fin.cons false j))]
    ring

end kOp

section
variable {m n : ℕ}

theorem trans_apply (lam : ℕ → ℂ) (f : Cube m → Cube n → ℂ) (ω : Cube m) (i : Cube n) :
    trans lam f ω i = trans lam (fun η => f η i) ω :=
  (trans_map (LinearMap.proj (R := ℂ) (φ := fun _ : Cube n => ℂ) i) lam f ω).symm

theorem kOp_trans (lam : ℕ → ℂ) (f : Cube m → Cube n → ℂ) (ω : Cube m) (i : Cube n) :
    kOp (trans lam f ω) i = trans lam (fun η => kOp (f η) i) ω :=
  (trans_map ((LinearMap.proj (R := ℂ) (φ := fun _ : Cube n => ℂ) i).comp (kLin n)) lam f ω).symm

theorem bLevel_pos : 0 < bLevel := by
  have := cS_pos; have := cU_pos; unfold bLevel; positivity

theorem exists_norm_eq (x : Cube n → ℂ) : ∃ i, ‖x i‖ = ‖x‖ := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => ‖x i‖) univ_nonempty
  refine ⟨i, le_antisymm (norm_le_pi_norm x i) ?_⟩
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (mem_univ j)

theorem rtrans_smul (lam : ℕ → ℂ) (c : ℝ) (u : Cube m → ℝ) (ω : Cube m) :
    rtrans lam (fun η => c * u η) ω = c * rtrans lam u ω := by
  unfold rtrans; push_cast; exact trans_smul lam (c : ℂ) _ ω

/-- The energy estimate with an independent weight. -/
theorem weighted_energy {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1) (f g : Cube m → Cube n → ℝ)
    (hf : ∀ ω i, 0 ≤ f ω i) (hg : ∀ ω i, 0 ≤ g ω i) {Q : ℝ}
    (hF : avg (fun ω => (∑ i, f ω i) ^ 3) ≤ Q) (hG : avg (fun ω => (∑ i, g ω i) ^ 3) ≤ Q) :
    avg (fun ω => ∑ i, g ω i * ‖rtrans lam (fun η => kOp (f η) i) ω‖ ^ 2) ≤
      9 * (n * bLevel) * Q := by
  set φ : Cube m → Cube n → ℝ := fun ω i => f ω i + 1 / 3 * g ω i with hφ
  have hB : 0 ≤ (n : ℝ) * bLevel := mul_nonneg (Nat.cast_nonneg _) bLevel_pos.le
  have e1 := cubic_energy hl φ fun ω i => add_nonneg (hf ω i) (mul_nonneg (by norm_num) (hg ω i))
  have e2 := cubic_energy hl g hg
  have hΦ : avg (fun ω => (∑ i, φ ω i) ^ 3) ≤ 64 / 27 * Q := by
    have hpt : ∀ ω, (∑ i, φ ω i) ^ 3 ≤
        16 / 9 * (∑ i, f ω i) ^ 3 + 16 / 27 * (∑ i, g ω i) ^ 3 := by
      intro ω
      have : ∑ i, φ ω i = ∑ i, f ω i + 1 / 3 * ∑ i, g ω i := by
        rw [mul_sum, ← sum_add_distrib]
      rw [this]
      have a : 0 ≤ ∑ i, f ω i := sum_nonneg fun i _ => hf ω i
      have b : 0 ≤ ∑ i, g ω i := sum_nonneg fun i _ => hg ω i
      set x := ∑ i, f ω i
      set y := ∑ i, g ω i
      have : 0 ≤ (x - y) ^ 2 * (7 / 9 * x + 5 / 9 * y) := by positivity
      linarith
    refine (avg_mono hpt).trans ?_
    rw [avg_add, avg_const_mul, avg_const_mul]
    linarith
  have hpt : ∀ ω, ∑ i, g ω i * ‖rtrans lam (fun η => kOp (f η) i) ω‖ ^ 2 ≤
      27 / 8 * ∑ i, φ ω i * ‖rtrans lam (fun η => kOp (φ η) i) ω‖ ^ 2 +
        ∑ i, g ω i * ‖rtrans lam (fun η => kOp (g η) i) ω‖ ^ 2 := by
    intro ω
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have e : rtrans lam (fun η => kOp (φ η) i) ω = rtrans lam (fun η => kOp (f η) i) ω +
        ((1 / 3 : ℝ) : ℂ) * rtrans lam (fun η => kOp (g η) i) ω := by
      rw [← rtrans_smul, ← rtrans_add]
      congr 1; funext η
      rw [hφ, kOp_add]
      congr 1
      exact kOp_map (AddMonoidHom.mulLeft (1 / 3 : ℝ)) (g η) i
    set A := rtrans lam (fun η => kOp (f η) i) ω
    set C := rtrans lam (fun η => kOp (g η) i) ω
    set D := rtrans lam (fun η => kOp (φ η) i) ω
    have hA : ‖A‖ ≤ ‖D‖ + 1 / 3 * ‖C‖ := by
      have : A = D - ((1 / 3 : ℝ) : ℂ) * C := by rw [e]; ring
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hA2 : ‖A‖ ^ 2 ≤ 9 / 8 * ‖D‖ ^ 2 + ‖C‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hA 2
      linarith [sq_nonneg (‖D‖ - 8 / 3 * ‖C‖)]
    have h1 := mul_le_mul_of_nonneg_left hA2 (hg ω i)
    have h2 : g ω i ≤ 3 * φ ω i := by simp only [hφ]; linarith [hf ω i]
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖D‖)
    linarith
  refine (avg_mono hpt).trans ?_
  rw [avg_add, avg_const_mul]
  have h1 := mul_le_mul_of_nonneg_left hΦ hB
  have h2 := mul_le_mul_of_nonneg_left hG hB
  linarith

/-- The constant of the estimate in `L³` for non-negative functions. -/
noncomputable def cPos (n : ℕ) : ℝ := 3 * Real.sqrt (n * bLevel)

theorem cPos_nonneg (n : ℕ) : 0 ≤ cPos n := by unfold cPos; positivity

theorem cPos_sq (n : ℕ) : cPos n ^ 2 = 9 * (n * bLevel) := by
  unfold cPos
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) bLevel_pos.le)]; norm_num

theorem exists_cube_root {P : ℝ} (hP : 0 < P) : ∃ γ : ℝ, 0 < γ ∧ γ ^ 3 = P := by
  refine ⟨P ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos hP _, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le]; norm_num

/-- The estimate from `L³(ℓ¹)` to `L³(ℓ^∞)` for non-negative functions. -/
theorem sup_L3_pos {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1) (f : Cube m → Cube n → ℝ)
    (hf : ∀ ω i, 0 ≤ f ω i) :
    avg (fun ω => ‖fun i => rtrans lam (fun η => kOp (f η) i) ω‖ ^ 3) ≤
      cPos n ^ 3 * avg (fun ω => (∑ i, f ω i) ^ 3) := by
  set s : Cube m → ℝ := fun ω => ‖fun i => rtrans lam (fun η => kOp (f η) i) ω‖ with hs
  have hs0 : ∀ ω, 0 ≤ s ω := fun ω => norm_nonneg _
  set P := avg fun ω => s ω ^ 3
  set R := avg fun ω => (∑ i, f ω i) ^ 3
  have hc := cPos_nonneg n
  have hR : 0 ≤ R := avg_nonneg fun ω => pow_nonneg (sum_nonneg fun i _ => hf ω i) 3
  choose i₀ hi₀ using fun ω => exists_norm_eq fun i => rtrans lam (fun η => kOp (f η) i) ω
  have key : ∀ Q, 0 < Q → R ≤ Q → P ≤ cPos n ^ 3 * Q := by
    intro Q hQ hRQ
    rcases le_or_gt P 0 with hP | hP
    · exact hP.trans (by positivity)
    obtain ⟨γ, hγ, hγ3⟩ := exists_cube_root (div_pos hP hQ)
    have hPγ : P = γ ^ 3 * Q := by rw [hγ3]; field_simp
    have hsum : ∀ (ω : Cube m) (c : Cube n → ℝ),
        ∑ i, (if i = i₀ ω then γ⁻¹ * s ω else 0) * c i = γ⁻¹ * s ω * c (i₀ ω) := by
      intro ω c; simp [ite_mul]
    have hsum1 : ∀ ω : Cube m, ∑ i, (if i = i₀ ω then γ⁻¹ * s ω else 0) = γ⁻¹ * s ω := by
      intro ω; simp
    have h := weighted_energy hl f (fun ω i => if i = i₀ ω then γ⁻¹ * s ω else 0) hf
      (fun ω i => by
        split_ifs
        · exact mul_nonneg (inv_nonneg.2 hγ.le) (hs0 ω)
        · exact le_rfl) hRQ (by
        simp only [hsum1, mul_pow]
        rw [avg_const_mul]
        change γ⁻¹ ^ 3 * P ≤ Q
        rw [hPγ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hγ.ne', one_pow, one_mul])
    simp only [hsum, hi₀] at h
    have e : (fun ω => γ⁻¹ * s ω * s ω ^ 2) = fun ω => γ⁻¹ * s ω ^ 3 := by funext ω; ring
    have h' : avg (fun ω => γ⁻¹ * s ω * s ω ^ 2) ≤ 9 * (n * bLevel) * Q := h
    rw [e, avg_const_mul, ← cPos_sq] at h'
    change γ⁻¹ * P ≤ _ at h'
    rw [hPγ] at h' ⊢
    have h2 : γ ^ 2 * Q ≤ cPos n ^ 2 * Q := by
      calc γ ^ 2 * Q = γ⁻¹ * (γ ^ 3 * Q) := by field_simp
        _ ≤ _ := h'
    have h3 : γ ≤ cPos n := (sq_le_sq₀ hγ.le hc).1 (le_of_mul_le_mul_right h2 hQ)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ.le h3 3) hQ.le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc3 : 0 ≤ cPos n ^ 3 := pow_nonneg hc 3
  have h := key (R + ε / (cPos n ^ 3 + 1)) (by positivity) (by
    have : 0 < ε / (cPos n ^ 3 + 1) := by positivity
    linarith)
  refine h.trans ?_
  rw [mul_add]
  have : cPos n ^ 3 * (ε / (cPos n ^ 3 + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- The four non-negative parts of a complex number. -/
noncomputable def part (k : Fin 4) (z : ℂ) : ℝ :=
  match k with
  | 0 => max z.re 0
  | 1 => max (-z.re) 0
  | 2 => max z.im 0
  | 3 => max (-z.im) 0

theorem part_nonneg (k : Fin 4) (z : ℂ) : 0 ≤ part k z := by
  fin_cases k <;> exact le_max_right _ _

theorem max_neg_facts (x : ℝ) :
    max x 0 - max (-x) 0 = x ∧ max x 0 ^ 2 + max (-x) 0 ^ 2 = x ^ 2 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; constructor <;> ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; constructor <;> ring

theorem sum_part_sq (z : ℂ) : ∑ k, part k z ^ 2 = ‖z‖ ^ 2 := by
  rw [Fin.sum_univ_four, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h1 := (max_neg_facts z.re).2
  have h2 := (max_neg_facts z.im).2
  simp only [part]
  linarith

theorem part_decomp (z : ℂ) : z = (part 0 z : ℂ) - (part 1 z : ℂ) +
    Complex.I * ((part 2 z : ℂ) - (part 3 z : ℂ)) := by
  have h1 := (max_neg_facts z.re).1
  have h2 := (max_neg_facts z.im).1
  simp only [part]
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, h1, h2, mul_comm]
  exact (Complex.re_add_im z).symm

theorem sum_part_cube_le {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    ∑ k, (∑ i, part k (x i)) ^ 3 ≤ (∑ i, ‖x i‖) ^ 3 := by
  set F : Fin 4 → ℝ := fun k => ∑ i, part k (x i) with hF
  set N := ∑ i, ‖x i‖
  have hF0 : ∀ k, 0 ≤ F k := fun k => sum_nonneg fun i _ => part_nonneg k _
  have hN : 0 ≤ N := sum_nonneg fun i _ => norm_nonneg _
  have h2 : ∑ k, F k ^ 2 ≤ N ^ 2 := by
    have e : ∑ k, F k ^ 2 = ∑ i, ∑ j, ∑ k, part k (x i) * part k (x j) := by
      simp only [hF, sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    rw [e, sq, sum_mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have h := sum_mul_le_eNorm (fun k => part k (x i)) (fun k => part k (x j))
    rwa [eNorm, eNorm, sum_part_sq, sum_part_sq, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at h
  have h1 : ∀ k, F k ≤ N := fun k => by
    refine (sq_le_sq₀ (hF0 k) hN).1 (le_trans ?_ h2)
    exact single_le_sum (f := fun k => F k ^ 2) (fun j _ => sq_nonneg _) (mem_univ k)
  calc ∑ k, F k ^ 3 ≤ ∑ k, N * F k ^ 2 := sum_le_sum fun k _ => by
        have := mul_le_mul_of_nonneg_right (h1 k) (sq_nonneg (F k)); linarith
    _ = N * ∑ k, F k ^ 2 := (mul_sum _ _ _).symm
    _ ≤ N * N ^ 2 := mul_le_mul_of_nonneg_left h2 hN
    _ = N ^ 3 := by ring

/-- The estimate from `L³(ℓ¹)` to `L³(ℓ^∞)` for complex functions. -/
theorem sup_L3 {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1) (f : Cube m → Cube n → ℂ) :
    avg (fun ω => ‖kOp (trans lam f ω)‖ ^ 3) ≤
      16 * cPos n ^ 3 * avg (fun ω => (∑ i, ‖f ω i‖) ^ 3) := by
  set s : Fin 4 → Cube m → ℝ := fun k ω =>
    ‖fun i => rtrans lam (fun η => kOp (fun j => part k (f η j)) i) ω‖ with hs
  have hs0 : ∀ k ω, 0 ≤ s k ω := fun k ω => norm_nonneg _
  have hpt : ∀ ω, ‖kOp (trans lam f ω)‖ ≤ ∑ k, s k ω := by
    intro ω
    refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun k _ => hs0 k ω)).2 fun i => ?_
    have hk : ∀ k, ‖rtrans lam (fun η => kOp (fun j => part k (f η j)) i) ω‖ ≤ s k ω := fun k =>
      norm_le_pi_norm (fun i => rtrans lam (fun η => kOp (fun j => part k (f η j)) i) ω) i
    have hcast : ∀ k η, ((kOp (fun j => part k (f η j)) i : ℝ) : ℂ) =
        kOp (fun j => (part k (f η j) : ℂ)) i := fun k η =>
      (kOp_map Complex.ofRealHom.toAddMonoidHom (fun j => part k (f η j)) i).symm
    have e : kOp (trans lam f ω) i =
        rtrans lam (fun η => kOp (fun j => part 0 (f η j)) i) ω -
        rtrans lam (fun η => kOp (fun j => part 1 (f η j)) i) ω +
        Complex.I * (rtrans lam (fun η => kOp (fun j => part 2 (f η j)) i) ω -
          rtrans lam (fun η => kOp (fun j => part 3 (f η j)) i) ω) := by
      rw [kOp_trans]
      simp only [rtrans, hcast]
      rw [← trans_sub, ← trans_sub, ← smul_eq_mul, ← trans_smul, ← trans_add]
      congr 1; funext η
      have a : kOp (f η) i = kOp (fun j => ((part 0 (f η j) : ℂ) - (part 1 (f η j) : ℂ)) +
          Complex.I * ((part 2 (f η j) : ℂ) - (part 3 (f η j) : ℂ))) i := by
        congr 1; funext j; exact part_decomp _
      have sb : ∀ x y : Cube n → ℂ, kOp (fun j => x j - y j) i = kOp x i - kOp y i := fun x y =>
        congrFun (map_sub (kLin n) x y) i
      rw [a, kOp_add, kOp_smul, sb, sb, smul_eq_mul]
    rw [e, Fin.sum_univ_four]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    have a := norm_sub_le (rtrans lam (fun η => kOp (fun j => part 0 (f η j)) i) ω)
      (rtrans lam (fun η => kOp (fun j => part 1 (f η j)) i) ω)
    have b := norm_sub_le (rtrans lam (fun η => kOp (fun j => part 2 (f η j)) i) ω)
      (rtrans lam (fun η => kOp (fun j => part 3 (f η j)) i) ω)
    linarith [hk 0, hk 1, hk 2, hk 3]
  have hpow : ∀ ω, ‖kOp (trans lam f ω)‖ ^ 3 ≤ 16 * ∑ k, s k ω ^ 3 := by
    intro ω
    refine (pow_le_pow_left₀ (norm_nonneg _) (hpt ω) 3).trans ?_
    have h := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ : Fin 4 => (1 / 4 : ℝ))
      (fun k => s k ω) (fun _ _ => by norm_num) (by simp) (fun k _ => hs0 k ω) 3
    rw [← mul_sum, ← mul_sum, mul_pow] at h
    linarith
  have hcp : 0 ≤ cPos n ^ 3 := pow_nonneg (cPos_nonneg n) 3
  refine (avg_mono hpow).trans ?_
  rw [avg_const_mul, avg_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ k, avg (fun ω => s k ω ^ 3)
      ≤ ∑ k, cPos n ^ 3 * avg (fun ω => (∑ i, part k (f ω i)) ^ 3) :=
        sum_le_sum fun k _ => sup_L3_pos hl (fun ω i => part k (f ω i)) fun ω i => part_nonneg k _
    _ = cPos n ^ 3 * avg (fun ω => ∑ k, (∑ i, part k (f ω i)) ^ 3) := by
        rw [← mul_sum, avg_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (avg_mono fun ω => sum_part_cube_le (f ω)) hcp

/-- The bilinear form of the summation operator composed with a transform. -/
noncomputable def bil (lam : ℕ → ℂ) (f h : Cube m → Cube n → ℂ) : ℂ :=
  avg fun ω => ∑ i, h ω i * kOp (trans lam f ω) i

theorem bil_antisymm (lam : ℕ → ℂ) (f h : Cube m → Cube n → ℂ) : bil lam f h = -bil lam h f := by
  have h1 : bil lam f h = avg fun ω => ∑ i, trans lam h ω i * kOp (f ω) i := by
    unfold bil
    simp only [kOp_trans]
    rw [avg_vsum, avg_vsum]
    refine sum_congr rfl fun i _ => ?_
    simp only [trans_apply]
    exact (avg_trans_mul lam (fun η => h η i) (fun η => kOp (f η) i)).symm
  have h2 : (fun ω => ∑ i, trans lam h ω i * kOp (f ω) i) =
      fun ω => (-1 : ℂ) • ∑ i, f ω i * kOp (trans lam h ω) i := by
    funext ω; rw [sum_mul_kOp, smul_eq_mul, neg_one_mul]
  rw [h1, h2, avg_smul, smul_eq_mul, neg_one_mul, bil]

theorem sum_mul_norm_le (x y : Cube n → ℂ) : ‖∑ i, y i * x i‖ ≤ (∑ i, ‖y i‖) * ‖x‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (norm_nonneg _)

/-- The bilinear form at the end points of the interpolation. -/
theorem bil_endpoint {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1) {a Q : ℝ} (ha : 0 < a)
    (haa : 16 * cPos n ^ 3 ≤ a ^ 3) (f h : Cube m → Cube n → ℂ) {J : Cube m → ℝ}
    (hJ : ∀ ω, 0 ≤ J ω) (hf : avg (fun ω => (∑ i, ‖f ω i‖) ^ 3) ≤ Q)
    (hh : ∀ ω, ∑ i, ‖h ω i‖ ≤ J ω ^ 2) (hJQ : avg (fun ω => J ω ^ 3) ≤ Q) :
    ‖bil lam f h‖ ≤ a * Q := by
  have h0 : 0 ≤ avg fun ω => (∑ i, ‖f ω i‖) ^ 3 := avg_nonneg fun ω => by positivity
  have hsup : avg (fun ω => ‖kOp (trans lam f ω)‖ ^ 3) ≤ a ^ 3 * Q :=
    (sup_L3 hl f).trans (mul_le_mul haa hf h0 (by positivity))
  have hpt : ∀ ω, ‖∑ i, h ω i * kOp (trans lam f ω) i‖ ≤
      a * (1 / 3 / a ^ 3) * ‖kOp (trans lam f ω)‖ ^ 3 + a * (2 / 3) * J ω ^ 3 := by
    intro ω
    refine (sum_mul_norm_le _ _).trans ((mul_le_mul_of_nonneg_right (hh ω) (norm_nonneg _)).trans ?_)
    have y := young_cube (div_nonneg (norm_nonneg (kOp (trans lam f ω))) ha.le) (hJ ω)
    have y' := mul_le_mul_of_nonneg_left y ha.le
    have e1 : a * (‖kOp (trans lam f ω)‖ / a * J ω ^ 2) = J ω ^ 2 * ‖kOp (trans lam f ω)‖ := by
      field_simp
    rw [e1, div_pow] at y'
    refine y'.trans (le_of_eq ?_)
    ring
  refine (norm_avg_le _).trans ((avg_mono hpt).trans ?_)
  rw [avg_add, avg_const_mul, avg_const_mul]
  have h1 := mul_le_mul_of_nonneg_left hsup (show 0 ≤ a * (1 / 3 / a ^ 3) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hJQ (show 0 ≤ a * (2 / 3) by positivity)
  have e : a * (1 / 3 / a ^ 3) * (a ^ 3 * Q) = a / 3 * Q := by field_simp
  rw [e] at h1
  linarith

/-- The analytic family used for the interpolation. -/
noncomputable def fam (p : Cube m → ℝ) (f : Cube m → Cube n → ℂ) (w : ℂ) : Cube m → Cube n → ℂ :=
  fun ω i => (p ω : ℂ) ^ w * f ω i

theorem norm_fam {p : Cube m → ℝ} (hp : ∀ ω, 0 < p ω) (f : Cube m → Cube n → ℂ) (w : ℂ)
    (ω : Cube m) (i : Cube n) : ‖fam p f w ω i‖ = p ω ^ w.re * ‖f ω i‖ := by
  rw [fam, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hp ω)]

theorem fam_differentiable {p : Cube m → ℝ} (hp : ∀ ω, 0 < p ω) (f : Cube m → Cube n → ℂ)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) : Differentiable ℂ fun z => fam p f (g z) := by
  refine differentiable_pi.2 fun ω => differentiable_pi.2 fun i => ?_
  have h0 : (p ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hp ω).ne'
  exact (hg.const_cpow (Or.inl h0)).mul_const _

/-- The composed operator as a linear map. -/
noncomputable def wLin (m n : ℕ) (lam : ℕ → ℂ) :
    (Cube m → Cube n → ℂ) →ₗ[ℂ] (Cube m → Cube n → ℂ) where
  toFun f := fun ω => kOp (trans lam f ω)
  map_add' f g := by
    funext ω
    have : trans lam (f + g) ω = trans lam f ω + trans lam g ω := trans_add lam f g ω
    rw [this]; exact map_add (kLin n) _ _
  map_smul' c f := by
    funext ω
    have : trans lam (c • f) ω = c • trans lam f ω := trans_smul lam c f ω
    rw [this]; exact map_smul (kLin n) c _

/-- The base of the analytic family. -/
noncomputable def base (f : Cube m → Cube n → ℂ) (ω : Cube m) : ℝ :=
  if ∑ i, ‖f ω i‖ = 0 then 1 else ∑ i, ‖f ω i‖

theorem base_pos (f : Cube m → Cube n → ℂ) (ω : Cube m) : 0 < base f ω := by
  unfold base
  split_ifs with h
  · exact one_pos
  · exact lt_of_le_of_ne (sum_nonneg fun i _ => norm_nonneg _) (Ne.symm h)

theorem base_facts (f : Cube m → Cube n → ℂ) (ω : Cube m) :
    (base f ω ^ (-(1 / 3) : ℝ) * ∑ i, ‖f ω i‖) ^ 3 = (∑ i, ‖f ω i‖) ^ 2 ∧
    base f ω ^ (1 / 3 : ℝ) * ∑ i, ‖f ω i‖ = (base f ω ^ (-(1 / 3) : ℝ) * ∑ i, ‖f ω i‖) ^ 2 := by
  unfold base
  split_ifs with h
  · rw [h]; norm_num
  · have hp : 0 < ∑ i, ‖f ω i‖ := lt_of_le_of_ne (sum_nonneg fun i _ => norm_nonneg _) (Ne.symm h)
    set F := ∑ i, ‖f ω i‖
    obtain ⟨t, ht, htF⟩ := exists_cube_root hp
    have e : F ^ (1 / 3 : ℝ) = t := by
      rw [← htF, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
    rw [Real.rpow_neg hp.le, e, ← htF]
    constructor <;> field_simp

theorem rpow_le_add {p x : ℝ} (hp : 0 < p) (hx : |x| ≤ 1 / 3) :
    p ^ x ≤ p ^ (1 / 3 : ℝ) + p ^ (-(1 / 3) : ℝ) := by
  have h1 := Real.rpow_nonneg hp.le (1 / 3 : ℝ)
  have h2 := Real.rpow_nonneg hp.le (-(1 / 3) : ℝ)
  have hx' := abs_le.1 hx
  rcases le_total 1 p with h | h
  · linarith [Real.rpow_le_rpow_of_exponent_le h hx'.2]
  · linarith [Real.rpow_le_rpow_of_exponent_ge hp h hx'.1]

set_option maxHeartbeats 1000000 in
/-- The interpolated bilinear estimate. -/
theorem bil_L2 {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1) {a Q : ℝ} (ha : 0 < a) (hQ : 0 < Q)
    (haa : 16 * cPos n ^ 3 ≤ a ^ 3) (f h : Cube m → Cube n → ℂ)
    (hf : avg (fun ω => (∑ i, ‖f ω i‖) ^ 2) ≤ Q) (hh : avg (fun ω => (∑ i, ‖h ω i‖) ^ 2) ≤ Q) :
    ‖bil lam f h‖ ≤ a * Q := by
  set A : ℂ → Cube m → Cube n → ℂ := fun z => fam (base f) f ((2 * z - 1) / 3) with hA
  set H : ℂ → Cube m → Cube n → ℂ := fun z => fam (base h) h ((1 - 2 * z) / 3) with hH
  set Φ : ℂ → ℂ := fun z => bil lam (A z) (H z) with hΦ
  have reA : ∀ z : ℂ, ((2 * z - 1) / 3).re = (2 * z.re - 1) / 3 := fun z => by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]; simp
  have reH : ∀ z : ℂ, ((1 - 2 * z) / 3).re = (1 - 2 * z.re) / 3 := fun z => by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]; simp
  have sA : ∀ (g : Cube m → Cube n → ℂ) (w : ℂ) (ω : Cube m),
      ∑ i, ‖fam (base g) g w ω i‖ = base g ω ^ w.re * ∑ i, ‖g ω i‖ := fun g w ω => by
    rw [mul_sum]; exact sum_congr rfl fun i _ => norm_fam (base_pos g) g w ω i
  have dA : Differentiable ℂ A := fam_differentiable (base_pos f) f (by fun_prop)
  have dH : Differentiable ℂ H := fam_differentiable (base_pos h) h (by fun_prop)
  have dW : Differentiable ℂ fun z => wLin m n lam (A z) :=
    (LinearMap.toContinuousLinearMap (wLin m n lam)).differentiable.comp dA
  have dΦ : Differentiable ℂ Φ := by
    have e : Φ = fun z => ((((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) *
        ∑ ω, ∑ i, H z ω i * wLin m n lam (A z) ω i := by
      funext z; rw [← Complex.real_smul]; rfl
    rw [e]
    refine Differentiable.const_mul (Differentiable.fun_sum fun ω _ =>
      Differentiable.fun_sum fun i _ => ?_) _
    exact (differentiable_pi.1 (differentiable_pi.1 dH ω) i).mul
      (differentiable_pi.1 (differentiable_pi.1 dW ω) i)
  -- boundedness in the strip
  have bdd : ∀ g : Cube m → Cube n → ℂ, ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, |w.re| ≤ 1 / 3 →
      ‖fam (base g) g w‖ ≤ M := by
    intro g
    have h0 : ∀ ω, 0 ≤ (base g ω ^ (1 / 3 : ℝ) + base g ω ^ (-(1 / 3) : ℝ)) * ‖g ω‖ := fun ω =>
      mul_nonneg (add_nonneg (Real.rpow_nonneg (base_pos g ω).le _)
        (Real.rpow_nonneg (base_pos g ω).le _)) (norm_nonneg _)
    refine ⟨∑ ω, (base g ω ^ (1 / 3 : ℝ) + base g ω ^ (-(1 / 3) : ℝ)) * ‖g ω‖,
      sum_nonneg fun ω _ => h0 ω, fun w hw => ?_⟩
    refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun ω _ => h0 ω)).2 fun ω => ?_
    refine le_trans ?_ (single_le_sum (fun ω _ => h0 ω) (mem_univ ω))
    refine (pi_norm_le_iff_of_nonneg (h0 ω)).2 fun i => ?_
    rw [norm_fam (base_pos g)]
    exact mul_le_mul (rpow_le_add (base_pos g ω) hw) (norm_le_pi_norm (g ω) i) (norm_nonneg _)
      (add_nonneg (Real.rpow_nonneg (base_pos g ω).le _) (Real.rpow_nonneg (base_pos g ω).le _))
  obtain ⟨MA, hMA, bA⟩ := bdd f
  obtain ⟨MH, hMH, bH⟩ := bdd h
  have hB : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ _i : Cube n, MH * (‖LinearMap.toContinuousLinearMap (wLin m n lam)‖ * MA), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' : 0 ≤ z.re ∧ z.re ≤ 1 := hz
    have h1 := bA ((2 * z - 1) / 3) (by rw [reA, abs_le]; constructor <;> linarith)
    have h2 := bH ((1 - 2 * z) / 3) (by rw [reH, abs_le]; constructor <;> linarith)
    refine (norm_avg_le _).trans ((avg_mono fun ω => ?_).trans (avg_const _).le)
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    have h3 : ‖wLin m n lam (A z)‖ ≤ ‖LinearMap.toContinuousLinearMap (wLin m n lam)‖ * MA :=
      ((LinearMap.toContinuousLinearMap (wLin m n lam)).le_opNorm (A z)).trans
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    exact mul_le_mul (((norm_le_pi_norm _ i).trans (norm_le_pi_norm (H z) ω)).trans h2)
      (((norm_le_pi_norm (wLin m n lam (A z) ω) i).trans
        (norm_le_pi_norm (wLin m n lam (A z)) ω)).trans h3) (norm_nonneg _) hMH
  -- the two boundary lines
  have q0 : ∀ g : Cube m → Cube n → ℂ, ∀ ω, 0 ≤ base g ω ^ (-(1 / 3) : ℝ) * ∑ i, ‖g ω i‖ :=
    fun g ω => mul_nonneg (Real.rpow_nonneg (base_pos g ω).le _)
      (sum_nonneg fun i _ => norm_nonneg _)
  have cub : ∀ g : Cube m → Cube n → ℂ, avg (fun ω => (∑ i, ‖g ω i‖) ^ 2) ≤ Q →
      avg (fun ω => (base g ω ^ (-(1 / 3) : ℝ) * ∑ i, ‖g ω i‖) ^ 3) ≤ Q := fun g hg => by
    simpa only [(base_facts g _).1] using hg
  have x0 : (2 * (0 : ℝ) - 1) / 3 = -(1 / 3) := by norm_num
  have x1 : (1 - 2 * (0 : ℝ)) / 3 = 1 / 3 := by norm_num
  have x2 : (2 * (1 : ℝ) - 1) / 3 = 1 / 3 := by norm_num
  have x3 : (1 - 2 * (1 : ℝ)) / 3 = -(1 / 3) := by norm_num
  have l0 : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ a * Q := by
    intro z hz
    have hz' : z.re = 0 := hz
    refine bil_endpoint hl ha haa (A z) (H z) (q0 h) ?_ (fun ω => ?_) (cub h hh)
    · simp only [hA, sA, reA, hz', x0]
      exact cub f hf
    · simp only [hH, sA, reH, hz', x1]
      exact (base_facts h ω).2.le
  have l1 : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖Φ z‖ ≤ a * Q := by
    intro z hz
    have hz' : z.re = 1 := hz
    change ‖bil lam (A z) (H z)‖ ≤ a * Q
    rw [bil_antisymm, norm_neg]
    refine bil_endpoint hl ha haa (H z) (A z) (q0 f) ?_ (fun ω => ?_) (cub f hf)
    · simp only [hH, sA, reH, hz', x3]
      exact cub h hh
    · simp only [hA, sA, reA, hz', x2]
      exact (base_facts f ω).2.le
  have hmain := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' Φ
    (z := 1 / 2) (a := a * Q) (b := a * Q) (by
      change (1 / 2 : ℂ).re ∈ Set.Icc (0 : ℝ) 1
      norm_num) dΦ.diffContOnCl hB l0 l1
  have haQ : 0 < a * Q := mul_pos ha hQ
  rw [← Real.rpow_add haQ, sub_add_cancel, Real.rpow_one] at hmain
  have e : Φ (1 / 2) = bil lam f h := by
    have h1 : (2 * (1 / 2 : ℂ) - 1) / 3 = 0 := by norm_num
    have h2 : (1 - 2 * (1 / 2 : ℂ)) / 3 = 0 := by norm_num
    have h3 : ∀ g : Cube m → Cube n → ℂ, fam (base g) g 0 = g := fun g => by
      funext ω i; rw [fam, Complex.cpow_zero, one_mul]
    simp only [hΦ, hA, hH, h1, h2, h3]
  rwa [e] at hmain

/-- **The antisymmetric summation operator in `L²`.**  The bound from `L²(ℓ¹)` to `L²(ℓ^∞)`. -/
theorem kOp_trans_L2 {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1) {a : ℝ} (ha : 0 < a)
    (haa : 16 * cPos n ^ 3 ≤ a ^ 3) (f : Cube m → Cube n → ℂ) :
    avg (fun ω => ‖kOp (trans lam f ω)‖ ^ 2) ≤ a ^ 2 * avg (fun ω => (∑ i, ‖f ω i‖) ^ 2) := by
  set P := avg fun ω => ‖kOp (trans lam f ω)‖ ^ 2 with hP
  set R := avg fun ω => (∑ i, ‖f ω i‖) ^ 2
  have hR : 0 ≤ R := avg_nonneg fun ω => sq_nonneg _
  choose i₀ hi₀ using fun ω => exists_norm_eq (kOp (trans lam f ω))
  have key : ∀ Q, 0 < Q → R ≤ Q → P ≤ a ^ 2 * Q := by
    intro Q hQ hRQ
    rcases le_or_gt P 0 with h0 | h0
    · exact h0.trans (by positivity)
    set θ := Real.sqrt (Q / P) with hθ
    have hθ0 : 0 < θ := Real.sqrt_pos.2 (div_pos hQ h0)
    have hθ2 : θ ^ 2 * P = Q := by rw [hθ, Real.sq_sqrt (div_pos hQ h0).le]; field_simp
    set h : Cube m → Cube n → ℂ := fun ω i =>
      if i = i₀ ω then (θ : ℂ) * conj (kOp (trans lam f ω) (i₀ ω)) else 0 with hh
    have hh1 : ∀ ω, ∑ i, ‖h ω i‖ = θ * ‖kOp (trans lam f ω)‖ := by
      intro ω
      have e : ∀ i, ‖h ω i‖ = if i = i₀ ω then θ * ‖kOp (trans lam f ω)‖ else 0 := by
        intro i
        simp only [hh]
        split_ifs
        · rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hθ0.le, hi₀]
        · exact norm_zero
      simp only [e, sum_ite_eq', mem_univ, ite_true]
    have hb : bil lam f h = ((θ * P : ℝ) : ℂ) := by
      have e : ∀ ω, ∑ i, h ω i * kOp (trans lam f ω) i =
          ((θ * ‖kOp (trans lam f ω)‖ ^ 2 : ℝ) : ℂ) := by
        intro ω
        simp only [hh, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
        rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hi₀]
        push_cast; ring
      unfold bil
      simp only [e]
      have := avg_map Complex.ofRealCLM.toLinearMap fun ω => θ * ‖kOp (trans lam f ω)‖ ^ 2
      rw [avg_const_mul] at this
      exact this
    have hmain := bil_L2 hl ha hQ haa f h hRQ (by
      simp only [hh1, mul_pow]
      rw [avg_const_mul]
      exact hθ2.le)
    rw [hb, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hmain
    have h1 := pow_le_pow_left₀ (by positivity) hmain 2
    have h2 : Q * P ≤ Q * (a ^ 2 * Q) := by
      calc Q * P = (θ * P) ^ 2 := by rw [← hθ2]; ring
        _ ≤ (a * Q) ^ 2 := h1
        _ = _ := by ring
    exact le_of_mul_le_mul_left h2 hQ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := key (R + ε / a ^ 2) (by positivity) (by
    have : 0 < ε / a ^ 2 := by positivity
    linarith)
  refine h.trans (le_of_eq ?_)
  field_simp

end

end HilbertUmdAllExponents.Dyadic
