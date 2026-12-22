import HilbertUmdAllExponents.Dyadic.Interpolation

/-!
# Spaces with dyadic UMD constant of order `√(n+1)`

On `ℂ^N`, `N = 2ⁿ`, with coordinates indexed by the leaves of the dyadic tree, let `hNorm` be the
Euclidean norm of the family of all sums over dyadic blocks, and let `eSum` be the norm of the sum
of `ℓ¹` and this Hilbert space.  For a matrix `T` the norm `max (‖T x‖_∞, eSum x)` is studied.  For
the matrix `sOp` of partial sums the dyadic UMD constant in `L²` is at most `39 √(n+1)`.

The spaces, the transfer from the matrix to the space and the decomposition of the matrix of partial
sums are those of E. Lorist and J. van Neerven, arXiv:2609.10444, Sections 2 and 3.
-/

open Finset ComplexConjugate

namespace HilbertUmdAllExponents.Dyadic

/-! ### The matrix of partial sums -/

/-- The position of a leaf of the dyadic tree, from left to right. -/
def leafNum : ∀ {n : ℕ}, Cube n → ℕ
  | 0, _ => 0
  | n + 1, i => (if i 0 then 2 ^ n else 0) + leafNum (Fin.tail i)

theorem leafNum_lt : ∀ {n : ℕ} (i : Cube n), leafNum i < 2 ^ n
  | 0, _ => by simp [leafNum]
  | n + 1, i => by
    have := leafNum_lt (Fin.tail i)
    rw [leafNum, pow_succ]; split_ifs <;> omega

/-- The operator of partial sums: `(sOp x) i = ∑_{j ≤ i} x j`. -/
def sOp {n : ℕ} (x : Cube n → ℂ) (i : Cube n) : ℂ :=
  ∑ j, if leafNum j ≤ leafNum i then x j else 0

theorem sOp_cons_true {n : ℕ} (x : Cube (n + 1) → ℂ) (i : Cube n) :
    sOp x (Fin.cons true i) = sOp (fun j => x (Fin.cons true j)) i +
      ∑ j, x (Fin.cons false j) := by
  unfold sOp
  rw [sum_cube_succ]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    simp only [leafNum, Fin.cons_zero, Fin.tail_cons, ite_true, Nat.add_le_add_iff_left]
  · refine sum_congr rfl fun j _ => ?_
    rw [ite_eq_left]
    have := leafNum_lt j
    simp only [leafNum, Fin.cons_zero, Fin.tail_cons, ite_true, Bool.false_eq_true, ite_false]
    omega

theorem sOp_cons_false {n : ℕ} (x : Cube (n + 1) → ℂ) (i : Cube n) :
    sOp x (Fin.cons false i) = sOp (fun j => x (Fin.cons false j)) i := by
  unfold sOp
  rw [sum_cube_succ, add_eq_right.2]
  · refine sum_congr rfl fun j _ => ?_
    simp only [leafNum, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_false, zero_add]
  · refine sum_eq_zero fun j _ => ?_
    rw [ite_eq_right]
    have := leafNum_lt i
    simp only [leafNum, Fin.cons_zero, Fin.tail_cons, ite_true, Bool.false_eq_true, ite_false]
    omega

/-- The decomposition `2 Σ = J + I + K`. -/
theorem two_mul_sOp : ∀ {n : ℕ} (x : Cube n → ℂ) (i : Cube n),
    2 * sOp x i = ∑ j, x j + x i + kOp x i
  | 0, x, i => by
    have h : ∀ j : Cube 0, x j = x i := fun j => congrArg x (Subsingleton.elim _ _)
    simp only [sOp, kOp, leafNum, le_refl, ite_true, h, sum_const, card_univ, Fintype.card_unique]
    ring
  | n + 1, x, i => by
    obtain ⟨b, i, rfl⟩ : ∃ b i', i = Fin.cons b i' := ⟨i 0, Fin.tail i, by simp⟩
    cases b
    · rw [sOp_cons_false, two_mul_sOp, kOp_cons_false, sum_cube_succ x]; ring
    · rw [sOp_cons_true, mul_add, two_mul_sOp, kOp_cons_true, sum_cube_succ x]; ring

theorem sOp_add {n : ℕ} (x y : Cube n → ℂ) (i : Cube n) :
    sOp (fun j => x j + y j) i = sOp x i + sOp y i := by
  unfold sOp
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem sOp_smul {n : ℕ} (c : ℂ) (x : Cube n → ℂ) (i : Cube n) :
    sOp (fun j => c * x j) i = c * sOp x i := by
  unfold sOp
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- The operator of partial sums as a linear map. -/
noncomputable def sLin (n : ℕ) : (Cube n → ℂ) →ₗ[ℂ] (Cube n → ℂ) where
  toFun x := sOp x
  map_add' x y := funext fun i => sOp_add x y i
  map_smul' c x := funext fun i => sOp_smul c x i

/-! ### The Hilbert space of block sums -/

/-- The sum of the squares of the absolute values of all sums over dyadic blocks. -/
noncomputable def hSq : ∀ {n : ℕ}, (Cube n → ℂ) → ℝ
  | 0, x => ‖∑ i, x i‖ ^ 2
  | _ + 1, x => ‖∑ i, x i‖ ^ 2 + hSq (fun j => x (Fin.cons true j)) +
      hSq (fun j => x (Fin.cons false j))

theorem hSq_nonneg : ∀ {n : ℕ} (x : Cube n → ℂ), 0 ≤ hSq x
  | 0, _ => sq_nonneg _
  | _ + 1, _ => add_nonneg (add_nonneg (sq_nonneg _) (hSq_nonneg _)) (hSq_nonneg _)

theorem sq_sum_le_hSq {n : ℕ} (x : Cube n → ℂ) : ‖∑ i, x i‖ ^ 2 ≤ hSq x := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    have h1 := hSq_nonneg fun j => x (Fin.cons true j)
    have h2 := hSq_nonneg fun j => x (Fin.cons false j)
    rw [hSq]; linarith

/-- The Hilbert space norm of the family of block sums. -/
noncomputable def hNorm {n : ℕ} (x : Cube n → ℂ) : ℝ := Real.sqrt (hSq x)

theorem hNorm_nonneg {n : ℕ} (x : Cube n → ℂ) : 0 ≤ hNorm x := Real.sqrt_nonneg _

theorem hNorm_sq {n : ℕ} (x : Cube n → ℂ) : hNorm x ^ 2 = hSq x := Real.sq_sqrt (hSq_nonneg x)

theorem sqrt_add_three_le {p q a b c d : ℝ} :
    Real.sqrt ((p + q) ^ 2 + (a + b) ^ 2 + (c + d) ^ 2) ≤
      Real.sqrt (p ^ 2 + a ^ 2 + c ^ 2) + Real.sqrt (q ^ 2 + b ^ 2 + d ^ 2) := by
  have h := eNorm_add_le ![p, a, c] ![q, b, d]
  simpa [eNorm, Fin.sum_univ_three] using h

theorem hNorm_add_le : ∀ {n : ℕ} (x y : Cube n → ℂ),
    hNorm (fun j => x j + y j) ≤ hNorm x + hNorm y
  | 0, x, y => by
    simp only [hNorm, hSq, Real.sqrt_sq (norm_nonneg _), sum_add_distrib]
    exact norm_add_le _ _
  | n + 1, x, y => by
    have h1 := hNorm_add_le (fun j => x (Fin.cons true j)) fun j => y (Fin.cons true j)
    have h2 := hNorm_add_le (fun j => x (Fin.cons false j)) fun j => y (Fin.cons false j)
    have h3 := norm_add_le (∑ i, x i) (∑ i, y i)
    have e : ∀ z : Cube (n + 1) → ℂ, hNorm z = Real.sqrt (‖∑ i, z i‖ ^ 2 +
        hNorm (fun j => z (Fin.cons true j)) ^ 2 + hNorm (fun j => z (Fin.cons false j)) ^ 2) :=
      fun z => by rw [hNorm_sq, hNorm_sq]; rfl
    rw [e x, e y, e]
    refine le_trans (Real.sqrt_le_sqrt ?_) sqrt_add_three_le
    rw [sum_add_distrib]
    exact add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h3 2)
      (pow_le_pow_left₀ (hNorm_nonneg _) h1 2)) (pow_le_pow_left₀ (hNorm_nonneg _) h2 2)

theorem hSq_smul : ∀ {n : ℕ} (c : ℂ) (x : Cube n → ℂ), hSq (fun j => c * x j) = ‖c‖ ^ 2 * hSq x
  | 0, c, x => by simp only [hSq]; rw [← mul_sum, norm_mul, mul_pow]
  | n + 1, c, x => by
    simp only [hSq]; rw [← mul_sum, norm_mul, mul_pow, hSq_smul, hSq_smul]; ring

theorem hNorm_smul {n : ℕ} (c : ℂ) (x : Cube n → ℂ) :
    hNorm (fun j => c * x j) = ‖c‖ * hNorm x := by
  rw [hNorm, hSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), hNorm]

theorem hSq_le_l1 : ∀ {n : ℕ} (x : Cube n → ℂ), hSq x ≤ (n + 1) * (∑ i, ‖x i‖) ^ 2
  | 0, x => by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ x) 2
    simp only [hSq, Nat.cast_zero, zero_add, one_mul]; exact h
  | n + 1, x => by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ x) 2
    have h1 := hSq_le_l1 fun j => x (Fin.cons true j)
    have h2 := hSq_le_l1 fun j => x (Fin.cons false j)
    have a : 0 ≤ ∑ j, ‖x (Fin.cons true j)‖ := sum_nonneg fun _ _ => norm_nonneg _
    have b : 0 ≤ ∑ j, ‖x (Fin.cons false j)‖ := sum_nonneg fun _ _ => norm_nonneg _
    rw [sum_cube_succ fun i => ‖x i‖] at h ⊢
    set A := ∑ j, ‖x (Fin.cons true j)‖
    set B := ∑ j, ‖x (Fin.cons false j)‖
    have c : 0 ≤ ((n : ℝ) + 1) * (2 * (A * B)) := by positivity
    rw [hSq]; push_cast; linarith

theorem add_sq_le_succ {k a b s t : ℝ} (hk : 0 < k) (h1 : a ^ 2 ≤ k * s) (h2 : b ^ 2 ≤ t) :
    (a + b) ^ 2 ≤ (k + 1) * (s + t) := by
  have h3 : a ^ 2 / k ≤ s := by rw [div_le_iff₀ hk]; linarith
  have h4 : (a + b) ^ 2 ≤ (k + 1) * (a ^ 2 / k + b ^ 2) := by
    have e : (k + 1) * (a ^ 2 / k + b ^ 2) - (a + b) ^ 2 = (a - k * b) ^ 2 / k := by
      field_simp; ring
    have : 0 ≤ (a - k * b) ^ 2 / k := by positivity
    linarith
  exact h4.trans (mul_le_mul_of_nonneg_left (add_le_add h3 h2) (by linarith))

theorem sOp_sq_le_hSq : ∀ {n : ℕ} (x : Cube n → ℂ) (i : Cube n),
    ‖sOp x i‖ ^ 2 ≤ (n + 1) * hSq x
  | 0, x, i => by
    have : sOp x i = ∑ j, x j := by simp [sOp, leafNum]
    rw [this, hSq]; simp
  | n + 1, x, i => by
    obtain ⟨b, i, rfl⟩ : ∃ b i', i = Fin.cons b i' := ⟨i 0, Fin.tail i, by simp⟩
    have h0 : 0 ≤ ‖∑ i, x i‖ ^ 2 := sq_nonneg _
    have hn : (0 : ℝ) < n + 1 := by positivity
    have ha := hSq_nonneg fun j => x (Fin.cons true j)
    have hb := hSq_nonneg fun j => x (Fin.cons false j)
    have hsum : hSq (fun j => x (Fin.cons true j)) + hSq (fun j => x (Fin.cons false j)) ≤ hSq x := by
      rw [hSq]; linarith
    push_cast
    cases b
    · rw [sOp_cons_false]
      have := sOp_sq_le_hSq (fun j => x (Fin.cons false j)) i
      nlinarith
    · rw [sOp_cons_true]
      have h1 := add_sq_le_succ hn (sOp_sq_le_hSq (fun j => x (Fin.cons true j)) i)
        (sq_sum_le_hSq fun j => x (Fin.cons false j))
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (h1.trans ?_)
      exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Martingale transforms are contractions for the Hilbert space norm. -/
theorem avg_hSq_trans_le {m : ℕ} {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1) :
    ∀ {n : ℕ} (f : Cube m → Cube n → ℂ),
      avg (fun ω => hSq (trans lam f ω)) ≤ avg fun ω => hSq (f ω) := by
  have key : ∀ {n : ℕ} (f : Cube m → Cube n → ℂ), avg (fun ω => ‖∑ i, trans lam f ω i‖ ^ 2) ≤
      avg fun ω => ‖∑ i, f ω i‖ ^ 2 := by
    intro n f
    have e : ∀ ω, ∑ i, trans lam f ω i = trans lam (fun η => ∑ i, f η i) ω := fun ω => by
      have := trans_map (∑ i, LinearMap.proj (R := ℂ) (φ := fun _ : Cube n => ℂ) i) lam f ω
      simpa using this.symm
    simp only [e]
    have := avg_sq_norm_trans_le hl fun η => ∑ i, f η i
    linarith [sq_nonneg ‖avg fun η => ∑ i, f η i‖]
  intro n
  induction n with
  | zero => intro f; exact key f
  | succ n ih =>
    intro f
    have e : ∀ (b : Bool) (ω : Cube m), (fun j => trans lam f ω (Fin.cons b j)) =
        trans lam (fun η j => f η (Fin.cons b j)) ω := by
      intro b ω; funext j; rw [trans_apply, trans_apply]
    simp only [hSq, e]
    rw [avg_add, avg_add, avg_add, avg_add]
    exact add_le_add (add_le_add (key f) (ih _)) (ih _)

/-! ### The sum of `ℓ¹` and the Hilbert space -/

/-- The norm of the sum of `ℓ¹` and the Hilbert space of block sums. -/
noncomputable def eSum {n : ℕ} (x : Cube n → ℂ) : ℝ :=
  sInf (Set.range fun y : Cube n → ℂ => ∑ i, ‖y i‖ + hNorm fun i => x i - y i)

theorem eSum_bddBelow {n : ℕ} (x : Cube n → ℂ) :
    BddBelow (Set.range fun y : Cube n → ℂ => ∑ i, ‖y i‖ + hNorm fun i => x i - y i) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact add_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (hNorm_nonneg _)

theorem eSum_le {n : ℕ} (x y : Cube n → ℂ) : eSum x ≤ ∑ i, ‖y i‖ + hNorm fun i => x i - y i :=
  csInf_le (eSum_bddBelow x) ⟨y, rfl⟩

theorem eSum_nonneg {n : ℕ} (x : Cube n → ℂ) : 0 ≤ eSum x :=
  le_csInf (Set.range_nonempty _) (by
    rintro _ ⟨y, rfl⟩
    exact add_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (hNorm_nonneg _))

theorem eSum_le_hNorm {n : ℕ} (x : Cube n → ℂ) : eSum x ≤ hNorm x := by
  have := eSum_le x fun _ => 0
  simpa using this

theorem exists_eSum_lt {n : ℕ} (x : Cube n → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Cube n → ℂ, ∑ i, ‖y i‖ + hNorm (fun i => x i - y i) < eSum x + ε := by
  obtain ⟨_, ⟨y, rfl⟩, h⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
    (lt_add_of_pos_right (eSum x) hε)
  exact ⟨y, h⟩

theorem eSum_add_le {n : ℕ} (x y : Cube n → ℂ) : eSum (fun i => x i + y i) ≤ eSum x + eSum y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨u, hu⟩ := exists_eSum_lt x (half_pos hε)
  obtain ⟨v, hv⟩ := exists_eSum_lt y (half_pos hε)
  have h := eSum_le (fun i => x i + y i) fun i => u i + v i
  have h1 : ∑ i, ‖u i + v i‖ ≤ ∑ i, ‖u i‖ + ∑ i, ‖v i‖ := by
    rw [← sum_add_distrib]; exact sum_le_sum fun i _ => norm_add_le _ _
  have h2 := hNorm_add_le (fun i => x i - u i) fun i => y i - v i
  have e : (fun i => x i + y i - (u i + v i)) = fun i => x i - u i + (y i - v i) := by
    funext i; ring
  rw [e] at h
  linarith

theorem eSum_smul_le {n : ℕ} (c : ℂ) (x : Cube n → ℂ) :
    eSum (fun i => c * x i) ≤ ‖c‖ * eSum x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 < ‖c‖ + 1 := by positivity
  obtain ⟨u, hu⟩ := exists_eSum_lt x (div_pos hε hc)
  have h := eSum_le (fun i => c * x i) fun i => c * u i
  have e : (fun i => c * x i - c * u i) = fun i => c * (x i - u i) := by funext i; ring
  rw [e, hNorm_smul] at h
  simp only [norm_mul] at h
  rw [← mul_sum, ← mul_add] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hu.le (norm_nonneg c)).trans ?_)
  rw [mul_add]
  have : ‖c‖ * (ε / (‖c‖ + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hc]; nlinarith
  linarith

/-! ### The norms -/

/-- The norm `max (‖T x‖_∞, eSum x)` attached to a matrix. -/
noncomputable def tNorm {n : ℕ} (T : (Cube n → ℂ) →ₗ[ℂ] (Cube n → ℂ)) (x : Cube n → ℂ) : ℝ :=
  max ‖T x‖ (eSum x)

theorem tNorm_nonneg {n : ℕ} (T : (Cube n → ℂ) →ₗ[ℂ] (Cube n → ℂ)) (x : Cube n → ℂ) :
    0 ≤ tNorm T x := (norm_nonneg _).trans (le_max_left _ _)

theorem tNorm_smul_le {n : ℕ} (T : (Cube n → ℂ) →ₗ[ℂ] (Cube n → ℂ)) (c : ℂ) (x : Cube n → ℂ) :
    tNorm T (c • x) ≤ ‖c‖ * tNorm T x := by
  refine max_le ?_ ?_
  · rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg c)
  · exact (eSum_smul_le c x).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg c))

/-- The norm as a seminorm. -/
noncomputable def tSemi {n : ℕ} (T : (Cube n → ℂ) →ₗ[ℂ] (Cube n → ℂ)) : Seminorm ℂ (Cube n → ℂ) :=
  Seminorm.ofSMulLE (tNorm T)
    (le_antisymm (by simpa using tNorm_smul_le T 0 0) (tNorm_nonneg T 0))
    (fun x y => by
      refine max_le ?_ ?_
      · rw [map_add]
        exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
      · exact (eSum_add_le x y).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
    (tNorm_smul_le T)

theorem tSemi_apply {n : ℕ} (T : (Cube n → ℂ) →ₗ[ℂ] (Cube n → ℂ)) (x : Cube n → ℂ) :
    tSemi T x = tNorm T x := rfl

/-- The norm of the space `X_n`: the maximum of the largest partial sum and of `eSum`. -/
noncomputable def xNorm {n : ℕ} (x : Cube n → ℂ) : ℝ := max ‖sOp x‖ (eSum x)

/-! ### Transfer from the matrix to the space -/

theorem young_sq {M u v w t : ℝ} (hM : 0 < M) (hw : 0 ≤ w) (h : w ≤ u + v) (hv : v ^ 2 ≤ t) :
    w ^ 2 ≤ (1 + M⁻¹) * u ^ 2 + (1 + M) * t := by
  have e1 := pow_le_pow_left₀ hw h 2
  have e2 := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1 + M by linarith)
  have e3 : (1 + M⁻¹) * u ^ 2 + (1 + M) * v ^ 2 - (u + v) ^ 2 = M⁻¹ * (u - M * v) ^ 2 := by
    field_simp; ring
  have e4 : 0 ≤ M⁻¹ * (u - M * v) ^ 2 := by positivity
  linarith

set_option maxHeartbeats 2000000 in
/-- Transfer of an estimate for a matrix `T` from `L²(ℓ¹)` to `L²(ℓ^∞)` to the space with norm
`max (‖T x‖_∞, eSum x)`.  For martingale transforms this is Proposition 2.2 of E. Lorist and
J. van Neerven, arXiv:2609.10444, with the same constant. -/
theorem transfer {m n : ℕ} {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1)
    (T : (Cube n → ℂ) →ₗ[ℂ] (Cube n → ℂ)) (hT : ∀ x, ‖T x‖ ^ 2 ≤ (n + 1) * hSq x) {M : ℝ}
    (hM : 0 < M) (hMT : ∀ f : Cube m → Cube n → ℂ, avg (fun ω => ‖T (trans lam f ω)‖ ^ 2) ≤
      M * (n + 1) * avg fun ω => (∑ i, ‖f ω i‖) ^ 2) (f : Cube m → Cube n → ℂ) :
    avg (fun ω => tNorm T (trans lam f ω) ^ 2) ≤
      (M + 2) * (n + 1) * avg fun ω => tNorm T (f ω) ^ 2 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  set K := (M + 2) * ((n : ℝ) + 1) with hK
  have hK0 : 0 < K := by positivity
  have main : ∀ δ : ℝ, 0 < δ → avg (fun ω => tNorm T (trans lam f ω) ^ 2) ≤
      K * avg fun ω => (eSum (f ω) + δ) ^ 2 := by
    intro δ hδ
    choose y hy using fun ω => exists_eSum_lt (f ω) hδ
    set z : Cube m → Cube n → ℂ := fun ω i => f ω i - y ω i with hz
    have hf : ∀ ω, f ω = fun i => y ω i + z ω i := fun ω => by funext i; simp only [hz]; ring
    set P := avg fun ω => (eSum (f ω) + δ) ^ 2
    have hY : ∀ ω, 0 ≤ ∑ i, ‖y ω i‖ := fun ω => sum_nonneg fun _ _ => norm_nonneg _
    have hZ : ∀ ω, 0 ≤ hNorm (z ω) := fun ω => hNorm_nonneg _
    have hN : avg (fun ω => (∑ i, ‖y ω i‖ + hNorm (z ω)) ^ 2) ≤ P := avg_mono fun ω =>
      pow_le_pow_left₀ (add_nonneg (hY ω) (hZ ω)) (hy ω).le 2
    have h1 : avg (fun ω => ‖T (trans lam f ω)‖ ^ 2) ≤ (M + 1) * (n + 1) * P := by
      have hpt : ∀ ω, ‖T (trans lam f ω)‖ ^ 2 ≤ (1 + M⁻¹) * ‖T (trans lam y ω)‖ ^ 2 +
          (1 + M) * ((n + 1) * hSq (trans lam z ω)) := by
        intro ω
        have e : T (trans lam f ω) = T (trans lam y ω) + T (trans lam z ω) := by
          rw [← map_add, ← trans_add lam y z ω]
          congr 2
          exact funext hf
        have e1 := norm_add_le (T (trans lam y ω)) (T (trans lam z ω))
        rw [← e] at e1
        exact young_sq hM (norm_nonneg _) e1 (hT (trans lam z ω))
      refine (avg_mono hpt).trans ?_
      rw [avg_add, avg_const_mul, avg_const_mul, avg_const_mul]
      have a1 := mul_le_mul_of_nonneg_left (hMT y) (show 0 ≤ 1 + M⁻¹ by positivity)
      have a2 := mul_le_mul_of_nonneg_left (avg_hSq_trans_le hl z)
        (show 0 ≤ (1 + M) * ((n : ℝ) + 1) by positivity)
      have a3 : avg (fun ω => (∑ i, ‖y ω i‖) ^ 2) + avg (fun ω => hSq (z ω)) ≤ P := by
        rw [← avg_add]
        refine (avg_mono fun ω => ?_).trans hN
        rw [← hNorm_sq]
        linarith [mul_nonneg (hY ω) (hZ ω)]
      have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ (M + 1) * ((n : ℝ) + 1) by positivity)
      have a5 : (1 + M⁻¹) * (M * (n + 1) * avg fun ω => (∑ i, ‖y ω i‖) ^ 2) =
          (M + 1) * (n + 1) * avg fun ω => (∑ i, ‖y ω i‖) ^ 2 := by field_simp
      rw [a5] at a1
      linarith
    have h2 : avg (fun ω => eSum (trans lam f ω) ^ 2) ≤ (n + 1) * P := by
      have b1 : avg (fun ω => eSum (trans lam f ω) ^ 2) ≤ avg fun ω => hSq (trans lam f ω) :=
        avg_mono fun ω => by
          rw [← hNorm_sq]; exact pow_le_pow_left₀ (eSum_nonneg _) (eSum_le_hNorm _) 2
      refine b1.trans ((avg_hSq_trans_le hl f).trans ?_)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hN hn.le)
      rw [← avg_const_mul]
      refine avg_mono fun ω => ?_
      set r := Real.sqrt ((n : ℝ) + 1) with hr
      have hr2 : r ^ 2 = n + 1 := Real.sq_sqrt hn.le
      have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have c1 : hNorm (y ω) ≤ r * ∑ i, ‖y ω i‖ := by
        rw [hNorm, hr, ← Real.sqrt_sq (hY ω), ← Real.sqrt_mul hn.le]
        exact Real.sqrt_le_sqrt (hSq_le_l1 _)
      have c2 := hNorm_add_le (y ω) (z ω)
      rw [← hf ω] at c2
      have c3 : hNorm (z ω) ≤ r * hNorm (z ω) := le_mul_of_one_le_left (hZ ω) hr1
      have c4 : hNorm (f ω) ≤ r * (∑ i, ‖y ω i‖ + hNorm (z ω)) := by rw [mul_add]; linarith
      have c5 := pow_le_pow_left₀ (hNorm_nonneg _) c4 2
      rwa [mul_pow, hr2, hNorm_sq] at c5
    have h3 : ∀ ω, tNorm T (trans lam f ω) ^ 2 ≤
        ‖T (trans lam f ω)‖ ^ 2 + eSum (trans lam f ω) ^ 2 := by
      intro ω
      unfold tNorm
      rcases max_choice ‖T (trans lam f ω)‖ (eSum (trans lam f ω)) with h | h <;> rw [h]
      · linarith [sq_nonneg (eSum (trans lam f ω))]
      · linarith [sq_nonneg ‖T (trans lam f ω)‖]
    refine (avg_mono h3).trans ?_
    rw [avg_add, hK]
    linarith
  have hlim : avg (fun ω => tNorm T (trans lam f ω) ^ 2) ≤ K * avg fun ω => eSum (f ω) ^ 2 := by
    set a := avg fun ω => eSum (f ω) with ha
    have ha0 : 0 ≤ a := avg_nonneg fun ω => eSum_nonneg _
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := min 1 (ε / (K * (2 * a + 1))) with hδ
    have hd : 0 < K * (2 * a + 1) := by positivity
    have hδ0 : 0 < δ := lt_min one_pos (div_pos hε hd)
    have h := main δ hδ0
    have e : avg (fun ω => (eSum (f ω) + δ) ^ 2) = avg (fun ω => eSum (f ω) ^ 2) +
        (2 * δ * a + δ ^ 2) := by
      have e1 : (fun ω => (eSum (f ω) + δ) ^ 2) = fun ω => eSum (f ω) ^ 2 +
          (2 * δ * eSum (f ω) + δ ^ 2) := by funext ω; ring
      rw [e1, avg_add, avg_add, avg_const_mul, avg_const]
    rw [e, mul_add] at h
    have h4 : K * (2 * δ * a + δ ^ 2) ≤ ε := by
      have h5 : δ ^ 2 ≤ δ := by
        rw [sq]; exact mul_le_of_le_one_left hδ0.le (min_le_left _ _)
      have h6 : K * (2 * δ * a + δ ^ 2) ≤ δ * (K * (2 * a + 1)) := by
        have := mul_le_mul_of_nonneg_left h5 hK0.le
        linarith
      refine h6.trans ?_
      rw [← le_div_iff₀ hd]
      exact min_le_right _ _
    linarith
  refine hlim.trans (mul_le_mul_of_nonneg_left (avg_mono fun ω => ?_) hK0.le)
  exact pow_le_pow_left₀ (eSum_nonneg _) (le_max_right _ _) 2

/-! ### The estimate for the matrix of partial sums -/

theorem bLevel_lt : bLevel < 101.9 := by
  have h2 : Real.sqrt 2 * cS = Real.sqrt 3 := by
    rw [cS, ← Real.sqrt_mul (by norm_num)]; norm_num
  have h3 : Real.sqrt 3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h4 : cU < 2.1214 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h5 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have e : bLevel = 9 / 2 + 18 * (Real.sqrt 3 * (1 + cU)) := by rw [bLevel, ← h2]; ring
  have h6 : Real.sqrt 3 * (1 + cU) < 1.7321 * 3.1214 :=
    mul_lt_mul'' h3 (by linarith) h5.le (by linarith [cU_pos])
  rw [e]
  linarith

theorem kOp_trans_sq_le {m n : ℕ} {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1)
    (f : Cube m → Cube n → ℂ) :
    avg (fun ω => ‖kOp (trans lam f ω)‖ ^ 2) ≤
      76.4 ^ 2 * n * avg fun ω => (∑ i, ‖f ω i‖) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : ∀ x : Cube 0 → ℂ, kOp x = 0 := fun x => rfl
    simp only [h, norm_zero, Nat.cast_zero, mul_zero, zero_mul]
    simp [avg_const]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set a := 76.4 * Real.sqrt n with ha
  have ha0 : 0 < a := mul_pos (by norm_num) (Real.sqrt_pos.2 hn')
  have ha2 : a ^ 2 = 76.4 ^ 2 * n := by rw [ha, mul_pow, Real.sq_sqrt hn'.le]
  have h1 : 2.52 * cPos n ≤ a := by
    refine (sq_le_sq₀ (mul_nonneg (by norm_num) (cPos_nonneg n)) ha0.le).1 ?_
    rw [mul_pow, cPos_sq, ha2]
    have := mul_lt_mul_of_pos_left bLevel_lt hn'
    linarith
  have h2 : 16 * cPos n ^ 3 ≤ a ^ 3 := by
    have h3 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (cPos_nonneg n)) h1 3
    rw [mul_pow] at h3
    have h4 : 0 ≤ cPos n ^ 3 := pow_nonneg (cPos_nonneg n) 3
    linarith
  rw [← ha2]
  exact kOp_trans_L2 hl ha0 h2 f

/-- The operator of partial sums composed with a transform, from `L²(ℓ¹)` to `L²(ℓ^∞)`. -/
theorem sOp_trans_sq_le {m n : ℕ} {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1)
    (f : Cube m → Cube n → ℂ) :
    avg (fun ω => ‖sOp (trans lam f ω)‖ ^ 2) ≤
      (1 + 38.2 ^ 2) * (n + 1) * avg fun ω => (∑ i, ‖f ω i‖) ^ 2 := by
  set Q := avg fun ω => (∑ i, ‖f ω i‖) ^ 2 with hQ
  have h1 : avg (fun ω => ‖∑ i, trans lam f ω i‖ ^ 2) ≤ Q := by
    have e : ∀ ω, ∑ i, trans lam f ω i = trans lam (fun η => ∑ i, f η i) ω := fun ω => by
      have := trans_map (∑ i, LinearMap.proj (R := ℂ) (φ := fun _ : Cube n => ℂ) i) lam f ω
      simpa using this.symm
    simp only [e]
    have h := avg_sq_norm_trans_le hl fun η => ∑ i, f η i
    have h' : avg (fun ω => ‖∑ i, f ω i‖ ^ 2) ≤ Q := avg_mono fun ω =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    linarith [sq_nonneg ‖avg fun η => ∑ i, f η i‖]
  have h2 : avg (fun ω => ∑ i, ‖trans lam f ω i‖ ^ 2) ≤ Q := by
    have h3 : avg (fun ω => ∑ i, ‖f ω i‖ ^ 2) ≤ Q := avg_mono fun ω => by
      rw [sq, sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (single_le_sum (fun j _ => norm_nonneg (f ω j)) (mem_univ i)) (norm_nonneg _)
    refine le_trans ?_ h3
    rw [avg_sum, avg_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [trans_apply]
    have h := avg_sq_norm_trans_le hl fun η => f η i
    linarith [sq_nonneg ‖avg fun η => f η i‖]
  have h3 := kOp_trans_sq_le hl f
  have hpt : ∀ ω, ‖sOp (trans lam f ω)‖ ^ 2 ≤ (1 + 38.2 ^ 2) / 2 * ‖∑ i, trans lam f ω i‖ ^ 2 +
      (1 + 38.2 ^ 2) / 2 * ∑ i, ‖trans lam f ω i‖ ^ 2 +
      (1 + 38.2 ^ 2) / 76.4 ^ 2 * ‖kOp (trans lam f ω)‖ ^ 2 := by
    intro ω
    set x := trans lam f ω
    obtain ⟨i, hi⟩ := exists_norm_eq (sOp x)
    have a1 : 2 * ‖sOp x‖ ≤ ‖∑ j, x j‖ + ‖x i‖ + ‖kOp x‖ := by
      have := congrArg norm (two_mul_sOp x i)
      rw [norm_mul, Complex.norm_ofNat, hi] at this
      rw [this]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_le_pi_norm (kOp x) i))
    have a2 : ‖x i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 :=
      single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    have a3 := pow_le_pow_left₀ (by positivity) a1 2
    set p := ‖∑ j, x j‖
    set q := ‖x i‖
    set r := ‖kOp x‖
    linarith [sq_nonneg (p - q), sq_nonneg (38.2 ^ 2 * (p + q) - r)]
  refine (avg_mono hpt).trans ?_
  rw [avg_add, avg_add, avg_const_mul, avg_const_mul, avg_const_mul]
  linarith

/-- Transforms which include the initial term, with multiplier `c`. -/
noncomputable def transFull {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] {n : ℕ} (c : ℂ)
    (lam : ℕ → ℂ) (f : Cube n → V) (ω : Cube n) : V := c • avg f + trans lam f ω

/-- The sequence `c, lam 0, lam 1, …`. -/
def consSeq (c : ℂ) (lam : ℕ → ℂ) : ℕ → ℂ
  | 0 => c
  | k + 1 => lam k

/-- An estimate for all transforms without the initial term implies the same estimate for all
transforms with the initial term. -/
theorem transFull_le {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
    {Φ : V → ℝ} (hΦ : ∀ x, Φ (-x) = Φ x) {K : ℝ}
    (h : ∀ (m : ℕ) (lam : ℕ → ℂ), (∀ k, ‖lam k‖ ≤ 1) → ∀ f : Cube m → V,
      avg (fun ω => Φ (trans lam f ω)) ≤ K * avg fun ω => Φ (f ω))
    {m : ℕ} {c : ℂ} (hc : ‖c‖ ≤ 1) {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1) (f : Cube m → V) :
    avg (fun ω => Φ (transFull c lam f ω)) ≤ K * avg fun ω => Φ (f ω) := by
  set F : Cube (m + 1) → V := fun ω => (if ω 0 then (1 : ℂ) else -1) • f (Fin.tail ω) with hF
  have F1 : ∀ ω : Cube m, F (Fin.cons true ω) = f ω := fun ω => by simp [hF]
  have F2 : ∀ ω : Cube m, F (Fin.cons false ω) = (-1 : ℂ) • f ω := fun ω => by simp [hF]
  have hF0 : avg F = 0 := by
    rw [avg_succ]; simp only [F1, F2]
    rw [avg_smul, neg_one_smul, add_neg_cancel, smul_zero]
  have T1 : ∀ ω : Cube m, trans (consSeq c lam) F (Fin.cons true ω) =
      transFull c lam f ω := by
    intro ω
    rw [trans_cons, hF0, sub_zero]
    simp only [F1]; rfl
  have T2 : ∀ ω : Cube m, trans (consSeq c lam) F (Fin.cons false ω) =
      -transFull c lam f ω := by
    intro ω
    rw [trans_cons, hF0, sub_zero]
    simp only [F2]
    rw [avg_smul, trans_smul]
    simp only [neg_one_smul, smul_neg]
    rw [← neg_add]; rfl
  have h1 := h (m + 1) (consSeq c lam) (fun k => by cases k; exacts [hc, hl _]) F
  rw [avg_succ, avg_succ fun ω => Φ (F ω)] at h1
  simp only [T1, T2, F1, F2, neg_one_smul, hΦ, smul_eq_mul] at h1
  linarith

/-- **The dyadic UMD constant.**  For all dyadic martingales with values in the space with norm
`xNorm`, transforms with multipliers in the unit disc are bounded in `L²` by `39 √(n+1)`. -/
theorem dyadic_umd_bound {m n : ℕ} {c : ℂ} (hc : ‖c‖ ≤ 1) {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1)
    (f : Cube m → Cube n → ℂ) :
    Real.sqrt (avg fun ω => xNorm (transFull c lam f ω) ^ 2) ≤
      39 * Real.sqrt (n + 1) * Real.sqrt (avg fun ω => xNorm (f ω) ^ 2) := by
  have hn : (0 : ℝ) ≤ n + 1 := by positivity
  have hT : ∀ x : Cube n → ℂ, ‖sLin n x‖ ^ 2 ≤ (n + 1) * hSq x := fun x => by
    obtain ⟨i, hi⟩ := exists_norm_eq (sOp x)
    change ‖sOp x‖ ^ 2 ≤ _
    rw [← hi]; exact sOp_sq_le_hSq x i
  have key : avg (fun ω => xNorm (transFull c lam f ω) ^ 2) ≤
      39 ^ 2 * (n + 1) * avg fun ω => xNorm (f ω) ^ 2 := by
    refine transFull_le (Φ := fun x : Cube n → ℂ => tSemi (sLin n) x ^ 2)
      (fun x => by rw [map_neg_eq_map]) (fun m lam hl f => ?_) hc hl f
    refine (transfer hl (sLin n) hT (M := 1 + 38.2 ^ 2) (by norm_num)
      (fun g => sOp_trans_sq_le hl g) f).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (avg_nonneg fun ω => sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (by norm_num) hn
  refine (Real.sqrt_le_sqrt key).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

end HilbertUmdAllExponents.Dyadic
