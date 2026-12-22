import HilbertUmdAllExponents.Line.Cubic

/-!
# The spaces `X_n` and `Y_n`

The coordinates are indexed by `Fin (2 ^ n)`.  The Hilbert space norm is the Euclidean norm of the
family of all sums over dyadic blocks, the norm `E_n` is the infimum norm of the sum of `ℓ¹` and this
Hilbert space, and the norms of `X_n` and `Y_n` are the maxima of the norm of `E_n` and the supremum
norm of the image under the summation matrix and under the matrix `D_n`, respectively.
-/

open Finset

namespace HilbertUmdAllExponents.Line

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The sum over the block `{b 2^(n-s), …, (b+1) 2^(n-s) - 1}`. -/
def blockSum (x : Fin (2 ^ n) → 𝕜) (s b : ℕ) : 𝕜 :=
  ∑ j : Fin (2 ^ n), if b * 2 ^ (n - s) ≤ j ∧ j < (b + 1) * 2 ^ (n - s) then x j else 0

/-- The family of all block sums, as an element of a Euclidean space. -/
def blockMap (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    (Fin (2 ^ n) → 𝕜) →ₗ[𝕜] EuclideanSpace 𝕜 (Σ s : Fin (n + 1), Fin (2 ^ (s : ℕ))) where
  toFun x := WithLp.toLp 2 fun p => blockSum x p.1 p.2
  map_add' x y := by
    ext p
    simp only [blockSum, PiLp.add_apply, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  map_smul' c x := by
    ext p
    simp only [blockSum, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp

/-- The norm of `H_n`. -/
noncomputable def hNorm (x : Fin (2 ^ n) → 𝕜) : ℝ := ‖blockMap 𝕜 n x‖

/-- The norm of `ℓ¹`. -/
noncomputable def l1Norm (x : Fin (2 ^ n) → 𝕜) : ℝ := ∑ i, ‖x i‖

/-- The norm of `E_n = ℓ¹ + H_n`. -/
noncomputable def eNorm (x : Fin (2 ^ n) → 𝕜) : ℝ := ⨅ u : Fin (2 ^ n) → 𝕜, l1Norm u + hNorm (x - u)

/-- The summation matrix. -/
def summation (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : (Fin (2 ^ n) → 𝕜) →ₗ[𝕜] (Fin (2 ^ n) → 𝕜) where
  toFun x i := ∑ j, if j ≤ i then x j else 0
  map_add' x y := by
    ext i; simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  map_smul' c x := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp

/-- The matrix `D_n`. -/
def dyadicMatrix (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : (Fin (2 ^ n) → 𝕜) →ₗ[𝕜] (Fin (2 ^ n) → 𝕜) where
  toFun x i := ∑ j : Fin (2 ^ n), dyadicSign n i j • x j
  map_add' x y := by ext i; simp [smul_add, sum_add_distrib]
  map_smul' c x := by
    ext i; simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun j _ => smul_comm _ _ _

/-! ### Elementary estimates -/

lemma hNorm_sq (x : Fin (2 ^ n) → 𝕜) :
    hNorm x ^ 2 = ∑ s ∈ range (n + 1), ∑ b ∈ range (2 ^ s), ‖blockSum x s b‖ ^ 2 := by
  rw [hNorm, EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, sum_range]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_range]; rfl

lemma hNorm_nonneg (x : Fin (2 ^ n) → 𝕜) : 0 ≤ hNorm x := norm_nonneg _

lemma hNorm_add_le (x y : Fin (2 ^ n) → 𝕜) : hNorm (x + y) ≤ hNorm x + hNorm y := by
  rw [hNorm, map_add]; exact norm_add_le _ _

lemma hNorm_smul (c : 𝕜) (x : Fin (2 ^ n) → 𝕜) : hNorm (c • x) = ‖c‖ * hNorm x := by
  rw [hNorm, map_smul, norm_smul]; rfl

lemma l1Norm_nonneg (x : Fin (2 ^ n) → 𝕜) : 0 ≤ l1Norm x := sum_nonneg fun _ _ => norm_nonneg _

lemma l1Norm_add_le (x y : Fin (2 ^ n) → 𝕜) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  rw [l1Norm, l1Norm, l1Norm, ← sum_add_distrib]
  exact sum_le_sum fun i _ => norm_add_le _ _

lemma l1Norm_smul (c : 𝕜) (x : Fin (2 ^ n) → 𝕜) : l1Norm (c • x) = ‖c‖ * l1Norm x := by
  simp [l1Norm, mul_sum]

/-- Each level of the tree contributes at most the square of the `ℓ¹` norm. -/
lemma sum_blockSum_le (x : Fin (2 ^ n) → 𝕜) (s : ℕ) :
    ∑ b ∈ range (2 ^ s), ‖blockSum x s b‖ ≤ l1Norm x := by
  calc _ ≤ ∑ b ∈ range (2 ^ s), ∑ j : Fin (2 ^ n),
      if b * 2 ^ (n - s) ≤ j ∧ j < (b + 1) * 2 ^ (n - s) then ‖x j‖ else 0 := by
        refine sum_le_sum fun b _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        split_ifs <;> simp
    _ = ∑ j : Fin (2 ^ n), ∑ b ∈ range (2 ^ s),
      if b * 2 ^ (n - s) ≤ j ∧ j < (b + 1) * 2 ^ (n - s) then ‖x j‖ else 0 := sum_comm
    _ ≤ _ := by
        refine sum_le_sum fun j _ => ?_
        have hp : 0 < 2 ^ (n - s) := by positivity
        have : ∀ b, (b * 2 ^ (n - s) ≤ (j : ℕ) ∧ (j : ℕ) < (b + 1) * 2 ^ (n - s)) ↔
            (j : ℕ) / 2 ^ (n - s) = b := fun b => by
          rw [Nat.div_eq_iff hp]
          constructor
          · rintro ⟨h1, h2⟩; constructor
            · exact h1
            · have : (b + 1) * 2 ^ (n - s) = b * 2 ^ (n - s) + 2 ^ (n - s) := by ring
              omega
          · rintro ⟨h1, h2⟩; constructor
            · exact h1
            · have : (b + 1) * 2 ^ (n - s) = b * 2 ^ (n - s) + 2 ^ (n - s) := by ring
              omega
        simp only [this]
        rw [sum_ite_eq]
        split_ifs <;> simp

lemma hNorm_le_l1Norm (x : Fin (2 ^ n) → 𝕜) : hNorm x ≤ √(n + 1) * l1Norm x := by
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (l1Norm_nonneg x)) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity), hNorm_sq]
  calc _ ≤ ∑ _s ∈ range (n + 1), l1Norm x ^ 2 := by
        refine sum_le_sum fun s _ => ?_
        refine (sum_sq_le_sq_sum_of_nonneg fun b _ => norm_nonneg _).trans ?_
        exact pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) (sum_blockSum_le x s) 2
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-! ### The recursive structure -/

/-- The left half of a vector. -/
def leftHalf (x : Fin (2 ^ (n + 1)) → 𝕜) (i : Fin (2 ^ n)) : 𝕜 :=
  x ⟨i, i.2.trans (by rw [pow_succ]; have := Nat.two_pow_pos n; omega)⟩

/-- The right half of a vector. -/
def rightHalf (x : Fin (2 ^ (n + 1)) → 𝕜) (i : Fin (2 ^ n)) : 𝕜 :=
  x ⟨2 ^ n + i, by have := i.2; rw [pow_succ]; omega⟩

lemma sum_halves {M : Type*} [AddCommMonoid M] (φ : Fin (2 ^ (n + 1)) → M) :
    ∑ j, φ j = ∑ j : Fin (2 ^ n), φ ⟨j, j.2.trans (by rw [pow_succ]; have := Nat.two_pow_pos n; omega)⟩ +
      ∑ j : Fin (2 ^ n), φ ⟨2 ^ n + j, by have := j.2; rw [pow_succ]; omega⟩ := by
  set ψ : ℕ → M := fun j => if h : j < 2 ^ (n + 1) then φ ⟨j, h⟩ else 0 with hψ
  have e : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  have h1 : ∑ j, φ j = ∑ j ∈ range (2 ^ (n + 1)), ψ j := by
    rw [sum_range]; exact sum_congr rfl fun j _ => by simp [hψ]
  rw [h1, show range (2 ^ (n + 1)) = range (2 ^ n + 2 ^ n) from congrArg range e, sum_range_add,
    sum_range, sum_range]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    have : (j : ℕ) < 2 ^ (n + 1) := by have := j.2; omega
    simp [hψ, this]
  · refine sum_congr rfl fun j _ => ?_
    have : 2 ^ n + (j : ℕ) < 2 ^ (n + 1) := by have := j.2; omega
    simp [hψ, this]

lemma blockSum_zero (x : Fin (2 ^ n) → 𝕜) : blockSum x 0 0 = ∑ j, x j := by
  refine sum_congr rfl fun j _ => ?_
  rw [ite_eq_left]
  simp

lemma blockSum_left (x : Fin (2 ^ (n + 1)) → 𝕜) {s b : ℕ} (hs : s ≤ n) (hb : b < 2 ^ s) :
    blockSum x (s + 1) b = blockSum (leftHalf x) s b := by
  have e : n + 1 - (s + 1) = n - s := by omega
  have h2 : (b + 1) * 2 ^ (n - s) ≤ 2 ^ n := by
    calc _ ≤ 2 ^ s * 2 ^ (n - s) := Nat.mul_le_mul_right _ hb
      _ = 2 ^ n := by rw [← pow_add]; congr 1; omega
  rw [blockSum, sum_halves, e, blockSum]
  refine (congrArg₂ (· + ·) rfl (sum_eq_zero fun j _ => ?_)).trans (add_zero _)
  refine ite_eq_right fun h => ?_
  have h3 : 2 ^ n + (j : ℕ) < (b + 1) * 2 ^ (n - s) := h.2
  omega

lemma blockSum_right (x : Fin (2 ^ (n + 1)) → 𝕜) {s : ℕ} (b : ℕ) (hs : s ≤ n) :
    blockSum x (s + 1) (2 ^ s + b) = blockSum (rightHalf x) s b := by
  have e : n + 1 - (s + 1) = n - s := by omega
  have h1 : 2 ^ s * 2 ^ (n - s) = 2 ^ n := by rw [← pow_add]; congr 1; omega
  have h2 : (2 ^ s + b) * 2 ^ (n - s) = 2 ^ n + b * 2 ^ (n - s) := by rw [add_mul, h1]
  have h3 : (2 ^ s + b + 1) * 2 ^ (n - s) = 2 ^ n + (b + 1) * 2 ^ (n - s) := by
    rw [add_assoc, add_mul, h1]
  rw [blockSum, sum_halves, e, h2, h3, blockSum]
  refine (congrArg₂ (· + ·) (sum_eq_zero fun j _ => ?_) (sum_congr rfl fun j _ => ?_)).trans
    (zero_add _)
  · refine ite_eq_right fun h => ?_
    have h4 : 2 ^ n + b * 2 ^ (n - s) ≤ (j : ℕ) := h.1
    have := j.2
    omega
  · refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    change 2 ^ n + b * 2 ^ (n - s) ≤ 2 ^ n + (j : ℕ) ∧
      2 ^ n + (j : ℕ) < 2 ^ n + (b + 1) * 2 ^ (n - s) ↔ _
    constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> omega

/-- The recursion for the norm of `H_n`. -/
lemma hNorm_succ_sq (x : Fin (2 ^ (n + 1)) → 𝕜) :
    hNorm x ^ 2 = ‖∑ j, x j‖ ^ 2 + (hNorm (leftHalf x) ^ 2 + hNorm (rightHalf x) ^ 2) := by
  rw [hNorm_sq, hNorm_sq, hNorm_sq, sum_range_succ', add_comm, ← sum_add_distrib]
  congr 1
  · simp [blockSum_zero]
  · refine sum_congr rfl fun s hs => ?_
    have hs : s ≤ n := by have := mem_range.1 hs; omega
    rw [show 2 ^ (s + 1) = 2 ^ s + 2 ^ s by ring, sum_range_add]
    congr 1
    · exact sum_congr rfl fun b hb => by rw [blockSum_left x hs (mem_range.1 hb)]
    · exact sum_congr rfl fun b _ => by rw [blockSum_right x b hs]

lemma sum_sq_le_hNorm (x : Fin (2 ^ n) → 𝕜) : ‖∑ j, x j‖ ^ 2 ≤ hNorm x ^ 2 := by
  rw [hNorm_sq, sum_range_succ']
  have h0 : ∑ b ∈ range (2 ^ 0), ‖blockSum x 0 b‖ ^ 2 = ‖∑ j, x j‖ ^ 2 := by simp [blockSum_zero]
  rw [h0]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

lemma norm_coord_le_hNorm : ∀ {n : ℕ} (x : Fin (2 ^ n) → 𝕜) (i : Fin (2 ^ n)), ‖x i‖ ≤ hNorm x := by
  intro n
  induction n with
  | zero =>
    intro x i
    refine abs_le_of_sq_le_sq' ?_ (hNorm_nonneg x) |>.2
    refine le_trans (le_of_eq ?_) (sum_sq_le_hNorm x)
    have : Subsingleton (Fin (2 ^ 0)) := by rw [pow_zero]; infer_instance
    rw [Fintype.sum_subsingleton _ i]
  | succ n ih =>
    intro x i
    refine abs_le_of_sq_le_sq' ?_ (hNorm_nonneg x) |>.2
    rw [hNorm_succ_sq]
    by_cases hi : (i : ℕ) < 2 ^ n
    · have h1 := ih (leftHalf x) ⟨i, hi⟩
      have h2 : leftHalf x ⟨i, hi⟩ = x i := rfl
      rw [h2] at h1
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith [sq_nonneg ‖∑ j, x j‖, sq_nonneg (hNorm (rightHalf x))]
    · have hi2 : (i : ℕ) < 2 ^ n + 2 ^ n := lt_of_lt_of_eq i.2 (by ring)
      have hi3 : (i : ℕ) - 2 ^ n < 2 ^ n := by omega
      have h1 := ih (rightHalf x) ⟨i - 2 ^ n, hi3⟩
      have h2 : rightHalf x ⟨i - 2 ^ n, hi3⟩ = x i := by
        simp only [rightHalf]; congr 1; ext; simp only; omega
      rw [h2] at h1
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith [sq_nonneg ‖∑ j, x j‖, sq_nonneg (hNorm (leftHalf x))]

lemma add_sq_le_succ {k a b s t : ℝ} (hk : 0 < k) (h1 : a ^ 2 ≤ k * s) (h2 : b ^ 2 ≤ t) :
    (a + b) ^ 2 ≤ (k + 1) * (s + t) := by
  have hs : a ^ 2 / k ≤ s := by rw [div_le_iff₀ hk]; linarith
  have h3 : (a + b) ^ 2 ≤ (k + 1) * (a ^ 2 / k + b ^ 2) := by
    have : (k + 1) * (a ^ 2 / k + b ^ 2) - (a + b) ^ 2 = (a - k * b) ^ 2 / k := by field_simp; ring
    have : 0 ≤ (a - k * b) ^ 2 / k := by positivity
    linarith
  exact h3.trans (mul_le_mul_of_nonneg_left (add_le_add hs h2) (by linarith))

lemma recursion_bound (A : ∀ n : ℕ, (Fin (2 ^ n) → 𝕜) → Fin (2 ^ n) → 𝕜)
    (h0 : ∀ x i, ‖A 0 x i‖ ≤ ‖∑ j, x j‖)
    (hl : ∀ n (x : Fin (2 ^ (n + 1)) → 𝕜) (i : Fin (2 ^ (n + 1))), ∃ k : Fin (2 ^ n),
      ‖A (n + 1) x i‖ ≤ ‖A n (leftHalf x) k‖ + ‖∑ j, rightHalf x j‖ ∨
      ‖A (n + 1) x i‖ ≤ ‖A n (rightHalf x) k‖ + ‖∑ j, leftHalf x j‖) :
    ∀ n (x : Fin (2 ^ n) → 𝕜) i, ‖A n x i‖ ^ 2 ≤ (n + 1) * hNorm x ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro x i
    have := pow_le_pow_left₀ (norm_nonneg _) (h0 x i) 2
    simpa using this.trans (sum_sq_le_hNorm x)
  | succ n ih =>
    intro x i
    have hk : (0 : ℝ) < n + 1 := by positivity
    obtain ⟨k, h | h⟩ := hl n x i
    · have h1 := add_sq_le_succ hk (ih (leftHalf x) k) (sum_sq_le_hNorm (rightHalf x))
      refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (h1.trans ?_)
      rw [hNorm_succ_sq]; push_cast
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [sq_nonneg ‖∑ j, x j‖]
    · have h1 := add_sq_le_succ hk (ih (rightHalf x) k) (sum_sq_le_hNorm (leftHalf x))
      refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (h1.trans ?_)
      rw [hNorm_succ_sq]; push_cast
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [sq_nonneg ‖∑ j, x j‖]

/-- A bound for the supremum norm by the norm of `H_n`. -/
def BoundedOnH (T : (Fin (2 ^ n) → 𝕜) →ₗ[𝕜] (Fin (2 ^ n) → 𝕜)) : Prop :=
  ∀ x, ‖T x‖ ≤ √(n + 1) * hNorm x

lemma boundedOnH_of_sq {T : (Fin (2 ^ n) → 𝕜) →ₗ[𝕜] (Fin (2 ^ n) → 𝕜)}
    (h : ∀ x i, ‖T x i‖ ^ 2 ≤ (n + 1) * hNorm x ^ 2) : BoundedOnH T := by
  intro x
  have h0 : 0 ≤ √(n + 1) * hNorm x := mul_nonneg (Real.sqrt_nonneg _) (hNorm_nonneg x)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun i => ?_
  refine abs_le_of_sq_le_sq' ?_ h0 |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact h x i

lemma dyadicMatrix_bounded (n : ℕ) : BoundedOnH (dyadicMatrix 𝕜 n) := by
  refine boundedOnH_of_sq (recursion_bound (fun n x => dyadicMatrix 𝕜 n x) ?_ ?_ n)
  · intro x i
    simp [dyadicMatrix, dyadicSign]
  · intro n x i
    by_cases hi : (i : ℕ) < 2 ^ n
    · refine ⟨⟨i, hi⟩, Or.inl ?_⟩
      have : dyadicMatrix 𝕜 (n + 1) x i = dyadicMatrix 𝕜 n (leftHalf x) ⟨i, hi⟩ +
          ((-1 : ℝ) ^ (n + 1)) • ∑ j, rightHalf x j := by
        simp only [dyadicMatrix, LinearMap.coe_mk, AddHom.coe_mk]
        rw [sum_halves, smul_sum]
        congr 1
        · exact sum_congr rfl fun j _ => by simp only; rw [dyadicSign_ll hi j.2]; rfl
        · exact sum_congr rfl fun j _ => by simp only; rw [dyadicSign_lr _ hi]; rfl
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]; simp
    · have hi2 : (i : ℕ) < 2 ^ n + 2 ^ n := lt_of_lt_of_eq i.2 (by ring)
      have hi3 : (i : ℕ) - 2 ^ n < 2 ^ n := by omega
      have hi4 : (i : ℕ) = 2 ^ n + (i - 2 ^ n) := by omega
      refine ⟨⟨i - 2 ^ n, hi3⟩, Or.inr ?_⟩
      have : dyadicMatrix 𝕜 (n + 1) x i = ((-1 : ℝ) ^ (n + 1)) • ∑ j, leftHalf x j +
          dyadicMatrix 𝕜 n (rightHalf x) ⟨i - 2 ^ n, hi3⟩ := by
        simp only [dyadicMatrix, LinearMap.coe_mk, AddHom.coe_mk]
        rw [sum_halves, smul_sum]
        congr 1
        · exact sum_congr rfl fun j _ => by simp only; rw [hi4, dyadicSign_rl _ j.2]; rfl
        · refine sum_congr rfl fun j _ => ?_
          simp only
          conv_lhs => rw [hi4]
          rw [dyadicSign_rr hi3 j.2]; rfl
      rw [this, add_comm]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]; simp

lemma summation_bounded (n : ℕ) : BoundedOnH (summation 𝕜 n) := by
  refine boundedOnH_of_sq (recursion_bound (fun n x => summation 𝕜 n x) ?_ ?_ n)
  · intro x i
    have : Subsingleton (Fin (2 ^ 0)) := by rw [pow_zero]; infer_instance
    have h : ∀ j : Fin (2 ^ 0), j ≤ i := fun j => le_of_eq (Subsingleton.elim _ _)
    simp [summation, h]
  · intro n x i
    by_cases hi : (i : ℕ) < 2 ^ n
    · refine ⟨⟨i, hi⟩, Or.inl ?_⟩
      have : summation 𝕜 (n + 1) x i = summation 𝕜 n (leftHalf x) ⟨i, hi⟩ := by
        simp only [summation, LinearMap.coe_mk, AddHom.coe_mk]
        rw [sum_halves]
        refine (congrArg₂ (· + ·) rfl (sum_eq_zero fun j _ => ?_)).trans (add_zero _)
        refine ite_eq_right fun h => ?_
        have h1 : 2 ^ n + (j : ℕ) ≤ (i : ℕ) := h
        omega
      rw [this]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · have hi2 : (i : ℕ) < 2 ^ n + 2 ^ n := lt_of_lt_of_eq i.2 (by ring)
      have hi3 : (i : ℕ) - 2 ^ n < 2 ^ n := by omega
      refine ⟨⟨i - 2 ^ n, hi3⟩, Or.inr ?_⟩
      have : summation 𝕜 (n + 1) x i = ∑ j, leftHalf x j +
          summation 𝕜 n (rightHalf x) ⟨i - 2 ^ n, hi3⟩ := by
        simp only [summation, LinearMap.coe_mk, AddHom.coe_mk]
        rw [sum_halves]
        congr 1
        · refine sum_congr rfl fun j _ => ?_
          refine ite_eq_left ?_
          change (j : ℕ) ≤ (i : ℕ)
          have := j.2; omega
        · refine sum_congr rfl fun j _ => ?_
          refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
          change 2 ^ n + (j : ℕ) ≤ (i : ℕ) ↔ (j : ℕ) ≤ (i : ℕ) - 2 ^ n
          omega
      rw [this, add_comm]
      exact norm_add_le _ _

/-! ### The norm of `E_n` -/

lemma eNorm_bddBelow (x : Fin (2 ^ n) → 𝕜) :
    BddBelow (Set.range fun u : Fin (2 ^ n) → 𝕜 => l1Norm u + hNorm (x - u)) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact add_nonneg (l1Norm_nonneg _) (hNorm_nonneg _)⟩

lemma eNorm_le (x u : Fin (2 ^ n) → 𝕜) : eNorm x ≤ l1Norm u + hNorm (x - u) :=
  ciInf_le (eNorm_bddBelow x) u

lemma eNorm_le_hNorm (x : Fin (2 ^ n) → 𝕜) : eNorm x ≤ hNorm x := by
  simpa [l1Norm] using eNorm_le x 0

lemma eNorm_le_l1Norm (x : Fin (2 ^ n) → 𝕜) : eNorm x ≤ l1Norm x := by
  simpa [hNorm] using eNorm_le x x

lemma one_le_sqrt_succ (n : ℕ) : 1 ≤ √((n : ℝ) + 1) := by
  rw [Real.one_le_sqrt]; linarith [Nat.cast_nonneg (α := ℝ) n]

lemma hNorm_le_eNorm (x : Fin (2 ^ n) → 𝕜) : hNorm x ≤ √(n + 1) * eNorm x := by
  have hs := one_le_sqrt_succ n
  rw [← div_le_iff₀' (by linarith)]
  refine le_ciInf fun u => ?_
  rw [div_le_iff₀' (by linarith), mul_add]
  calc hNorm x = hNorm (u + (x - u)) := by congr 1; abel
    _ ≤ hNorm u + hNorm (x - u) := hNorm_add_le _ _
    _ ≤ _ := add_le_add (hNorm_le_l1Norm u) (le_mul_of_one_le_left (hNorm_nonneg _) hs)

lemma eNorm_nonneg (x : Fin (2 ^ n) → 𝕜) : 0 ≤ eNorm x :=
  Real.iInf_nonneg fun _ => add_nonneg (l1Norm_nonneg _) (hNorm_nonneg _)

lemma eNorm_exists_lt (x : Fin (2 ^ n) → 𝕜) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u, l1Norm u + hNorm (x - u) < eNorm x + δ :=
  exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hδ)

lemma eNorm_add_le (x y : Fin (2 ^ n) → 𝕜) : eNorm (x + y) ≤ eNorm x + eNorm y := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨u, hu⟩ := eNorm_exists_lt x (half_pos hδ)
  obtain ⟨v, hv⟩ := eNorm_exists_lt y (half_pos hδ)
  have h1 := eNorm_le (x + y) (u + v)
  have h2 := l1Norm_add_le u v
  have h3 := hNorm_add_le (x - u) (y - v)
  rw [show x - u + (y - v) = x + y - (u + v) by abel] at h3
  linarith

lemma eNorm_smul_le (c : 𝕜) (x : Fin (2 ^ n) → 𝕜) : eNorm (c • x) ≤ ‖c‖ * eNorm x := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨u, hu⟩ := eNorm_exists_lt x (δ := δ / (‖c‖ + 1)) (by positivity)
  have h1 := eNorm_le (c • x) (c • u)
  rw [← smul_sub, l1Norm_smul, hNorm_smul, ← mul_add] at h1
  have h2 := mul_le_mul_of_nonneg_left hu.le (norm_nonneg c)
  have h3 : ‖c‖ * (δ / (‖c‖ + 1)) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg c]
  linarith

lemma eNorm_smul (c : 𝕜) (x : Fin (2 ^ n) → 𝕜) : eNorm (c • x) = ‖c‖ * eNorm x := by
  refine le_antisymm (eNorm_smul_le c x) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using eNorm_nonneg _
  · have := eNorm_smul_le c⁻¹ (c • x)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at this
    rwa [← div_eq_inv_mul, le_div_iff₀' (norm_pos_iff.2 hc)] at this

/-! ### Graph norms -/

/-- The norm `max (‖T x‖_∞, ‖x‖_{E_n})`. -/
noncomputable def graphNorm (T : (Fin (2 ^ n) → 𝕜) →ₗ[𝕜] (Fin (2 ^ n) → 𝕜)) (x : Fin (2 ^ n) → 𝕜) : ℝ :=
  max ‖T x‖ (eNorm x)

/-- `𝕜 ^ (2 ^ n)` with the norm `max (‖T x‖_∞, ‖x‖_{E_n})`. -/
def GraphSpace (_T : (Fin (2 ^ n) → 𝕜) →ₗ[𝕜] (Fin (2 ^ n) → 𝕜)) : Type _ := Fin (2 ^ n) → 𝕜

variable (T : (Fin (2 ^ n) → 𝕜) →ₗ[𝕜] (Fin (2 ^ n) → 𝕜))

instance graphAddCommGroup : AddCommGroup (GraphSpace T) := inferInstanceAs (AddCommGroup (Fin (2 ^ n) → 𝕜))
instance graphModule : Module 𝕜 (GraphSpace T) := inferInstanceAs (Module 𝕜 (Fin (2 ^ n) → 𝕜))
noncomputable instance graphHasNorm : Norm (GraphSpace T) := ⟨graphNorm T⟩

lemma graphSpace_core : NormedSpace.Core 𝕜 (GraphSpace T) where
  norm_nonneg x := (eNorm_nonneg _).trans (le_max_right _ _)
  norm_smul c x := by
    change graphNorm T (c • (x : Fin (2 ^ n) → 𝕜)) = ‖c‖ * graphNorm T x
    have h1 : T (c • (x : Fin (2 ^ n) → 𝕜)) = c • T (x : Fin (2 ^ n) → 𝕜) := T.map_smul c _
    have h2 : eNorm (c • (x : Fin (2 ^ n) → 𝕜)) = ‖c‖ * eNorm (x : Fin (2 ^ n) → 𝕜) := eNorm_smul c _
    unfold graphNorm
    rw [h1, norm_smul]
    exact (congrArg (max _) h2).trans (mul_max_of_nonneg _ _ (norm_nonneg c)).symm
  norm_triangle x y := by
    change graphNorm T ((x : Fin (2 ^ n) → 𝕜) + (y : Fin (2 ^ n) → 𝕜)) ≤ graphNorm T x + graphNorm T y
    refine max_le ?_ ?_
    · have h1 : T ((x : Fin (2 ^ n) → 𝕜) + (y : Fin (2 ^ n) → 𝕜)) =
          T (x : Fin (2 ^ n) → 𝕜) + T (y : Fin (2 ^ n) → 𝕜) := T.map_add _ _
      rw [h1]
      exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact (eNorm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  norm_eq_zero_iff x := by
    constructor
    · intro h
      have h1 : eNorm (x : Fin (2 ^ n) → 𝕜) ≤ 0 := (le_max_right _ _).trans h.le
      have h2 := hNorm_le_eNorm (x : Fin (2 ^ n) → 𝕜)
      have h3 : hNorm (x : Fin (2 ^ n) → 𝕜) ≤ 0 :=
        h2.trans (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h1)
      refine funext fun i => ?_
      exact norm_le_zero_iff.1 ((norm_coord_le_hNorm _ i).trans h3)
    · rintro rfl
      change graphNorm T 0 = 0
      have := eNorm_smul (0 : 𝕜) (0 : Fin (2 ^ n) → 𝕜)
      simp only [smul_zero, norm_zero, zero_mul] at this
      simp [graphNorm, this]

noncomputable instance graphNormedAddCommGroup : NormedAddCommGroup (GraphSpace T) :=
  NormedAddCommGroup.ofCore (graphSpace_core T)

noncomputable instance graphNormedSpace : NormedSpace 𝕜 (GraphSpace T) := NormedSpace.ofCore (graphSpace_core T)

noncomputable instance graphNormedSpaceReal : NormedSpace ℝ (GraphSpace T) := NormedSpace.restrictScalars ℝ 𝕜 (GraphSpace T)

instance graphFiniteDimensional : FiniteDimensional 𝕜 (GraphSpace T) :=
  inferInstanceAs (FiniteDimensional 𝕜 (Fin (2 ^ n) → 𝕜))

/-- The space `X_n`. -/
abbrev SpaceX (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) := GraphSpace (summation 𝕜 n)

/-- The space `Y_n`. -/
abbrev SpaceY (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) := GraphSpace (dyadicMatrix 𝕜 n)

lemma finrank_graphSpace : Module.finrank 𝕜 (GraphSpace T) = 2 ^ n := by
  change Module.finrank 𝕜 (Fin (2 ^ n) → 𝕜) = 2 ^ n
  simp

lemma norm_graph (x : GraphSpace T) : ‖x‖ = max ‖T x‖ (eNorm (x : Fin (2 ^ n) → 𝕜)) := rfl

variable {T}

lemma graph_le_hNorm (hT : BoundedOnH T) (x : GraphSpace T) :
    ‖x‖ ≤ √(n + 1) * hNorm (x : Fin (2 ^ n) → 𝕜) :=
  max_le (hT _) ((eNorm_le_hNorm _).trans
    (le_mul_of_one_le_left (hNorm_nonneg _) (one_le_sqrt_succ n)))

lemma hNorm_le_graph (x : GraphSpace T) :
    hNorm (x : Fin (2 ^ n) → 𝕜) ≤ √(n + 1) * ‖x‖ :=
  (hNorm_le_eNorm _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _))

end HilbertUmdAllExponents.Line
