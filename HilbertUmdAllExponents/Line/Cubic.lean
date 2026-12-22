import Mathlib

/-!
# A cubic estimate for symmetric dyadic sign matrices

The three functions below play the following role.  A step function on the line is described by its
values on the cells of a partition, `δ` is the vector of the lengths of the cells, `B a b` is the
integral of `a * H b` and `Λ a b c` is the integral of `a * H b * H c`, where `H` is the Hilbert
transform.  The two structural identities state that the integrals over the line of the product of two
and of three functions of the form `f + i H f` vanish.
-/

open Finset

namespace HilbertUmdAllExponents.Line

/-- The values on a finite partition of the forms `∫ a H b` and `∫ a (H b) (H c)`. -/
structure TransformModel (κ : Type*) [Fintype κ] where
  /-- the lengths of the cells -/
  δ : κ → ℝ
  /-- the form `∫ a H b` -/
  B : (κ → ℝ) →ₗ[ℝ] (κ → ℝ) →ₗ[ℝ] ℝ
  /-- the form `∫ a (H b) (H c)` -/
  Λ : (κ → ℝ) →ₗ[ℝ] (κ → ℝ) →ₗ[ℝ] (κ → ℝ) →ₗ[ℝ] ℝ
  δ_nonneg : ∀ k, 0 ≤ δ k
  symm : ∀ a b c, Λ a b c = Λ a c b
  nonneg : ∀ a b, 0 ≤ a → 0 ≤ Λ a b b
  skew : ∀ a b, B a b = -B b a
  cubic : ∀ a b c, Λ a b c + Λ b a c + Λ c a b = ∑ k, δ k * (a k * b k * c k)
  young : ∀ r s g p : κ → ℝ, 0 ≤ s → 0 ≤ g → (∀ k, r k ^ 2 ≤ g k * s k) →
    2 * B r p ≤ ∑ k, δ k * s k + Λ g p p

variable {κ : Type*} [Fintype κ] (𝓜 : TransformModel κ)

namespace TransformModel

/-- The integral of a step function. -/
def I (a : κ → ℝ) : ℝ := ∑ k, 𝓜.δ k * a k

lemma I_mono {a b : κ → ℝ} (h : ∀ k, a k ≤ b k) : 𝓜.I a ≤ 𝓜.I b :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (𝓜.δ_nonneg k)

lemma I_nonneg {a : κ → ℝ} (h : ∀ k, 0 ≤ a k) : 0 ≤ 𝓜.I a :=
  sum_nonneg fun k _ => mul_nonneg (𝓜.δ_nonneg k) (h k)

lemma I_add (a b : κ → ℝ) : 𝓜.I (a + b) = 𝓜.I a + 𝓜.I b := by
  simp [I, mul_add, sum_add_distrib]

lemma I_smul (c : ℝ) (a : κ → ℝ) : 𝓜.I (c • a) = c * 𝓜.I a := by
  simp only [I, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun k _ => by ring

lemma Λ_mono {a a' : κ → ℝ} (h : a ≤ a') (b : κ → ℝ) : 𝓜.Λ a b b ≤ 𝓜.Λ a' b b := by
  have := 𝓜.nonneg (a' - a) b (sub_nonneg.2 h)
  simp only [map_sub, LinearMap.sub_apply] at this
  linarith

/-- `∫ u (Hu)² = (1/3) ∫ u³`. -/
lemma cube (u : κ → ℝ) : 3 * 𝓜.Λ u u u = 𝓜.I (fun k => u k ^ 3) := by
  have := 𝓜.cubic u u u
  rw [I, ← sum_congr rfl fun k _ => show 𝓜.δ k * (u k * u k * u k) = _ by ring, ← this]
  ring

/-- The weighted inequality `∫ g (Hu)² ≤ ∫ g u² + (1/3) ∫ u³ + ∫ u (Hg)²` for `u ≥ 0`. -/
lemma weighted (g u : κ → ℝ) (hu : 0 ≤ u) :
    𝓜.Λ g u u ≤ 𝓜.I (fun k => g k * u k ^ 2) + 𝓜.Λ u u u + 𝓜.Λ u g g := by
  have h1 := 𝓜.cubic g u u
  have h2 := 𝓜.nonneg u (u + g) hu
  have h3 := 𝓜.symm u u g
  have h4 : ∑ k, 𝓜.δ k * (g k * u k * u k) = 𝓜.I (fun k => g k * u k ^ 2) :=
    sum_congr rfl fun k _ => by ring
  simp only [map_add, LinearMap.add_apply] at h2
  linarith

/-- The step of the recursion: a block with parts `u, v` and exterior contribution `b`. -/
lemma block_step (u v b g : κ → ℝ) (c : ℝ) (hc : c = 1 ∨ c = -1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hg : ∀ k, |b k| + (u k + v k) ≤ g k) :
    𝓜.Λ u (b + c • v) (b + c • v) + 𝓜.Λ v (b + c • u) (b + c • u) ≤
      𝓜.Λ (u + v) b b + (𝓜.I (fun k => g k ^ 2 * (u k + v k)) + 𝓜.Λ (u + v) g g) := by
  have h1 := 𝓜.cubic b u v
  have h2 := 𝓜.weighted g u hu
  have h3 := 𝓜.weighted g v hv
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hcb : ∀ k, |c * b k| = |b k| := fun k => by rcases hc with rfl | rfl <;> simp
  have h4 := 𝓜.nonneg (g - (u + v) + c • b) (u + v) fun k => by
    have := hg k; have := neg_abs_le (c * b k); rw [hcb] at this
    simp; linarith
  have h5 := 𝓜.nonneg (g - (u + v) - c • b) (u - v) fun k => by
    have := hg k; have := le_abs_self (c * b k); rw [hcb] at this
    simp; linarith
  have h6 : 2 * c * (∑ k, 𝓜.δ k * (b k * u k * v k)) + 𝓜.I (fun k => g k * u k ^ 2)
      + 𝓜.I (fun k => g k * v k ^ 2) ≤ 𝓜.I (fun k => g k ^ 2 * (u k + v k)) := by
    rw [I, I, I, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have a1 := hg k
    have a2 := le_abs_self (c * b k)
    rw [hcb] at a2
    have a3 : 0 ≤ u k := hu k
    have a4 : 0 ≤ v k := hv k
    have a5 := abs_nonneg (b k)
    have a6 : (c * b k) * (u k * v k) ≤ (g k - (u k + v k)) * (u k * v k) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg a3 a4)
    have a7 : g k * (u k + v k) * (u k + v k) ≤ g k * (u k + v k) * g k :=
      mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (by linarith) (by linarith))
    have a8 : 0 ≤ (u k + v k) * (u k * v k) := by positivity
    have : 2 * (c * b k) * (u k * v k) + g k * u k ^ 2 + g k * v k ^ 2 ≤
        g k ^ 2 * (u k + v k) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (𝓜.δ_nonneg k)]
  have s1 := 𝓜.symm u b v
  have s2 := 𝓜.symm v b u
  have s3 := 𝓜.symm b u v
  have s4 := 𝓜.symm g u v
  have s5 := 𝓜.symm u u v
  have s6 := 𝓜.symm v u v
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at h4 h5 ⊢
  have e1 : c * (c * 𝓜.Λ u v v) = 𝓜.Λ u v v := by rw [← mul_assoc, hcc, one_mul]
  have e2 : c * (c * 𝓜.Λ v u u) = 𝓜.Λ v u u := by rw [← mul_assoc, hcc, one_mul]
  have h1' : c * 𝓜.Λ b u v + c * 𝓜.Λ u b v + c * 𝓜.Λ v b u =
      c * ∑ k, 𝓜.δ k * (b k * u k * v k) := by rw [← h1]; ring
  rw [← s1, ← s2, mul_add c, mul_add c, e1, e2]
  rw [← s3, ← s4, ← s5, ← s6] at h4 h5
  linarith

end TransformModel

/-- The entries of the matrices `D_n`, with the recursion of the paper: two equal diagonal blocks, and
the constant `(-1) ^ (n+1)` off the diagonal. -/
def dyadicSign : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | n + 1, i, j => if (i < 2 ^ n ↔ j < 2 ^ n) then dyadicSign n (i % 2 ^ n) (j % 2 ^ n)
      else (-1) ^ (n + 1)

/-- The matrix `D_n` without its diagonal. -/
def offSign (n i j : ℕ) : ℝ := if i = j then 0 else dyadicSign n i j

lemma dyadicSign_ll {n i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    dyadicSign (n + 1) i j = dyadicSign n i j := by
  simp [dyadicSign, hi, hj, Nat.mod_eq_of_lt]

lemma dyadicSign_rr {n i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    dyadicSign (n + 1) (2 ^ n + i) (2 ^ n + j) = dyadicSign n i j := by
  simp [dyadicSign, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

lemma dyadicSign_lr {n i : ℕ} (j : ℕ) (hi : i < 2 ^ n) :
    dyadicSign (n + 1) i (2 ^ n + j) = (-1) ^ (n + 1) := by
  simp [dyadicSign, hi]

lemma dyadicSign_rl {n j : ℕ} (i : ℕ) (hj : j < 2 ^ n) :
    dyadicSign (n + 1) (2 ^ n + i) j = (-1) ^ (n + 1) := by
  simp [dyadicSign, hj]

lemma dyadicSign_comm (n i j : ℕ) : dyadicSign n i j = dyadicSign n j i := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => simp only [dyadicSign]; rw [ih]; simp only [iff_comm]

lemma dyadicSign_self (n i : ℕ) : dyadicSign n i i = 1 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [dyadicSign, ih]

lemma abs_dyadicSign (n i j : ℕ) : |dyadicSign n i j| = 1 := by
  induction n generalizing i j with
  | zero => simp [dyadicSign]
  | succ n ih => simp only [dyadicSign]; split_ifs <;> simp [ih, abs_pow]

lemma offSign_comm (n i j : ℕ) : offSign n i j = offSign n j i := by
  simp only [offSign, dyadicSign_comm n i j, eq_comm]

/-- The cubic estimate on a block with exterior contribution `b`. -/
lemma cubic_tree (n : ℕ) : ∀ (f : ℕ → κ → ℝ) (b g : κ → ℝ), (∀ i < 2 ^ n, 0 ≤ f i) →
    (∀ k, |b k| + ∑ i ∈ range (2 ^ n), f i k ≤ g k) →
    ∑ i ∈ range (2 ^ n), 𝓜.Λ (f i) (b + ∑ j ∈ range (2 ^ n), offSign n i j • f j)
        (b + ∑ j ∈ range (2 ^ n), offSign n i j • f j) ≤
      𝓜.Λ (∑ i ∈ range (2 ^ n), f i) b b +
        n * (𝓜.I (fun k => g k ^ 2 * ∑ i ∈ range (2 ^ n), f i k) +
          𝓜.Λ (∑ i ∈ range (2 ^ n), f i) g g) := by
  induction n with
  | zero => intro f b g _ _; simp [offSign]
  | succ n ih =>
    intro f b g hf hg
    have e : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    set c : ℝ := (-1) ^ (n + 1) with hc
    set u := ∑ i ∈ range (2 ^ n), f i with hu
    set v := ∑ i ∈ range (2 ^ n), f (2 ^ n + i) with hv
    have hc' : c = 1 ∨ c = -1 := neg_one_pow_eq_or ℝ (n + 1)
    have hu0 : 0 ≤ u := sum_nonneg fun i hi => hf i (by have := mem_range.1 hi; omega)
    have hv0 : 0 ≤ v := sum_nonneg fun i hi => hf _ (by have := mem_range.1 hi; omega)
    have huk : ∀ k, ∑ i ∈ range (2 ^ n), f i k = u k := fun k => by simp [hu]
    have hvk : ∀ k, ∑ i ∈ range (2 ^ n), f (2 ^ n + i) k = v k := fun k => by simp [hv]
    have hsum : ∀ k, ∑ i ∈ range (2 ^ (n + 1)), f i k = u k + v k := fun k => by
      rw [e, sum_range_add, huk, hvk]
    have hg' : ∀ k, |b k| + (u k + v k) ≤ g k := fun k => by rw [← hsum]; exact hg k
    have habs : ∀ (w : κ → ℝ), 0 ≤ w → ∀ k, |(b + c • w) k| ≤ |b k| + w k := fun w hw k => by
      have h1 : |c| = 1 := by rcases hc' with h | h <;> simp [h]
      have h2 : (b + c • w) k = b k + c * w k := rfl
      have h3 := abs_add_le (b k) (c * w k)
      rw [abs_mul, h1, one_mul, abs_of_nonneg (hw k)] at h3
      rw [h2]; exact h3
    have h1 := ih f (b + c • v) g (fun i hi => hf i (by omega)) fun k => by
      rw [huk]; linarith [habs v hv0 k, hg' k]
    have h2 := ih (fun i => f (2 ^ n + i)) (b + c • u) g (fun i hi => hf _ (by omega)) fun k => by
      rw [hvk]; linarith [habs u hu0 k, hg' k]
    have h3 := 𝓜.block_step u v b g c hc' hu0 hv0 hg'
    have r1 : ∀ i ∈ range (2 ^ n), b + ∑ j ∈ range (2 ^ n + 2 ^ n), offSign (n + 1) i j • f j =
        b + c • v + ∑ j ∈ range (2 ^ n), offSign n i j • f j := fun i hi => by
      have hi := mem_range.1 hi
      rw [sum_range_add, hv, smul_sum, add_assoc, add_comm (∑ j ∈ range (2 ^ n), c • _)]
      congr 2
      · refine sum_congr rfl fun j hj => ?_
        rw [offSign, offSign, dyadicSign_ll hi (mem_range.1 hj)]
      · refine sum_congr rfl fun j _ => ?_
        rw [offSign, ite_eq_right (by omega), dyadicSign_lr j hi]
    have r2 : ∀ i ∈ range (2 ^ n), b + ∑ j ∈ range (2 ^ n + 2 ^ n),
        offSign (n + 1) (2 ^ n + i) j • f j =
        b + c • u + ∑ j ∈ range (2 ^ n), offSign n i j • f (2 ^ n + j) := fun i hi => by
      have hi := mem_range.1 hi
      rw [sum_range_add, hu, smul_sum, add_assoc]
      congr 2
      · refine sum_congr rfl fun j hj => ?_
        have := mem_range.1 hj
        rw [offSign, ite_eq_right (by omega), dyadicSign_rl i this]
      · refine sum_congr rfl fun j hj => ?_
        rw [offSign, offSign, dyadicSign_rr hi (mem_range.1 hj)]
        simp
    simp only [huk, hvk] at h1 h2
    simp only [hsum]
    have R1 : ∑ i ∈ range (2 ^ n),
        𝓜.Λ (f i) (b + ∑ j ∈ range (2 ^ n + 2 ^ n), offSign (n + 1) i j • f j)
          (b + ∑ j ∈ range (2 ^ n + 2 ^ n), offSign (n + 1) i j • f j) =
        ∑ i ∈ range (2 ^ n), 𝓜.Λ (f i) (b + c • v + ∑ j ∈ range (2 ^ n), offSign n i j • f j)
          (b + c • v + ∑ j ∈ range (2 ^ n), offSign n i j • f j) :=
      sum_congr rfl fun i hi => by rw [r1 i hi]
    have R2 : ∑ i ∈ range (2 ^ n), 𝓜.Λ (f (2 ^ n + i))
          (b + ∑ j ∈ range (2 ^ n + 2 ^ n), offSign (n + 1) (2 ^ n + i) j • f j)
          (b + ∑ j ∈ range (2 ^ n + 2 ^ n), offSign (n + 1) (2 ^ n + i) j • f j) =
        ∑ i ∈ range (2 ^ n), 𝓜.Λ (f (2 ^ n + i))
          (b + c • u + ∑ j ∈ range (2 ^ n), offSign n i j • f (2 ^ n + j))
          (b + c • u + ∑ j ∈ range (2 ^ n), offSign n i j • f (2 ^ n + j)) :=
      sum_congr rfl fun i hi => by rw [r2 i hi]
    rw [e, sum_range_add, sum_range_add (fun i => f i), ← hu, ← hv, R1, R2]
    have h4 : 𝓜.I (fun k => g k ^ 2 * (u k + v k)) =
        𝓜.I (fun k => g k ^ 2 * u k) + 𝓜.I (fun k => g k ^ 2 * v k) := by
      rw [← 𝓜.I_add]; congr 1; ext k; simp [mul_add]
    have h5 : 𝓜.Λ (u + v) g g = 𝓜.Λ u g g + 𝓜.Λ v g g := by simp
    rw [h4, h5] at h3 ⊢
    push_cast
    linarith

/-- **The cubic estimate** for nonnegative inputs, with constant `4n/3`. -/
theorem cubic_estimate (n : ℕ) (f : ℕ → κ → ℝ) (hf : ∀ i < 2 ^ n, 0 ≤ f i) :
    ∑ i ∈ range (2 ^ n), 𝓜.Λ (f i) (∑ j ∈ range (2 ^ n), offSign n i j • f j)
        (∑ j ∈ range (2 ^ n), offSign n i j • f j) ≤
      4 * n / 3 * 𝓜.I (fun k => (∑ i ∈ range (2 ^ n), f i k) ^ 3) := by
  have h := cubic_tree 𝓜 n f 0 (∑ i ∈ range (2 ^ n), f i) hf (fun k => by simp)
  have h2 := 𝓜.cube (∑ i ∈ range (2 ^ n), f i)
  have h3 : 𝓜.I (fun k => (∑ i ∈ range (2 ^ n), f i) k ^ 2 * ∑ i ∈ range (2 ^ n), f i k) =
      𝓜.I (fun k => (∑ i ∈ range (2 ^ n), f i k) ^ 3) := by
    congr 1; ext k; rw [Finset.sum_apply]; ring
  have h4 : 𝓜.I (fun k => (∑ i ∈ range (2 ^ n), f i) k ^ 3) =
      𝓜.I (fun k => (∑ i ∈ range (2 ^ n), f i k) ^ 3) := by
    congr 1; ext k; rw [Finset.sum_apply]
  rw [h4] at h2
  simp only [zero_add, map_zero, LinearMap.zero_apply] at h
  rw [h3] at h
  refine h.trans (le_of_eq ?_)
  rw [← h2]; ring

end HilbertUmdAllExponents.Line
