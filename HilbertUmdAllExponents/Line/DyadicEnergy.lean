import HilbertUmdAllExponents.Line.LowerBounds

/-!
# A lower bound for the Hilbert transform constants of `Y_n`

Let `f_i` be the indicator functions of `2^n` adjacent intervals of equal length and `D_n` the signed
dyadic matrix.  The integral of `∑_i f_i |(D_n H f)_i|²` is computed by induction over the dyadic
tree.  By the trilinear identity of the Hilbert transform every interval of the tree, except for the
largest one, contributes at least a fixed multiple of its length.  Hence the integral grows at least
linearly in `n`.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace HilbertUmdAllExponents.Line

/-! ### The blocks -/

/-- The indicator function of the `j`-th interval of length `h` after the point `a`. -/
noncomputable def blkF (a h : ℝ) (j : ℕ) : ℝ → ℝ :=
  (Ico (a + j * h) (a + (j + 1) * h)).indicator fun _ => 1

/-- Its Hilbert transform. -/
noncomputable def blkH (a h : ℝ) (j : ℕ) : ℝ → ℝ := intervalH (a + j * h) (a + (j + 1) * h)

lemma blk_isConjugate {h : ℝ} (hh : 0 < h) (a : ℝ) (j : ℕ) : IsConjugate (blkF a h j) (blkH a h j) :=
  isConjugate_interval (by nlinarith)

lemma blkF_add (a h : ℝ) (n j : ℕ) : blkF a h (2 ^ n + j) = blkF (a + 2 ^ n * h) h j := by
  unfold blkF; push_cast; congr 2 <;> ring

lemma blkH_add (a h : ℝ) (n j : ℕ) : blkH a h (2 ^ n + j) = blkH (a + 2 ^ n * h) h j := by
  unfold blkH; push_cast; congr 1 <;> ring

/-- The sum of the indicator functions. -/
noncomputable def sumF (n : ℕ) (a h x : ℝ) : ℝ := ∑ j : Fin (2 ^ n), blkF a h j x

/-- The sum of the Hilbert transforms. -/
noncomputable def sumH (n : ℕ) (a h x : ℝ) : ℝ := ∑ j : Fin (2 ^ n), blkH a h j x

/-- A row of the matrix `D_n` applied to the indicator functions. -/
noncomputable def rowF (n : ℕ) (a h : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  ∑ j : Fin (2 ^ n), dyadicSign n i j * blkF a h j x

/-- A row of the matrix `D_n` applied to the Hilbert transforms. -/
noncomputable def rowH (n : ℕ) (a h : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  ∑ j : Fin (2 ^ n), dyadicSign n i j * blkH a h j x

lemma IsConjugate.finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {u v : ι → ℝ → ℝ}
    (h : ∀ i, IsConjugate (u i) (v i)) :
    IsConjugate (fun x => ∑ i ∈ s, c i * u i x) (fun x => ∑ i ∈ s, c i * v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact IsConjugate.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((h i).smul (c i)).add ih

lemma row_isConjugate {h : ℝ} (hh : 0 < h) (n : ℕ) (a : ℝ) (i : ℕ) :
    IsConjugate (rowF n a h i) (rowH n a h i) :=
  IsConjugate.finset_sum _ (fun j : Fin (2 ^ n) => dyadicSign n i j) fun j => blk_isConjugate hh a j

lemma sum_isConjugate {h : ℝ} (hh : 0 < h) (n : ℕ) (a : ℝ) :
    IsConjugate (sumF n a h) (sumH n a h) := by
  have := IsConjugate.finset_sum (Finset.univ : Finset (Fin (2 ^ n))) (fun _ => 1)
    fun j => blk_isConjugate hh a j
  simp only [one_mul] at this
  exact this

lemma sumH_eq (n : ℕ) (a h x : ℝ) : sumH n a h x = intervalH a (a + 2 ^ n * h) x := by
  have h2 : ∀ j : ℕ, blkH a h j x =
      (fun k : ℕ => -(Real.log (x - (a + k * h)) / Real.pi)) (j + 1) -
      (fun k : ℕ => -(Real.log (x - (a + k * h)) / Real.pi)) j := fun j => by
    simp only [blkH, intervalH]; push_cast; ring
  rw [sumH, ← Finset.sum_range (fun j : ℕ => blkH a h j x), Finset.sum_congr rfl fun j _ => h2 j,
    Finset.sum_range_sub (fun k : ℕ => -(Real.log (x - (a + k * h)) / Real.pi)) (2 ^ n)]
  simp only [intervalH]; push_cast
  rw [zero_mul, add_zero]; ring

lemma sumF_eq {h : ℝ} (hh : 0 < h) (n : ℕ) (a x : ℝ) :
    sumF n a h x = (Ico a (a + 2 ^ n * h)).indicator (fun _ => 1) x := by
  have key : ∀ m : ℕ, ∑ j ∈ Finset.range m, blkF a h j x =
      (Ico a (a + m * h)).indicator (fun _ => 1) x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, blkF]
      have hm : 0 ≤ (m : ℝ) * h := by positivity
      push_cast
      simp only [indicator_apply, mem_Ico]
      by_cases h1 : x < a + m * h
      · have h2 : x < a + (m + 1) * h := by nlinarith
        have h3 : ¬ (a + m * h ≤ x) := not_le.2 h1
        simp [h1, h2, h3]
      · have h3 : a + m * h ≤ x := not_lt.1 h1
        have h4 : a ≤ x := by linarith
        simp [h1, h3, h4]
  rw [sumF, ← Finset.sum_range (fun j : ℕ => blkF a h j x), key]; push_cast; rfl

/-! ### The recursion -/

lemma rowH_left (n : ℕ) (a h : ℝ) {i : ℕ} (hi : i < 2 ^ n) (x : ℝ) :
    rowH (n + 1) a h i x = rowH n a h i x + (-1) ^ (n + 1) * sumH n (a + 2 ^ n * h) h x := by
  rw [rowH, sum_halves, rowH, sumH, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by simp only; rw [dyadicSign_ll hi j.2]
  · exact Finset.sum_congr rfl fun j _ => by simp only; rw [dyadicSign_lr _ hi, blkH_add]

lemma rowH_right (n : ℕ) (a h : ℝ) {i : ℕ} (hi : i < 2 ^ n) (x : ℝ) :
    rowH (n + 1) a h (2 ^ n + i) x =
      rowH n (a + 2 ^ n * h) h i x + (-1) ^ (n + 1) * sumH n a h x := by
  rw [rowH, sum_halves, rowH, sumH, Finset.mul_sum, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by simp only; rw [dyadicSign_rr hi j.2, blkH_add]
  · exact Finset.sum_congr rfl fun j _ => by simp only; rw [dyadicSign_rl _ j.2]

/-- The density of the energy inside the blocks. -/
noncomputable def innerDensity (n : ℕ) (a h x : ℝ) : ℝ :=
  ∑ i : Fin (2 ^ n), blkF a h i x * rowH n a h i x ^ 2

/-- The quadratic form of the matrix `D_n`. -/
noncomputable def signForm (n : ℕ) (a h x : ℝ) : ℝ :=
  ∑ i : Fin (2 ^ n), blkH a h i x * rowH n a h i x

/-- The mixed term. -/
noncomputable def mixedForm (n : ℕ) (a h x : ℝ) : ℝ :=
  ∑ i : Fin (2 ^ n), blkF a h i x * rowH n a h i x

lemma signForm_succ (n : ℕ) (a h x : ℝ) : signForm (n + 1) a h x =
    signForm n a h x + signForm n (a + 2 ^ n * h) h x +
      2 * (-1) ^ (n + 1) * (sumH n a h x * sumH n (a + 2 ^ n * h) h x) := by
  rw [signForm, sum_halves]
  have e1 : ∑ j : Fin (2 ^ n), blkH a h j x * rowH (n + 1) a h j x = signForm n a h x +
      (-1) ^ (n + 1) * (sumH n a h x * sumH n (a + 2 ^ n * h) h x) := by
    rw [signForm]; nth_rewrite 1 [sumH]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [rowH_left n a h j.2]; ring
  have e2 : ∑ j : Fin (2 ^ n), blkH a h (2 ^ n + j) x * rowH (n + 1) a h (2 ^ n + j) x =
      signForm n (a + 2 ^ n * h) h x +
      (-1) ^ (n + 1) * (sumH n (a + 2 ^ n * h) h x * sumH n a h x) := by
    rw [signForm]; nth_rewrite 1 [sumH]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [rowH_right n a h j.2, blkH_add]; ring
  simp only
  rw [e1, e2]; ring

lemma neg_one_pow_sq (n : ℕ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp

lemma innerDensity_succ (n : ℕ) (a h x : ℝ) : innerDensity (n + 1) a h x =
    innerDensity n a h x + innerDensity n (a + 2 ^ n * h) h x +
      (2 * (-1) ^ (n + 1) * (mixedForm n a h x * sumH n (a + 2 ^ n * h) h x) +
        2 * (-1) ^ (n + 1) * (mixedForm n (a + 2 ^ n * h) h x * sumH n a h x)) +
      (sumF n a h x * sumH n (a + 2 ^ n * h) h x * sumH n (a + 2 ^ n * h) h x +
        sumF n (a + 2 ^ n * h) h x * sumH n a h x * sumH n a h x) := by
  have hs := neg_one_pow_sq (n + 1)
  rw [innerDensity, sum_halves]
  have e1 : ∑ j : Fin (2 ^ n), blkF a h j x * rowH (n + 1) a h j x ^ 2 = innerDensity n a h x +
      2 * (-1) ^ (n + 1) * (mixedForm n a h x * sumH n (a + 2 ^ n * h) h x) +
      sumF n a h x * sumH n (a + 2 ^ n * h) h x * sumH n (a + 2 ^ n * h) h x := by
    rw [innerDensity, mixedForm, sumF, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rowH_left n a h j.2]
    linear_combination (blkF a h j x * sumH n (a + 2 ^ n * h) h x ^ 2) * hs
  have e2 : ∑ j : Fin (2 ^ n), blkF a h (2 ^ n + j) x * rowH (n + 1) a h (2 ^ n + j) x ^ 2 =
      innerDensity n (a + 2 ^ n * h) h x +
      2 * (-1) ^ (n + 1) * (mixedForm n (a + 2 ^ n * h) h x * sumH n a h x) +
      sumF n (a + 2 ^ n * h) h x * sumH n a h x * sumH n a h x := by
    rw [innerDensity, mixedForm, sumF, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rowH_right n a h j.2, blkF_add]
    linear_combination (blkF (a + 2 ^ n * h) h j x * sumH n a h x ^ 2) * hs
  simp only
  rw [e1, e2]; ring

/-! ### Integrals -/

section Integrals

variable {h : ℝ} (hh : 0 < h)
include hh

lemma integrable_innerDensity (n : ℕ) (a : ℝ) : Integrable (innerDensity n a h) := by
  refine integrable_finsetSum _ fun i _ => ?_
  have := integrable_mul_three (blk_isConjugate hh a i).memLp.2.1
    (row_isConjugate hh n a i).memLp.2.2.2 (row_isConjugate hh n a i).memLp.2.2.2
  exact this.congr (ae_of_all _ fun x => by simp only; ring)

lemma integrable_signForm (n : ℕ) (a : ℝ) : Integrable (signForm n a h) :=
  integrable_finsetSum _ fun i _ =>
    (blk_isConjugate hh a i).memLp.2.2.1.integrable_mul (row_isConjugate hh n a i).memLp.2.2.1

lemma integrable_mixed (n : ℕ) (a : ℝ) {V : ℝ → ℝ} (hV : MemLp V 3) :
    Integrable fun x => mixedForm n a h x * V x := by
  simp only [mixedForm, Finset.sum_mul]
  exact integrable_finsetSum _ fun i _ => integrable_mul_three (blk_isConjugate hh a i).memLp.2.1
    (row_isConjugate hh n a i).memLp.2.2.2 hV

lemma integrable_form_mul (n : ℕ) (a : ℝ) {U : ℝ → ℝ} (hU : MemLp U 3) :
    Integrable fun x => U x * signForm n a h x := by
  simp only [signForm, Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => by
    simpa only [mul_assoc] using integrable_mul_three hU (blk_isConjugate hh a i).memLp.2.2.2
      (row_isConjugate hh n a i).memLp.2.2.2

/-- The trilinear identity for the mixed term. -/
lemma integral_mixed (n : ℕ) (a : ℝ) {U V : ℝ → ℝ} (hUV : IsConjugate U V)
    (h0 : ∀ x, ∀ i : Fin (2 ^ n), blkF a h i x * U x = 0) :
    2 * ∫ x, mixedForm n a h x * V x = -∫ x, U x * signForm n a h x := by
  have hsym : ∀ x, ∑ i : Fin (2 ^ n), rowF n a h i x * blkH a h i x = mixedForm n a h x := fun x => by
    simp only [rowF, mixedForm, rowH, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [dyadicSign_comm]; ring
  have i1 : ∀ i : Fin (2 ^ n), Integrable fun x => blkF a h i x * rowH n a h i x * V x := fun i =>
    integrable_mul_three (blk_isConjugate hh a i).memLp.2.1 (row_isConjugate hh n a i).memLp.2.2.2
      hUV.memLp.2.2.2
  have i2 : ∀ i : Fin (2 ^ n), Integrable fun x => rowF n a h i x * blkH a h i x * V x := fun i =>
    integrable_mul_three (row_isConjugate hh n a i).memLp.2.1 (blk_isConjugate hh a i).memLp.2.2.2
      hUV.memLp.2.2.2
  have i3 : ∀ i : Fin (2 ^ n), Integrable fun x => U x * blkH a h i x * rowH n a h i x := fun i =>
    integrable_mul_three hUV.memLp.2.1 (blk_isConjugate hh a i).memLp.2.2.2
      (row_isConjugate hh n a i).memLp.2.2.2
  have h1 : ∀ i : Fin (2 ^ n), (∫ x, blkF a h i x * rowH n a h i x * V x) +
      (∫ x, rowF n a h i x * blkH a h i x * V x) + (∫ x, U x * blkH a h i x * rowH n a h i x) = 0 := by
    intro i
    rw [(blk_isConjugate hh a i).integral_three (row_isConjugate hh n a i) hUV]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    change blkF a h i x * rowF n a h i x * U x = 0
    rw [mul_right_comm, h0, zero_mul]
  have h2 := Finset.sum_eq_zero fun i (_ : i ∈ (Finset.univ : Finset (Fin (2 ^ n)))) => h1 i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← integral_finsetSum _ fun i _ => i1 i,
    ← integral_finsetSum _ fun i _ => i2 i, ← integral_finsetSum _ fun i _ => i3 i] at h2
  have e1 : (fun x => ∑ i : Fin (2 ^ n), blkF a h i x * rowH n a h i x * V x) =
      fun x => mixedForm n a h x * V x := funext fun x => (Finset.sum_mul _ _ _).symm
  have e2 : (fun x => ∑ i : Fin (2 ^ n), rowF n a h i x * blkH a h i x * V x) =
      fun x => mixedForm n a h x * V x := funext fun x => by rw [← Finset.sum_mul, hsym]
  have e3 : (fun x => ∑ i : Fin (2 ^ n), U x * blkH a h i x * rowH n a h i x) =
      fun x => U x * signForm n a h x := funext fun x => by
    rw [signForm, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [e1, e2, e3] at h2
  linarith

omit hh in
lemma sumF_eq_sum (n : ℕ) (a x : ℝ) (i : Fin (2 ^ n)) (hx : sumF n a h x = 0) : blkF a h i x = 0 := by
  have hn : ∀ j : Fin (2 ^ n), 0 ≤ blkF a h j x := fun j => indicator_nonneg (fun _ _ => zero_le_one) x
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hn j).1 hx i (Finset.mem_univ i)

/-- The two halves do not meet. -/
lemma sumF_mul_sumF (n : ℕ) (a x : ℝ) : sumF n a h x * sumF n (a + 2 ^ n * h) h x = 0 := by
  rw [sumF_eq hh, sumF_eq hh]
  simp only [indicator_apply, mem_Ico]
  split_ifs with h1 h2 <;> first | (exfalso; linarith [h1.2, h2.1]) | simp

/-- The energy with an exterior weight `b`. -/
noncomputable def energy (n : ℕ) (a h : ℝ) (b : ℝ → ℝ) : ℝ :=
  (∫ x, innerDensity n a h x) + ∫ x, b x * signForm n a h x

omit hh in
lemma bdd_mul_integrable {b g : ℝ → ℝ} (hbm : Measurable b) (hb : ∀ x, |b x| ≤ 1) (hg : Integrable g) :
    Integrable fun x => b x * g x :=
  hg.bdd_mul hbm.aestronglyMeasurable (c := 1) (ae_of_all _ hb)

/-- The energy of an interval in terms of the energies of its halves. -/
lemma energy_succ (n : ℕ) (a : ℝ) {b : ℝ → ℝ} (hbm : Measurable b) (hb : ∀ x, |b x| ≤ 1) :
    energy (n + 1) a h b =
      energy n a h (fun x => b x - (-1) ^ (n + 1) * sumF n (a + 2 ^ n * h) h x) +
      energy n (a + 2 ^ n * h) h (fun x => b x - (-1) ^ (n + 1) * sumF n a h x) +
      ∫ x, 2 * (1 - sumF n a h x - sumF n (a + 2 ^ n * h) h x + (-1) ^ (n + 1) * b x) *
        (sumH n a h x * sumH n (a + 2 ^ n * h) h x) := by
  set a' := a + 2 ^ n * h with ha'
  set s : ℝ := (-1) ^ (n + 1) with hs
  have c := sum_isConjugate hh n a
  have c' := sum_isConjugate hh n a'
  have dis := sumF_mul_sumF hh n a
  rw [← ha'] at dis
  have hn : ∀ (a x : ℝ) (j : Fin (2 ^ n)), 0 ≤ blkF a h j x := fun a x j =>
    indicator_nonneg (fun _ _ => zero_le_one) x
  have z1 : ∀ x, ∀ i : Fin (2 ^ n), blkF a h i x * sumF n a' h x = 0 := fun x i => by
    rcases mul_eq_zero.1 (dis x) with h1 | h1
    · rw [sumF_eq_sum n a x i h1, zero_mul]
    · rw [h1, mul_zero]
  have z2 : ∀ x, ∀ i : Fin (2 ^ n), blkF a' h i x * sumF n a h x = 0 := fun x i => by
    rcases mul_eq_zero.1 (dis x) with h1 | h1
    · rw [h1, mul_zero]
    · rw [sumF_eq_sum n a' x i h1, zero_mul]
  -- the integrals which occur
  have m1 := integral_mixed hh n a c' z1
  have m2 := integral_mixed hh n a' c z2
  have t1 := c.integral_three c' c'
  have t2 := c'.integral_three c c
  have t3 := (c.integral_two c').1
  have o1 : ∫ x, sumF n a h x * sumF n a' h x * sumF n a' h x = 0 :=
    integral_eq_zero_of_ae (ae_of_all _ fun x => by simp only [dis, zero_mul, Pi.zero_apply])
  have o2 : ∫ x, sumF n a' h x * sumF n a h x * sumF n a h x = 0 :=
    integral_eq_zero_of_ae (ae_of_all _ fun x => by
      simp only [mul_comm (sumF n a' h x), dis, zero_mul, Pi.zero_apply])
  have o3 : ∫ x, sumF n a h x * sumF n a' h x = 0 :=
    integral_eq_zero_of_ae (ae_of_all _ fun x => dis x)
  rw [o1] at t1; rw [o2] at t2; rw [o3] at t3
  have i1 := integrable_innerDensity hh n a
  have i2 := integrable_innerDensity hh n a'
  have i3 := integrable_mixed hh n a c'.memLp.2.2.2
  have i4 := integrable_mixed hh n a' c.memLp.2.2.2
  have i5 := integrable_mul_three c.memLp.2.1 c'.memLp.2.2.2 c'.memLp.2.2.2
  have i6 := integrable_mul_three c'.memLp.2.1 c.memLp.2.2.2 c.memLp.2.2.2
  have i7 := bdd_mul_integrable hbm hb (integrable_signForm hh n a)
  have i8 := bdd_mul_integrable hbm hb (integrable_signForm hh n a')
  have i9 : Integrable fun x => sumH n a h x * sumH n a' h x :=
    c.memLp.2.2.1.integrable_mul c'.memLp.2.2.1
  have i10 := bdd_mul_integrable hbm hb i9
  have i11 := integrable_form_mul hh n a c'.memLp.2.1
  have i12 := integrable_form_mul hh n a' c.memLp.2.1
  have i13 := integrable_mul_three c.memLp.2.1 c.memLp.2.2.2 c'.memLp.2.2.2
  have i14 := integrable_mul_three c'.memLp.2.1 c.memLp.2.2.2 c'.memLp.2.2.2
  have E1 : ∫ x, innerDensity (n + 1) a h x = (∫ x, innerDensity n a h x) +
      (∫ x, innerDensity n a' h x) + (2 * s * (∫ x, mixedForm n a h x * sumH n a' h x) +
        2 * s * ∫ x, mixedForm n a' h x * sumH n a h x) +
      ((∫ x, sumF n a h x * sumH n a' h x * sumH n a' h x) +
        ∫ x, sumF n a' h x * sumH n a h x * sumH n a h x) := by
    simp only [innerDensity_succ, ← ha', ← hs]
    have j2 : Integrable fun x => 2 * s * (mixedForm n a h x * sumH n a' h x) +
        2 * s * (mixedForm n a' h x * sumH n a h x) := (i3.const_mul (2 * s)).add (i4.const_mul (2 * s))
    have j3 : Integrable fun x => sumF n a h x * sumH n a' h x * sumH n a' h x +
        sumF n a' h x * sumH n a h x * sumH n a h x := i5.add i6
    have j1 : Integrable fun x => innerDensity n a h x + innerDensity n a' h x := i1.add i2
    have j4 : Integrable fun x => innerDensity n a h x + innerDensity n a' h x +
        (2 * s * (mixedForm n a h x * sumH n a' h x) +
          2 * s * (mixedForm n a' h x * sumH n a h x)) := j1.add j2
    rw [integral_add j4 j3, integral_add j1 j2, integral_add i1 i2,
      integral_add (i3.const_mul (2 * s)) (i4.const_mul (2 * s)), integral_add i5 i6,
      integral_const_mul, integral_const_mul]
  have E2 : ∫ x, b x * signForm (n + 1) a h x = (∫ x, b x * signForm n a h x) +
      (∫ x, b x * signForm n a' h x) + 2 * s * ∫ x, b x * (sumH n a h x * sumH n a' h x) := by
    have e : ∀ x, b x * signForm (n + 1) a h x = b x * signForm n a h x + b x * signForm n a' h x +
        2 * s * (b x * (sumH n a h x * sumH n a' h x)) := fun x => by
      rw [signForm_succ, ← ha', ← hs]; ring
    have j1 : Integrable fun x => b x * signForm n a h x + b x * signForm n a' h x := i7.add i8
    simp only [e]
    rw [integral_add j1 (i10.const_mul (2 * s)), integral_add i7 i8, integral_const_mul]
  have E3 : ∫ x, (b x - s * sumF n a' h x) * signForm n a h x =
      (∫ x, b x * signForm n a h x) - s * ∫ x, sumF n a' h x * signForm n a h x := by
    rw [← integral_const_mul, ← integral_sub i7 (i11.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  have E4 : ∫ x, (b x - s * sumF n a h x) * signForm n a' h x =
      (∫ x, b x * signForm n a' h x) - s * ∫ x, sumF n a h x * signForm n a' h x := by
    rw [← integral_const_mul, ← integral_sub i8 (i12.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  have E5 : ∫ x, 2 * (1 - sumF n a h x - sumF n a' h x + s * b x) * (sumH n a h x * sumH n a' h x) =
      2 * (∫ x, sumH n a h x * sumH n a' h x) - 2 * (∫ x, sumF n a h x * sumH n a h x * sumH n a' h x)
        - 2 * (∫ x, sumF n a' h x * sumH n a h x * sumH n a' h x) +
        2 * s * ∫ x, b x * (sumH n a h x * sumH n a' h x) := by
    have e : ∀ x, 2 * (1 - sumF n a h x - sumF n a' h x + s * b x) * (sumH n a h x * sumH n a' h x) =
        2 * (sumH n a h x * sumH n a' h x) - 2 * (sumF n a h x * sumH n a h x * sumH n a' h x) -
          2 * (sumF n a' h x * sumH n a h x * sumH n a' h x) +
          2 * s * (b x * (sumH n a h x * sumH n a' h x)) := fun x => by ring
    have j1 : Integrable fun x => 2 * (sumH n a h x * sumH n a' h x) -
        2 * (sumF n a h x * sumH n a h x * sumH n a' h x) := (i9.const_mul 2).sub (i13.const_mul 2)
    have j2 : Integrable fun x => 2 * (sumH n a h x * sumH n a' h x) -
        2 * (sumF n a h x * sumH n a h x * sumH n a' h x) -
          2 * (sumF n a' h x * sumH n a h x * sumH n a' h x) := j1.sub (i14.const_mul 2)
    simp only [e]
    rw [integral_add j2 (i10.const_mul (2 * s)), integral_sub j1 (i14.const_mul 2),
      integral_sub (i9.const_mul 2) (i13.const_mul 2)]
    simp only [integral_const_mul]
  have F1 : ∫ x, sumF n a h x * sumH n a' h x * sumH n a h x =
      ∫ x, sumF n a h x * sumH n a h x * sumH n a' h x :=
    integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  simp only [energy]
  rw [E1, E2, E3, E4, E5]
  rw [F1] at t2
  linear_combination s * m1 + s * m2 + t1 + t2 - 2 * t3

end Integrals

/-! ### The contribution of an interval -/

/-- The gain of an interval of length one. -/
noncomputable def gainConst : ℝ := 16 / (35 * Real.pi ^ 2)

lemma log_sub_ge {u l k : ℝ} (hu : 0 < u) (hl : 0 < l) (hk : 0 < k) (h : u ≤ k * l) :
    2 / (2 * k + 1) ≤ Real.log (u + l) - Real.log u := by
  have h1 : 0 ≤ l / u := by positivity
  have h2 := Real.le_log_one_add_of_nonneg h1
  have h3 : 1 + l / u = (u + l) / u := by field_simp
  rw [h3, Real.log_div (by positivity) hu.ne'] at h2
  refine le_trans ?_ h2
  rw [show 2 * (l / u) / (l / u + 2) = 2 * l / (l + 2 * u) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Outside the interval the Hilbert transforms of the two halves have the same sign. -/
lemma halves_nonneg {a l x : ℝ} (hl : 0 < l) (hx : x < a ∨ a + 2 * l < x) :
    0 ≤ intervalH a (a + l) x * intervalH (a + l) (a + 2 * l) x := by
  have hp := Real.pi_pos
  rcases hx with hx | hx
  · have h1 : intervalH a (a + l) x ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) hp.le
      rw [← Real.log_neg_eq_log (x - a), ← Real.log_neg_eq_log (x - (a + l))]
      exact Real.log_le_log (by linarith) (by linarith)
    have h2 : intervalH (a + l) (a + 2 * l) x ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) hp.le
      rw [← Real.log_neg_eq_log (x - (a + l)), ← Real.log_neg_eq_log (x - (a + 2 * l))]
      exact Real.log_le_log (by linarith) (by linarith)
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  · refine mul_nonneg (div_nonneg (sub_nonneg.2 ?_) hp.le) (div_nonneg (sub_nonneg.2 ?_) hp.le)
    · exact Real.log_le_log (by linarith) (by linarith)
    · exact Real.log_le_log (by linarith) (by linarith)

/-- On the two adjacent intervals of the same length the product is bounded below. -/
lemma halves_ge {a l x : ℝ} (hl : 0 < l)
    (hx : (a - 2 * l < x ∧ x < a) ∨ (a + 2 * l < x ∧ x < a + 4 * l)) :
    gainConst / 4 ≤ intervalH a (a + l) x * intervalH (a + l) (a + 2 * l) x := by
  have hp := Real.pi_pos
  have e : gainConst / 4 = 2 / 5 / Real.pi * (2 / 7 / Real.pi) := by
    rw [gainConst]; field_simp; norm_num
  rw [e]
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have g1 := log_sub_ge (u := a - x) (l := l) (k := 2) (by linarith) hl (by norm_num) (by linarith)
    have g2 := log_sub_ge (u := a + l - x) (l := l) (k := 3) (by linarith) hl (by norm_num) (by linarith)
    have e1 : intervalH a (a + l) x = -((Real.log (a - x + l) - Real.log (a - x)) / Real.pi) := by
      rw [intervalH, ← Real.log_neg_eq_log (x - a), ← Real.log_neg_eq_log (x - (a + l)), neg_sub, neg_sub,
        show a + l - x = a - x + l by ring]; ring
    have e2 : intervalH (a + l) (a + 2 * l) x =
        -((Real.log (a + l - x + l) - Real.log (a + l - x)) / Real.pi) := by
      rw [intervalH, ← Real.log_neg_eq_log (x - (a + l)), ← Real.log_neg_eq_log (x - (a + 2 * l)),
        neg_sub, neg_sub, show a + 2 * l - x = a + l - x + l by ring]; ring
    rw [e1, e2, neg_mul_neg]
    refine mul_le_mul (div_le_div_of_nonneg_right (le_trans (by norm_num) g1) hp.le)
      (div_le_div_of_nonneg_right (le_trans (by norm_num) g2) hp.le) (by positivity) ?_
    exact div_nonneg (le_trans (by norm_num) g1) hp.le
  · have g1 := log_sub_ge (u := x - (a + l)) (l := l) (k := 3) (by linarith) hl (by norm_num) (by linarith)
    have g2 := log_sub_ge (u := x - (a + 2 * l)) (l := l) (k := 2) (by linarith) hl (by norm_num)
      (by linarith)
    rw [show x - (a + l) + l = x - a by ring] at g1
    rw [show x - (a + 2 * l) + l = x - (a + l) by ring] at g2
    rw [mul_comm (2 / 5 / Real.pi)]
    refine mul_le_mul (div_le_div_of_nonneg_right (le_trans (by norm_num) g1) hp.le)
      (div_le_div_of_nonneg_right (le_trans (by norm_num) g2) hp.le) (by positivity) ?_
    exact div_nonneg (le_trans (by norm_num) g1) hp.le

lemma energy_zero_ge {h : ℝ} (hh : 0 < h) (a : ℝ) {b : ℝ → ℝ} (hbm : Measurable b) (hb : ∀ x, |b x| ≤ 1)
    (hb0 : ∀ x ∈ Ico a (a + h), b x = 0) : -(h / 3) ≤ energy 0 a h b := by
  have c := isConjugate_interval (show a < a + h by linarith)
  set u : ℝ → ℝ := (Ico a (a + h)).indicator fun _ => 1 with hu
  set v : ℝ → ℝ := intervalH a (a + h) with hv
  have hF : ∀ i : Fin (2 ^ 0), blkF a h i = u := fun i => by
    have : (i : ℕ) = 0 := by have := i.2; simpa using this
    rw [blkF, this]; simp [hu]
  have hH : ∀ i : Fin (2 ^ 0), blkH a h i = v := fun i => by
    have : (i : ℕ) = 0 := by have := i.2; simpa using this
    rw [blkH, this]; simp [hv]
  have hR : ∀ i : Fin (2 ^ 0), ∀ x, rowH 0 a h i x = v x := fun i x => by
    simp only [rowH, dyadicSign, hH, one_mul]; simp
  have e1 : ∀ x, innerDensity 0 a h x = u x * v x * v x := fun x => by
    simp only [innerDensity, hF, hR]; simp [sq, mul_assoc]
  have e2 : ∀ x, signForm 0 a h x = v x * v x := fun x => by
    simp only [signForm, hH, hR]; simp
  have t := c.integral_three c c
  have t2 := (c.integral_two c).1
  have iu : ∫ x, u x = h := by
    rw [hu, integral_indicator measurableSet_Ico]
    simp [hh.le]
  have u3 : ∀ x, u x * u x * u x = u x := fun x => by simp only [hu, indicator_apply]; split_ifs <;> simp
  have u2 : ∀ x, u x * u x = u x := fun x => by simp only [hu, indicator_apply]; split_ifs <;> simp
  simp only [u3, iu] at t
  simp only [u2, iu] at t2
  have i1 : Integrable fun x => v x * v x := c.memLp.2.2.1.integrable_mul c.memLp.2.2.1
  have i2 := integrable_mul_three c.memLp.2.1 c.memLp.2.2.2 c.memLp.2.2.2
  have i3 := bdd_mul_integrable hbm hb i1
  have key : ∫ x, (u x * v x * v x - v x * v x) ≤ ∫ x, b x * (v x * v x) := by
    refine integral_mono (i2.sub i1) i3 fun x => ?_
    simp only
    by_cases hx : x ∈ Ico a (a + h)
    · have : u x = 1 := by rw [hu, indicator_of_mem hx]
      rw [this, hb0 x hx]; ring_nf; exact le_rfl
    · have : u x = 0 := by rw [hu, indicator_of_notMem hx]
      rw [this]
      nlinarith [(abs_le.1 (hb x)).1, mul_self_nonneg (v x)]
  rw [integral_sub i2 i1] at key
  simp only [energy, e1, e2]
  linarith

lemma measurable_sumF (n : ℕ) (a h : ℝ) : Measurable (sumF n a h) :=
  Finset.measurable_fun_sum _ fun j _ => measurable_const.indicator measurableSet_Ico

/-- **Lower bound for the energy.**  The weight `b` vanishes on the interval and has the value
`(-1)^n` on one of the two adjacent intervals of the same length. -/
theorem energy_ge {h : ℝ} (hh : 0 < h) : ∀ (n : ℕ) (a : ℝ) (b : ℝ → ℝ), Measurable b →
    (∀ x, |b x| ≤ 1) → (∀ x ∈ Ico a (a + 2 ^ n * h), b x = 0) →
    ((∀ x ∈ Ico (a - 2 ^ n * h) a, b x = (-1) ^ n) ∨
      ∀ x ∈ Ico (a + 2 ^ n * h) (a + 2 * (2 ^ n * h)), b x = (-1) ^ n) →
    (gainConst * n - 1 / 3) * (2 ^ n * h) ≤ energy n a h b := by
  intro n
  induction n with
  | zero =>
    intro a b hbm hb hb0 _
    rw [pow_zero, one_mul] at hb0 ⊢
    refine le_trans (le_of_eq ?_) (energy_zero_ge hh a hbm hb hb0)
    push_cast; ring
  | succ n ih =>
    intro a b hbm hb hb0 hsib
    set l : ℝ := 2 ^ n * h with hl
    have hl0 : 0 < l := by positivity
    have el : (2 : ℝ) ^ (n + 1) * h = 2 * l := by rw [hl, pow_succ]; ring
    rw [el] at hb0 hsib ⊢
    rw [energy_succ hh n a hbm hb, ← hl]
    set s : ℝ := (-1) ^ (n + 1) with hs
    have hs1 : s * s = 1 := by rw [← sq]; exact neg_one_pow_sq _
    have hs2 : |s| = 1 := by rw [hs, abs_pow]; simp
    have hsn : (-1 : ℝ) ^ n = -s := by rw [hs, pow_succ]; ring
    have F1 : ∀ x, sumF n a h x = (Ico a (a + l)).indicator (fun _ => 1) x := sumF_eq hh n a
    have F2 : ∀ x, sumF n (a + l) h x = (Ico (a + l) (a + l + l)).indicator (fun _ => 1) x :=
      sumF_eq hh n (a + l)
    have v1 : ∀ x ∈ Ico a (a + l), sumF n a h x = 1 ∧ sumF n (a + l) h x = 0 := fun x hx => by
      rw [F1, F2, indicator_of_mem hx, indicator_of_notMem fun h => by linarith [h.1, hx.2]]
      exact ⟨rfl, rfl⟩
    have v2 : ∀ x ∈ Ico (a + l) (a + l + l), sumF n a h x = 0 ∧ sumF n (a + l) h x = 1 := fun x hx => by
      rw [F1, F2, indicator_of_mem hx, indicator_of_notMem fun h => by linarith [h.2, hx.1]]
      exact ⟨rfl, rfl⟩
    have v3 : ∀ x, x ∉ Ico a (a + 2 * l) → sumF n a h x = 0 ∧ sumF n (a + l) h x = 0 := fun x hx => by
      rw [F1, F2,
        indicator_of_notMem (show x ∉ Ico a (a + l) from fun h => hx ⟨h.1, by linarith [h.2]⟩),
        indicator_of_notMem (show x ∉ Ico (a + l) (a + l + l) from fun h =>
          hx ⟨by linarith [h.1], by linarith [h.2]⟩)]
      exact ⟨rfl, rfl⟩
    have w1 : ∀ x ∈ Ico a (a + l), b x = 0 := fun x hx => hb0 x ⟨hx.1, by linarith [hx.2]⟩
    have w2 : ∀ x ∈ Ico (a + l) (a + l + l), b x = 0 := fun x hx =>
      hb0 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have cases : ∀ x, x ∈ Ico a (a + l) ∨ x ∈ Ico (a + l) (a + l + l) ∨ x ∉ Ico a (a + 2 * l) := by
      intro x
      by_cases h1 : x ∈ Ico a (a + 2 * l)
      · rcases lt_or_ge x (a + l) with h2 | h2
        · exact Or.inl ⟨h1.1, h2⟩
        · exact Or.inr (Or.inl ⟨h2, by linarith [h1.2]⟩)
      · exact Or.inr (Or.inr h1)
    have p1 := ih a (fun x => b x - s * sumF n (a + l) h x)
      (hbm.sub ((measurable_sumF n _ h).const_mul s))
      (fun x => by
        rcases cases x with hx | hx | hx
        · simp only [(v1 x hx).2, w1 x hx]; simp
        · simp only [(v2 x hx).2, w2 x hx]; simp [hs2]
        · simp only [(v3 x hx).2]; simpa using hb x)
      (fun x hx => by simp only [(v1 x hx).2, w1 x hx]; simp)
      (Or.inr fun x hx => by
        have hx : x ∈ Ico (a + l) (a + l + l) := ⟨hx.1, by linarith [hx.2]⟩
        simp only [(v2 x hx).2, w2 x hx, hsn]; ring)
    have p2 := ih (a + l) (fun x => b x - s * sumF n a h x)
      (hbm.sub ((measurable_sumF n _ h).const_mul s))
      (fun x => by
        rcases cases x with hx | hx | hx
        · simp only [(v1 x hx).1, w1 x hx]; simp [hs2]
        · simp only [(v2 x hx).1, w2 x hx]; simp
        · simp only [(v3 x hx).1]; simpa using hb x)
      (fun x hx => by simp only [(v2 x hx).1, w2 x hx]; simp)
      (Or.inl fun x hx => by
        have hx : x ∈ Ico a (a + l) := ⟨by linarith [hx.1], hx.2⟩
        simp only [(v1 x hx).1, w1 x hx, hsn]; ring)
    -- the new contribution
    have c := sum_isConjugate hh n a
    have c' := sum_isConjugate hh n (a + l)
    have i9 : Integrable fun x => sumH n a h x * sumH n (a + l) h x :=
      c.memLp.2.2.1.integrable_mul c'.memLp.2.2.1
    have hsb : ∀ x, |s * b x| ≤ 1 := fun x => by rw [abs_mul, hs2, one_mul]; exact hb x
    have big : ∀ x, 0 ≤ 1 - sumF n a h x - sumF n (a + l) h x + s * b x ∧
        1 - sumF n a h x - sumF n (a + l) h x + s * b x ≤ 2 := fun x => by
      have h1 := abs_le.1 (hsb x)
      rcases cases x with hx | hx | hx
      · rw [(v1 x hx).1, (v1 x hx).2, w1 x hx]; constructor <;> simp
      · rw [(v2 x hx).1, (v2 x hx).2, w2 x hx]; constructor <;> simp
      · rw [(v3 x hx).1, (v3 x hx).2]; constructor <;> linarith [h1.1, h1.2]
    have iB : Integrable fun x => 2 * (1 - sumF n a h x - sumF n (a + l) h x + s * b x) *
        (sumH n a h x * sumH n (a + l) h x) := by
      refine i9.bdd_mul (c := 4) ?_ (ae_of_all _ fun x => ?_)
      · exact ((((measurable_const.sub (measurable_sumF n a h)).sub
          (measurable_sumF n _ h)).add (hbm.const_mul s)).const_mul 2).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(big x).1, (big x).2]
    have H1 : ∀ x, sumH n a h x = intervalH a (a + l) x := sumH_eq n a h
    have H2 : ∀ x, sumH n (a + l) h x = intervalH (a + l) (a + 2 * l) x := fun x => by
      rw [sumH_eq, ← hl, show a + l + l = a + 2 * l by ring]
    have hg0 : 0 ≤ gainConst := by unfold gainConst; positivity
    have new : ∀ A : Set ℝ, MeasurableSet A → volume A ≠ ∞ → volume.real A = 2 * l →
        (∀ x ∈ A, (a - 2 * l ≤ x ∧ x < a) ∨ (a + 2 * l ≤ x ∧ x < a + 4 * l)) →
        (∀ x ∈ A, b x = s) → gainConst * (2 * l) ≤
          ∫ x, 2 * (1 - sumF n a h x - sumF n (a + l) h x + s * b x) *
            (sumH n a h x * sumH n (a + l) h x) := by
      intro A hA hAf hAv hAx hAb
      have e : ∫ x, A.indicator (fun _ => gainConst) x = gainConst * (2 * l) := by
        rw [integral_indicator hA, setIntegral_const, smul_eq_mul, hAv, mul_comm]
      rw [← e]
      refine integral_mono_ae ((integrable_indicator_iff hA).2 (integrableOn_const hAf)) iB ?_
      filter_upwards [Measure.ae_ne volume (a - 2 * l), Measure.ae_ne volume (a + 2 * l)] with x n1 n2
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        have hx1 : (a - 2 * l < x ∧ x < a) ∨ (a + 2 * l < x ∧ x < a + 4 * l) := by
          rcases hAx x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨lt_of_le_of_ne h1 n1.symm, h2⟩
          · exact Or.inr ⟨lt_of_le_of_ne h1 n2.symm, h2⟩
        have hx2 : x ∉ Ico a (a + 2 * l) := fun h => by
          rcases hx1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · linarith [h.1]
          · linarith [h.2]
        rw [(v3 x hx2).1, (v3 x hx2).2, hAb x hx, hs1, H1, H2]
        have := halves_ge hl0 hx1
        linarith
      · rw [indicator_of_notMem hx]
        by_cases hx2 : x ∈ Ico a (a + 2 * l)
        · refine le_of_eq (Eq.symm ?_)
          rcases cases x with h1 | h1 | h1
          · simp only [(v1 x h1).1, (v1 x h1).2, w1 x h1]; ring
          · simp only [(v2 x h1).1, (v2 x h1).2, w2 x h1]; ring
          · exact absurd hx2 h1
        · refine mul_nonneg (mul_nonneg zero_le_two (big x).1) ?_
          rw [H1, H2]
          refine halves_nonneg hl0 ?_
          rcases lt_or_ge x a with h1 | h1
          · exact Or.inl h1
          · refine Or.inr (lt_of_le_of_ne ?_ n2.symm)
            by_contra h2
            exact hx2 ⟨h1, not_le.1 h2⟩
    have p3 : gainConst * (2 * l) ≤ ∫ x, 2 * (1 - sumF n a h x - sumF n (a + l) h x + s * b x) *
            (sumH n a h x * sumH n (a + l) h x) := by
      rcases hsib with hb1 | hb1
      · refine new (Ico (a - 2 * l) a) measurableSet_Ico measure_Ico_lt_top.ne ?_ (fun x hx => Or.inl hx) hb1
        rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]; ring
      · refine new (Ico (a + 2 * l) (a + 2 * (2 * l))) measurableSet_Ico measure_Ico_lt_top.ne ?_
          (fun x hx => Or.inr ⟨hx.1, by linarith [hx.2]⟩) hb1
        rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]; ring
    have := add_le_add (add_le_add p1 p2) p3
    refine le_trans (le_of_eq ?_) this
    push_cast; ring

/-- The energy without exterior weight. -/
theorem energy_free_ge {h : ℝ} (hh : 0 < h) (n : ℕ) (a : ℝ) :
    (gainConst * n - 1 / 3) * (2 ^ (n + 1) * h) ≤ ∫ x, innerDensity (n + 1) a h x := by
  set l : ℝ := 2 ^ n * h with hl
  have hl0 : 0 < l := by positivity
  have el : (2 : ℝ) ^ (n + 1) * h = 2 * l := by rw [hl, pow_succ]; ring
  have h0 := energy_succ hh n a (b := fun _ => 0) measurable_const (fun x => by simp)
  rw [← hl] at h0
  set s : ℝ := (-1) ^ (n + 1) with hs
  have hs2 : |s| = 1 := by rw [hs, abs_pow]; simp
  have hsn : (-1 : ℝ) ^ n = -s := by rw [hs, pow_succ]; ring
  have F1 : ∀ x, sumF n a h x = (Ico a (a + l)).indicator (fun _ => 1) x := sumF_eq hh n a
  have F2 : ∀ x, sumF n (a + l) h x = (Ico (a + l) (a + l + l)).indicator (fun _ => 1) x :=
    sumF_eq hh n (a + l)
  have ab : ∀ (A : Set ℝ) (x : ℝ), |(0 : ℝ) - s * A.indicator (fun _ => 1) x| ≤ 1 := fun A x => by
    classical
    rw [zero_sub, abs_neg, abs_mul, hs2, one_mul, indicator_apply]; split_ifs <;> simp
  have p1 := energy_ge hh n a (fun x => 0 - s * sumF n (a + l) h x)
    (measurable_const.sub ((measurable_sumF n _ h).const_mul s)) (fun x => by simp only [F2]; exact ab _ x)
    (fun x hx => by
      simp only [F2]; rw [indicator_of_notMem fun h => by linarith [h.1, hx.2]]; ring)
    (Or.inr fun x hx => by
      simp only [F2]; rw [indicator_of_mem (show x ∈ Ico (a + l) (a + l + l) from ⟨by linarith [hx.1], by linarith [hx.2]⟩),
        hsn]; ring)
  have p2 := energy_ge hh n (a + l) (fun x => 0 - s * sumF n a h x)
    (measurable_const.sub ((measurable_sumF n _ h).const_mul s)) (fun x => by simp only [F1]; exact ab _ x)
    (fun x hx => by
      simp only [F1]; rw [indicator_of_notMem fun h => by linarith [h.2, hx.1]]; ring)
    (Or.inl fun x hx => by
      simp only [F1]; rw [indicator_of_mem (show x ∈ Ico a (a + l) from ⟨by linarith [hx.1], hx.2⟩), hsn]; ring)
  have p3 : 0 ≤ ∫ x, 2 * (1 - sumF n a h x - sumF n (a + l) h x + s * 0) *
        (sumH n a h x * sumH n (a + l) h x) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [Measure.ae_ne volume (a + 2 * l)] with x n2
    rw [sumH_eq, sumH_eq, ← hl, show a + l + l = a + 2 * l by ring, F1, F2]
    simp only [indicator_apply, mem_Ico, Pi.zero_apply]
    by_cases h1 : x < a
    · rw [ite_eq_right fun h => by linarith [h.1], ite_eq_right fun h => by linarith [h.1]]
      have := halves_nonneg hl0 (Or.inl h1)
      linarith
    by_cases h2 : x < a + l
    · rw [ite_eq_left ⟨not_lt.1 h1, h2⟩, ite_eq_right fun h => by linarith [h.1]]
      refine le_of_eq ?_; ring
    by_cases h3 : x < a + 2 * l
    · rw [ite_eq_right fun h => h2 h.2, ite_eq_left ⟨not_lt.1 h2, by linarith⟩]
      refine le_of_eq ?_; ring
    · rw [ite_eq_right fun h => h2 h.2, ite_eq_right fun h => h3 (by linarith [h.2])]
      have := halves_nonneg hl0 (Or.inr (lt_of_le_of_ne (not_lt.1 h3) n2.symm))
      linarith
  have e : energy (n + 1) a h (fun _ => 0) = ∫ x, innerDensity (n + 1) a h x := by simp [energy]
  rw [← e, h0, el]
  linarith

/-! ### The constant of `Y_n` -/

variable {𝕜 : Type*} [RCLike 𝕜]

lemma norm_dyadicMatrix_le {n : ℕ} (x : Fin (2 ^ n) → 𝕜) : ‖dyadicMatrix 𝕜 n x‖ ≤ l1Norm x := by
  refine (pi_norm_le_iff_of_nonneg (l1Norm_nonneg x)).2 fun i => ?_
  change ‖∑ j : Fin (2 ^ n), dyadicSign n i j • x j‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_dyadicSign, one_mul]

/-- The test function has norm at most one, in every space with a graph norm whose operator is
bounded from `ℓ¹` to `ℓ^∞` with norm one. -/
lemma innerDensity_le {n : ℕ} (x : ℝ) :
    innerDensity n 0 (1 / 2 ^ n) x ≤ ‖dyadicMatrix 𝕜 n (testH 𝕜 n x)‖ ^ 2 := by
  have e1 : ∀ j : Fin (2 ^ n), ‖testFun 𝕜 n x j‖ = blkF 0 (1 / 2 ^ n) j x := fun j => by
    rw [testFun, RCLike.norm_ofReal, abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) x), blkF]
    congr 2 <;> ring
  have e2 : ∀ i : Fin (2 ^ n), dyadicMatrix 𝕜 n (testH 𝕜 n x) i =
      ((rowH n 0 (1 / 2 ^ n) i x : ℝ) : 𝕜) := fun i => by
    simp only [dyadicMatrix, LinearMap.coe_mk, AddHom.coe_mk, testH, rowH, blkH]
    rw [RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul]
    congr 3 <;> ring
  set M := ‖dyadicMatrix 𝕜 n (testH 𝕜 n x)‖ with hM
  have h1 : ∀ i : Fin (2 ^ n), rowH n 0 (1 / 2 ^ n) i x ^ 2 ≤ M ^ 2 := fun i => by
    have := norm_le_pi_norm (dyadicMatrix 𝕜 n (testH 𝕜 n x)) i
    rw [e2, RCLike.norm_ofReal] at this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have h2 : ∑ i : Fin (2 ^ n), blkF 0 (1 / 2 ^ n) i x ≤ 1 := by
    have := l1Norm_testFun_le (𝕜 := 𝕜) (n := n) x
    simp only [l1Norm, e1] at this
    refine this.trans ?_
    rw [indicator_apply]; split_ifs <;> simp
  calc innerDensity n 0 (1 / 2 ^ n) x ≤ ∑ i : Fin (2 ^ n), blkF 0 (1 / 2 ^ n) i x * M ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i)
          (indicator_nonneg (fun _ _ => zero_le_one) x)
    _ ≤ 1 * M ^ 2 := by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = M ^ 2 := one_mul _

/-- The `L²` norm of the Hilbert transform of the test function in `Y_n`. -/
theorem integral_testH_ge (n : ℕ) (g : ℝ → SpaceY 𝕜 (n + 1))
    (hg : ∀ x, coords (g x) = testH 𝕜 (n + 1) x) : gainConst * n - 1 / 3 ≤ ∫ x, ‖g x‖ ^ 2 := by
  have hh : (0 : ℝ) < 1 / 2 ^ (n + 1) := by positivity
  have h1 := energy_free_ge hh n 0
  rw [mul_one_div_cancel (by positivity), mul_one] at h1
  refine h1.trans ?_
  have hm : MemLp g 2 := memLp_of_coord fun i => by
    simp only [hg]; exact (test_isTransform (𝕜 := 𝕜) (n + 1) i).right
  refine integral_mono (integrable_innerDensity hh (n + 1) 0) hm.norm.integrable_sq fun x => ?_
  have h2 : ‖dyadicMatrix 𝕜 (n + 1) (coords (g x))‖ ≤ ‖g x‖ := le_max_left _ _
  rw [hg] at h2
  exact (innerDensity_le (𝕜 := 𝕜) x).trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)

/-- The Hilbert transform constant of `Y_n` in `L²` is at least `√n/6`. -/
theorem le_hilbertConstant_spaceY (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ENNReal.ofReal (√n / 6) ≤ hilbertConstant 2 (SpaceY 𝕜 n) := by
  refine le_sInf fun C hbd => ?_
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  have hT := dyadicMatrix_bounded (𝕜 := 𝕜) n
  by_cases hn : n ≤ 36
  · refine le_trans ?_ (one_le_of_bound hT hC hbd)
    rw [ENNReal.ofReal_le_one, div_le_one (by norm_num)]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have : (n : ℝ) ≤ 36 := by exact_mod_cast hn
    linarith
  push Not at hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set f : ℝ → SpaceY 𝕜 (m + 1) := testFun 𝕜 (m + 1) with hf
  set g : ℝ → SpaceY 𝕜 (m + 1) := testH 𝕜 (m + 1) with hg
  have ht : IsTransformV (fun x => coords (f x)) (fun x => coords (g x)) := test_isTransform (m + 1)
  have hfm : MemLp f 2 := memLp_of_coord fun i => (ht i).left
  have hgm : MemLp g 2 := memLp_of_coord fun i => (ht i).right
  have h := extend_L2 hT hC hbd hfm hgm ht
  have h1 : ∫ x, ‖f x‖ ^ 2 ≤ 1 := by
    have hi : Integrable ((Ico (0 : ℝ) 1).indicator fun _ => (1 : ℝ)) :=
      (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
    have e : ∫ x, (Ico (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x = 1 := by
      rw [integral_indicator measurableSet_Ico]; simp
    rw [← e]
    refine integral_mono hfm.norm.integrable_sq hi fun x => ?_
    have h2 : ‖f x‖ ≤ (Ico (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x :=
      (max_le (norm_dyadicMatrix_le _) (eNorm_le_l1Norm _)).trans (l1Norm_testFun_le (𝕜 := 𝕜) x)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (le_of_eq ?_)
    simp only [indicator_apply]; split_ifs <;> simp
  have h2 : gainConst * m - 1 / 3 ≤ ∫ x, ‖g x‖ ^ 2 := integral_testH_ge m g fun _ => rfl
  have h3 : √((m + 1 : ℕ) : ℝ) / 6 ≤ √(∫ x, ‖g x‖ ^ 2) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ h2)
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hm : (36 : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 hn
    have hp : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
    have hg : (0.045 : ℝ) ≤ gainConst := by
      rw [gainConst, le_div_iff₀ (by positivity)]; nlinarith
    push_cast
    nlinarith
  rw [eLpNorm_two_eq hfm, eLpNorm_two_eq hgm] at h
  calc ENNReal.ofReal (√((m + 1 : ℕ) : ℝ) / 6) ≤ _ := ENNReal.ofReal_le_ofReal h3
    _ ≤ _ := h
    _ ≤ C * 1 := by
        gcongr
        rw [ENNReal.ofReal_le_one]; exact Real.sqrt_le_iff.2 ⟨zero_le_one, by simpa using h1⟩
    _ = C := mul_one C

end HilbertUmdAllExponents.Line
