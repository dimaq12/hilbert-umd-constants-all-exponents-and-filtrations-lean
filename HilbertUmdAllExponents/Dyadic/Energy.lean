import HilbertUmdAllExponents.Dyadic.CubicNorm

/-!
# The cubic energy estimate

Leaves of the dyadic tree of depth `n` are indexed by `Cube n`, the first coordinate deciding
between the left half (`false`) and the right half (`true`).  The operator `kOp` is the
antisymmetric matrix `sgn (i - j)`.  For non-negative `f` the energy
`E ∑ᵢ fᵢ |U (K f)ᵢ|²` grows by a fixed multiple of `E (∑ᵢ fᵢ)³` at each level of the tree.

The scheme of the proof is that of Section 3 of E. Lorist and J. van Neerven, arXiv:2609.10444.  Here
the increment is estimated by the weighted Davis inequality.
-/

open Finset ComplexConjugate

namespace HilbertUmdAllExponents.Dyadic

theorem sum_cube_succ {F : Type*} [AddCommMonoid F] {n : ℕ} (f : Cube (n + 1) → F) :
    ∑ ω, f ω = ∑ ω : Cube n, f (Fin.cons true ω) + ∑ ω : Cube n, f (Fin.cons false ω) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl

/-- The antisymmetric summation matrix `sgn (i - j)` on the leaves of the dyadic tree. -/
def kOp {V : Type*} [AddCommGroup V] : ∀ {n : ℕ}, (Cube n → V) → Cube n → V
  | 0, _, _ => 0
  | _ + 1, x, i => kOp (fun j => x (Fin.cons (i 0) j)) (Fin.tail i) +
      if i 0 then ∑ j, x (Fin.cons false j) else -∑ j, x (Fin.cons true j)

theorem kOp_cons_true {V : Type*} [AddCommGroup V] {n : ℕ} (x : Cube (n + 1) → V) (i : Cube n) :
    kOp x (Fin.cons true i) = kOp (fun j => x (Fin.cons true j)) i + ∑ j, x (Fin.cons false j) := by
  simp only [kOp, Fin.cons_zero, Fin.tail_cons, ite_true]

theorem kOp_cons_false {V : Type*} [AddCommGroup V] {n : ℕ} (x : Cube (n + 1) → V) (i : Cube n) :
    kOp x (Fin.cons false i) = kOp (fun j => x (Fin.cons false j)) i - ∑ j, x (Fin.cons true j) := by
  simp only [kOp, Fin.cons_zero, Fin.tail_cons, sub_eq_add_neg]
  simp

section para

/-- The antisymmetric product of two functions and their transforms is a martingale. -/
theorem condAvg_para : ∀ {n : ℕ} (mu : ℕ → ℂ) (u v : Cube n → ℂ) (α β : ℂ) (k : ℕ) (ω : Cube n),
    condAvg k (fun η => v η * (α + trans mu u η) - u η * (β + trans mu v η)) ω =
      condAvg k v ω * (α + condAvg k (trans mu u) ω) -
        condAvg k u ω * (β + condAvg k (trans mu v) ω)
  | 0, mu, u, v, α, β, k, ω => by
    have e : ∀ g : Cube 0 → ℂ, condAvg k g ω = g ω := fun g => by
      unfold condAvg
      rw [avg_zero_dim _ ω]
      exact congrArg g (Subsingleton.elim _ _)
    simp only [e]
  | n + 1, mu, u, v, α, β, 0, ω => by
    have h := avg_trans_mul mu u v
    have e : ∀ (c : ℂ) (g : Cube (n + 1) → ℂ), avg (fun ω => g ω * c) = avg g * c := fun c g => by
      simp only [mul_comm _ c]; exact avg_smul c g
    simp only [condAvg_zero, avg_trans, add_zero, mul_add]
    rw [avg_vsub, avg_add, avg_add, e, e]
    have h' : avg (fun ω => v ω * trans mu u ω) = avg fun ω => u ω * trans mu v ω := by
      rw [← h]; congr 1; funext ω; ring
    rw [h']; ring
  | n + 1, mu, u, v, α, β, k + 1, ω => by
    have e : ∀ g : Cube (n + 1) → ℂ, condAvg (k + 1) g ω =
        condAvg k (fun η => g (Fin.cons (ω 0) η)) (Fin.tail ω) := by
      intro g
      have := condAvg_succ k g (ω 0) (Fin.tail ω)
      rwa [Fin.cons_self_tail] at this
    simp only [e, trans_cons, ← add_assoc]
    rw [condAvg_para, condAvg_const_add, condAvg_const_add]
    ring

theorem sqrt_sum_sq_le {s : Finset ℕ} {x y z : ℕ → ℝ} {a b X Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hz : ∀ k ∈ s, |z k| ≤ a * x k + b * y k) :
    Real.sqrt (∑ k ∈ s, z k ^ 2) ≤
      a * Real.sqrt (X + ∑ k ∈ s, x k ^ 2) + b * Real.sqrt (Y + ∑ k ∈ s, y k ^ 2) := by
  have sx : 0 ≤ ∑ k ∈ s, x k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have sy : 0 ≤ ∑ k ∈ s, y k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∑ k ∈ s, z k ^ 2 ≤ a ^ 2 * ∑ k ∈ s, x k ^ 2 + 2 * a * b * ∑ k ∈ s, x k * y k +
      b ^ 2 * ∑ k ∈ s, y k ^ 2 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun k hk => ?_
    have := pow_le_pow_left₀ (abs_nonneg _) (hz k hk) 2
    rw [sq_abs] at this
    linarith
  have h2 : ∑ k ∈ s, x k * y k ≤ Real.sqrt (X + ∑ k ∈ s, x k ^ 2) *
      Real.sqrt (Y + ∑ k ∈ s, y k ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ((sum_mul_sq_le_sq_mul_sq s x y).trans ?_)
    exact mul_le_mul (by linarith) (by linarith) sy (by linarith)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, h1.trans ?_⟩
  have p := Real.sq_sqrt (show 0 ≤ X + ∑ k ∈ s, x k ^ 2 by positivity)
  have q := Real.sq_sqrt (show 0 ≤ Y + ∑ k ∈ s, y k ^ 2 by positivity)
  have r := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * a * b by positivity)
  have p' : a ^ 2 * ∑ k ∈ s, x k ^ 2 ≤ a ^ 2 * (X + ∑ k ∈ s, x k ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a)
  have q' : b ^ 2 * ∑ k ∈ s, y k ^ 2 ≤ b ^ 2 * (Y + ∑ k ∈ s, y k ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg b)
  rw [← p] at p'
  rw [← q] at q'
  nlinarith

/-- The square function of the antisymmetric product. -/
theorem sqFun_para_le {n : ℕ} {mu : ℕ → ℂ} (hmu : ∀ k, ‖mu k‖ ≤ 1) (u v : Cube n → ℂ)
    (ω : Cube n) :
    sqFun (fun η => v η * trans mu u η - u η * trans mu v η) ω ≤
      (maxFun (fun η => ‖u η‖) ω + maxFun (fun η => ‖trans mu u η‖) ω) * sqFun v ω +
        (maxFun (fun η => ‖v η‖) ω + maxFun (fun η => ‖trans mu v η‖) ω) * sqFun u ω := by
  have hc : ∀ k, condAvg k (fun η => v η * trans mu u η - u η * trans mu v η) ω =
      condAvg k v ω * condAvg k (trans mu u) ω - condAvg k u ω * condAvg k (trans mu v) ω := by
    intro k
    have := condAvg_para mu u v 0 0 k ω
    simpa only [zero_add] using this
  have hpos : ∀ g : Cube n → ℂ, 0 ≤ maxFun (fun η => ‖g η‖) ω := fun g =>
    (norm_nonneg _).trans (le_maxFun (fun η => ‖g η‖) ω)
  have h0 : condAvg 0 (fun η => v η * trans mu u η - u η * trans mu v η) ω = 0 := by
    rw [hc, condAvg_zero, condAvg_zero, condAvg_zero, condAvg_zero, avg_trans, avg_trans]; ring
  unfold sqFun
  rw [h0, norm_zero, zero_pow two_ne_zero, zero_add]
  refine sqrt_sum_sq_le (add_nonneg (hpos u) (hpos _)) (add_nonneg (hpos v) (hpos _))
    (sq_nonneg _) (sq_nonneg _) fun k hk => ?_
  have hk' := mem_range.1 hk
  rw [abs_of_nonneg (norm_nonneg _), hc, hc]
  have du := condAvg_trans_sub mu u ω k hk'
  have dv := condAvg_trans_sub mu v ω k hk'
  rw [smul_eq_mul] at du dv
  have e : condAvg (k + 1) v ω * condAvg (k + 1) (trans mu u) ω -
      condAvg (k + 1) u ω * condAvg (k + 1) (trans mu v) ω -
      (condAvg k v ω * condAvg k (trans mu u) ω - condAvg k u ω * condAvg k (trans mu v) ω) =
      (condAvg k (trans mu u) ω - mu k * condAvg k u ω) * (condAvg (k + 1) v ω - condAvg k v ω) -
      (condAvg k (trans mu v) ω - mu k * condAvg k v ω) *
        (condAvg (k + 1) u ω - condAvg k u ω) := by
    linear_combination condAvg (k + 1) v ω * du - condAvg (k + 1) u ω * dv
  rw [e]
  have b : ∀ g : Cube n → ℂ, ‖condAvg k (trans mu g) ω - mu k * condAvg k g ω‖ ≤
      maxFun (fun η => ‖g η‖) ω + maxFun (fun η => ‖trans mu g η‖) ω := by
    intro g
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, add_comm]
    refine add_le_add ?_ (norm_condAvg_le_maxFun _ ω k hk'.le)
    exact (mul_le_of_le_one_left (norm_nonneg _) (hmu k)).trans
      (norm_condAvg_le_maxFun _ ω k hk'.le)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (b u) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (b v) (norm_nonneg _))

end para

/-- The transform of a real function, with complex multipliers. -/
noncomputable def rtrans {m : ℕ} (lam : ℕ → ℂ) (u : Cube m → ℝ) : Cube m → ℂ :=
  trans lam fun η => (u η : ℂ)

theorem rtrans_add {m : ℕ} (lam : ℕ → ℂ) (u v : Cube m → ℝ) (ω : Cube m) :
    rtrans lam (fun η => u η + v η) ω = rtrans lam u ω + rtrans lam v ω := by
  unfold rtrans; push_cast; exact trans_add lam _ _ ω

theorem rtrans_sub {m : ℕ} (lam : ℕ → ℂ) (u v : Cube m → ℝ) (ω : Cube m) :
    rtrans lam (fun η => u η - v η) ω = rtrans lam u ω - rtrans lam v ω := by
  unfold rtrans; push_cast; exact trans_sub lam _ _ ω

theorem conj_rtrans {m : ℕ} (lam : ℕ → ℂ) (u : Cube m → ℝ) (ω : Cube m) :
    conj (rtrans lam u ω) = rtrans (fun k => conj (lam k)) u ω := by
  have h : ∀ k, condAvg k (fun η => (u η : ℂ)) ω = ((condAvg k u ω : ℝ) : ℂ) := fun k =>
    condAvg_map Complex.ofRealCLM.toLinearMap k u ω
  simp only [rtrans, trans, h, map_sum, smul_eq_mul, map_mul, map_sub, Complex.conj_ofReal]

/-- The antisymmetric product attached to a node of the tree. -/
noncomputable def cfun {m : ℕ} (lam : ℕ → ℂ) (u v : Cube m → ℝ) (ω : Cube m) : ℂ :=
  (v ω : ℂ) * rtrans (fun k => conj (lam k)) u ω - (u ω : ℂ) * rtrans (fun k => conj (lam k)) v ω

/-- The contribution of a node of the tree to the energy. -/
noncomputable def node {m : ℕ} (lam : ℕ → ℂ) (G u v : Cube m → ℝ) : ℝ :=
  avg (fun ω => u ω * ‖rtrans lam v ω‖ ^ 2 + v ω * ‖rtrans lam u ω‖ ^ 2) +
    4 * Real.sqrt 2 * avg (fun ω => sqFun (cfun lam u v) ω * maxFun G ω)

/-- The energy of a non-negative family with an offset `b`. -/
noncomputable def energy {m n : ℕ} (lam : ℕ → ℂ) (f : Cube m → Cube n → ℝ) (b : Cube m → ℝ) : ℝ :=
  avg fun ω => ∑ i, f ω i * ‖rtrans lam (fun η => b η + kOp (f η) i) ω‖ ^ 2

/-- One step of the recursion over the tree. -/
theorem energy_step {m : ℕ} {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1) {b u v G : Cube m → ℝ}
    (hb : ∀ ω, |b ω| ≤ G ω) :
    avg (fun ω => u ω * ‖rtrans lam (fun η => b η - v η) ω‖ ^ 2 +
      v ω * ‖rtrans lam (fun η => b η + u η) ω‖ ^ 2) ≤
      avg (fun ω => (u ω + v ω) * ‖rtrans lam b ω‖ ^ 2) + node lam G u v := by
  have hG : ∀ ω, 0 ≤ G ω := fun ω => (abs_nonneg _).trans (hb ω)
  have hpt : ∀ ω, u ω * ‖rtrans lam (fun η => b η - v η) ω‖ ^ 2 +
      v ω * ‖rtrans lam (fun η => b η + u η) ω‖ ^ 2 =
      (u ω + v ω) * ‖rtrans lam b ω‖ ^ 2 +
        (u ω * ‖rtrans lam v ω‖ ^ 2 + v ω * ‖rtrans lam u ω‖ ^ 2) +
        2 * (rtrans lam b ω * cfun lam u v ω).re := by
    intro ω
    rw [rtrans_sub, rtrans_add, cfun, ← conj_rtrans, ← conj_rtrans]
    set B := rtrans lam b ω
    set Y := rtrans lam v ω
    set X := rtrans lam u ω
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hre : avg (fun ω => (rtrans lam b ω * cfun lam u v ω).re) =
      (avg fun ω => (b ω : ℂ) * trans lam (cfun lam u v) ω).re := by
    rw [← avg_trans_mul]
    exact avg_map Complex.reLm fun ω => rtrans lam b ω * cfun lam u v ω
  have hcross : avg (fun ω => (rtrans lam b ω * cfun lam u v ω).re) ≤
      2 * Real.sqrt 2 * avg (fun ω => sqFun (cfun lam u v) ω * maxFun G ω) := by
    rw [hre]
    refine (Complex.re_le_norm _).trans ((norm_avg_le _).trans ?_)
    refine (avg_mono fun ω => ?_).trans ((weighted_davis (trans lam (cfun lam u v)) G hG).trans ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (hb ω) (norm_nonneg _)
    · refine mul_le_mul_of_nonneg_left (avg_mono fun ω => ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (sqFun_trans_le hl _ ω) ((hG ω).trans (le_maxFun G ω))
  simp only [hpt]
  rw [avg_add, avg_add, avg_const_mul, node]
  linarith

/-- The energy of the two halves of the tree. -/
theorem energy_succ {m n : ℕ} (lam : ℕ → ℂ) (f : Cube m → Cube (n + 1) → ℝ) (b : Cube m → ℝ) :
    energy lam f b = energy lam (fun ω i => f ω (Fin.cons true i))
        (fun ω => b ω + ∑ i, f ω (Fin.cons false i)) +
      energy lam (fun ω i => f ω (Fin.cons false i))
        (fun ω => b ω - ∑ i, f ω (Fin.cons true i)) := by
  have h1 : ∀ η i, b η + kOp (f η) (Fin.cons true i) =
      b η + ∑ i, f η (Fin.cons false i) + kOp (fun j => f η (Fin.cons true j)) i := fun η i => by
    rw [kOp_cons_true, add_comm (kOp _ _), ← add_assoc]
  have h2 : ∀ η i, b η + kOp (f η) (Fin.cons false i) =
      b η - ∑ i, f η (Fin.cons true i) + kOp (fun j => f η (Fin.cons false j)) i := fun η i => by
    rw [kOp_cons_false, ← add_sub_assoc, sub_add_eq_add_sub]
  unfold energy
  rw [← avg_add]
  simp only [sum_cube_succ, h1, h2]

set_option maxHeartbeats 2000000 in
/-- The energy is bounded by the sum of the contributions of all nodes; at each level the masses
of the nodes add up to the total mass. -/
theorem energy_le {m : ℕ} {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1) {G : Cube m → ℝ} :
    ∀ {n : ℕ} (f : Cube m → Cube n → ℝ) (_ : ∀ ω i, 0 ≤ f ω i) (b : Cube m → ℝ)
      (_ : ∀ ω, |b ω| + ∑ i, f ω i ≤ G ω),
      ∃ u v : (s : ℕ) → Cube s → Cube m → ℝ, (∀ s I ω, 0 ≤ u s I ω) ∧ (∀ s I ω, 0 ≤ v s I ω) ∧
        (∀ s < n, ∀ ω, ∑ I, (u s I ω + v s I ω) = ∑ i, f ω i) ∧
        energy lam f b ≤ avg (fun ω => (∑ i, f ω i) * ‖rtrans lam b ω‖ ^ 2) +
          ∑ s ∈ range n, ∑ I, node lam G (u s I) (v s I)
  | 0, f, _, b, _ => by
    refine ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl,
      fun s hs => absurd hs (Nat.not_lt_zero s), le_of_eq ?_⟩
    simp only [energy, kOp, add_zero, range_zero, sum_empty, sum_mul]
  | n + 1, f, hf, b, hG => by
    set uu : Cube m → ℝ := fun ω => ∑ i, f ω (Fin.cons false i) with huu
    set vv : Cube m → ℝ := fun ω => ∑ i, f ω (Fin.cons true i) with hvv
    have huu0 : ∀ ω, 0 ≤ uu ω := fun ω => sum_nonneg fun i _ => hf ω _
    have hvv0 : ∀ ω, 0 ≤ vv ω := fun ω => sum_nonneg fun i _ => hf ω _
    have htot : ∀ ω, ∑ i, f ω i = vv ω + uu ω := fun ω => sum_cube_succ _
    have hGb : ∀ ω, |b ω| + (vv ω + uu ω) ≤ G ω := fun ω => by rw [← htot]; exact hG ω
    obtain ⟨u₀, v₀, hu₀, hv₀, hs₀, he₀⟩ := energy_le hl (G := G) (fun ω i => f ω (Fin.cons false i))
      (fun ω i => hf ω _) (fun ω => b ω - vv ω) (fun ω => by
        have := abs_sub (b ω) (vv ω)
        rw [abs_of_nonneg (hvv0 ω)] at this
        have h := hGb ω
        change |b ω - vv ω| + uu ω ≤ G ω
        linarith)
    obtain ⟨u₁, v₁, hu₁, hv₁, hs₁, he₁⟩ := energy_le hl (G := G) (fun ω i => f ω (Fin.cons true i))
      (fun ω i => hf ω _) (fun ω => b ω + uu ω) (fun ω => by
        have := abs_add_le (b ω) (uu ω)
        rw [abs_of_nonneg (huu0 ω)] at this
        have h := hGb ω
        change |b ω + uu ω| + vv ω ≤ G ω
        linarith)
    refine ⟨fun s => match s with
        | 0 => fun _ => uu
        | s + 1 => fun I => if I 0 then u₁ s (Fin.tail I) else u₀ s (Fin.tail I),
      fun s => match s with
        | 0 => fun _ => vv
        | s + 1 => fun I => if I 0 then v₁ s (Fin.tail I) else v₀ s (Fin.tail I),
      ?_, ?_, ?_, ?_⟩
    · rintro (_ | s) I ω
      · exact huu0 ω
      · change 0 ≤ (if I 0 then u₁ s (Fin.tail I) else u₀ s (Fin.tail I)) ω
        split_ifs
        · exact hu₁ _ _ _
        · exact hu₀ _ _ _
    · rintro (_ | s) I ω
      · exact hvv0 ω
      · change 0 ≤ (if I 0 then v₁ s (Fin.tail I) else v₀ s (Fin.tail I)) ω
        split_ifs
        · exact hv₁ _ _ _
        · exact hv₀ _ _ _
    · rintro (_ | s) hs ω
      · rw [htot, Fintype.sum_unique, add_comm]
      · rw [htot, sum_cube_succ]
        simp only [Fin.cons_zero, Fin.tail_cons, ite_true, Bool.false_eq_true, ite_false]
        rw [hs₁ s (by omega) ω, hs₀ s (by omega) ω]
    · have hen := energy_succ lam f b
      have hst := energy_step (G := G) hl (b := b) (u := uu) (v := vv) (fun ω => by
        have := hGb ω; linarith [huu0 ω, hvv0 ω])
      rw [avg_add] at hst
      have e1 : avg (fun ω => (∑ i, f ω i) * ‖rtrans lam b ω‖ ^ 2) =
          avg (fun ω => (uu ω + vv ω) * ‖rtrans lam b ω‖ ^ 2) := by
        congr 1; funext ω; rw [htot, add_comm]
      rw [hen, e1, sum_range_succ', Fintype.sum_unique]
      simp only [sum_cube_succ, Fin.cons_zero, Fin.tail_cons, ite_true, Bool.false_eq_true, ite_false,
        sum_add_distrib]
      have he₀' : energy lam (fun ω i => f ω (Fin.cons false i)) (fun ω => b ω - vv ω) ≤
          avg (fun ω => uu ω * ‖rtrans lam (fun ω => b ω - vv ω) ω‖ ^ 2) +
          ∑ s ∈ range n, ∑ I, node lam G (u₀ s I) (v₀ s I) := he₀
      have he₁' : energy lam (fun ω i => f ω (Fin.cons true i)) (fun ω => b ω + uu ω) ≤
          avg (fun ω => vv ω * ‖rtrans lam (fun ω => b ω + uu ω) ω‖ ^ 2) +
          ∑ s ∈ range n, ∑ I, node lam G (u₁ s I) (v₁ s I) := he₁
      linarith

/-- The constant gained at each level. -/
noncomputable def bLevel : ℝ := 9 / 2 + 18 * Real.sqrt 2 * cS * (1 + cU)

section level
variable {ι : Type*} [Fintype ι]

theorem eNorm_le_sum (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j) : eNorm x ≤ ∑ j, x j := by
  unfold eNorm
  rw [Real.sqrt_le_iff]
  refine ⟨sum_nonneg fun j _ => hx j, ?_⟩
  rw [sq, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => hx i) (mem_univ j)) (hx j)

/-- A real family as a function with values in a complex Euclidean space. -/
noncomputable def vec {m : ℕ} (x : ι → Cube m → ℝ) (ω : Cube m) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun j => (x j ω : ℂ)

theorem norm_vec {m : ℕ} (x : ι → Cube m → ℝ) (ω : Cube m) : ‖vec x ω‖ = eNorm fun j => x j ω := by
  rw [EuclideanSpace.norm_eq, eNorm]
  simp [vec]

omit [Fintype ι] in
theorem trans_vec {m : ℕ} (lam : ℕ → ℂ) (x : ι → Cube m → ℝ) (ω : Cube m) (j : ι) :
    trans lam (vec x) ω j = rtrans lam (x j) ω :=
  (trans_map (EuclideanSpace.proj (𝕜 := ℂ) j).toLinearMap lam (vec x) ω).symm

theorem norm_trans_vec {m : ℕ} (lam : ℕ → ℂ) (x : ι → Cube m → ℝ) (ω : Cube m) :
    ‖trans lam (vec x) ω‖ = eNorm fun j => ‖rtrans lam (x j) ω‖ := by
  rw [EuclideanSpace.norm_eq, eNorm]
  simp only [trans_vec]

theorem sqFun_vec {m : ℕ} (x : ι → Cube m → ℝ) (ω : Cube m) :
    sqFun (vec x) ω = eNorm fun j => sqFun (fun η => (x j η : ℂ)) ω := by
  have h : ∀ k j, condAvg k (vec x) ω j = condAvg k (fun η => (x j η : ℂ)) ω := fun k j =>
    (condAvg_map ((EuclideanSpace.proj (𝕜 := ℂ) j).toLinearMap.restrictScalars ℝ) k (vec x) ω).symm
  have e : ∀ j, sqFun (fun η => (x j η : ℂ)) ω ^ 2 = ‖condAvg 0 (fun η => (x j η : ℂ)) ω‖ ^ 2 +
      ∑ k ∈ range m, ‖condAvg (k + 1) (fun η => (x j η : ℂ)) ω -
        condAvg k (fun η => (x j η : ℂ)) ω‖ ^ 2 := fun j => Real.sq_sqrt (by positivity)
  rw [eNorm]
  simp only [e]
  rw [sqFun, sum_add_distrib, sum_comm, EuclideanSpace.norm_sq_eq]
  simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, h]

set_option maxHeartbeats 2000000 in
/-- The contribution of one level of the tree. -/
theorem level_le {m : ℕ} {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1) {G : Cube m → ℝ}
    (u v : ι → Cube m → ℝ) (hu : ∀ I ω, 0 ≤ u I ω) (hv : ∀ I ω, 0 ≤ v I ω)
    (hG : ∀ ω, ∑ I, (u I ω + v I ω) ≤ G ω) :
    ∑ I, node lam G (u I) (v I) ≤ bLevel * avg fun ω => G ω ^ 3 := by
  set x : ι × Bool → Cube m → ℝ := fun J => if J.2 then v J.1 else u J.1 with hx
  have hx0 : ∀ J ω, 0 ≤ x J ω := by
    rintro ⟨I, b⟩ ω; cases b
    · exact hu I ω
    · exact hv I ω
  have sumJ : ∀ g : ι × Bool → ℝ, ∑ J, g J = ∑ I, (g (I, true) + g (I, false)) := fun g => by
    rw [Fintype.sum_prod_type]; exact sum_congr rfl fun I _ => Fintype.sum_bool _
  have hsum : ∀ ω, ∑ J, x J ω ≤ G ω := fun ω => by
    rw [sumJ]
    refine le_trans (le_of_eq (sum_congr rfl fun I _ => ?_)) (hG ω)
    simp only [hx, ite_true, Bool.false_eq_true, ite_false]; ring
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω => (sum_nonneg fun J _ => hx0 J ω).trans (hsum ω)
  have hGs0 : ∀ ω, 0 ≤ maxFun G ω := fun ω => (hG0 ω).trans (le_maxFun G ω)
  set Q := avg fun ω => G ω ^ 3 with hQ
  have hlc : ∀ k, ‖conj (lam k)‖ ≤ 1 := fun k => by rw [RCLike.norm_conj]; exact hl k
  -- the basic bounds in `L³`
  have hF : avg (fun ω => ‖vec x ω‖ ^ 3) ≤ Q := avg_mono fun ω => by
    rw [norm_vec]
    exact pow_le_pow_left₀ (eNorm_nonneg _) ((eNorm_le_sum _ fun J => hx0 J ω).trans (hsum ω)) 3
  have hT : ∀ mu : ℕ → ℂ, (∀ k, ‖mu k‖ ≤ 1) → avg (fun ω => ‖trans mu (vec x) ω‖ ^ 3) ≤ cU ^ 3 * Q :=
    fun mu h => (trans_L3 h (vec x)).trans
      (mul_le_mul_of_nonneg_left hF (pow_nonneg cU_pos.le 3))
  have hS : avg (fun ω => sqFun (vec x) ω ^ 3) ≤ cS ^ 3 * Q := (sqFun_L3 (vec x)).trans
      (mul_le_mul_of_nonneg_left hF (pow_nonneg cS_pos.le 3))
  have hGs : avg (fun ω => maxFun G ω ^ 3) ≤ (3 / 2) ^ 3 * Q := by
    refine (doob_three G hG0).trans (le_of_eq ?_); norm_num [hQ]
  set M : Cube m → ℝ := fun ω => eNorm fun J => maxFun (fun η => x J η) ω with hM
  set M' : Cube m → ℝ := fun ω =>
    eNorm fun J => maxFun (fun η => ‖rtrans (fun k => conj (lam k)) (x J) η‖) ω with hM'
  have hM3 : avg (fun ω => M ω ^ 3) ≤ 3 ^ 3 * Q := by
    have h := maxFun_L3 (fun ω J => x J ω) fun ω J => hx0 J ω
    have h' : avg (fun ω => eNorm (fun J => x J ω) ^ 3) ≤ Q := by simpa only [norm_vec] using hF
    calc avg (fun ω => M ω ^ 3) ≤ 27 * avg (fun ω => eNorm (fun J => x J ω) ^ 3) := h
      _ ≤ 27 * Q := by linarith
      _ = 3 ^ 3 * Q := by norm_num
  have hM3' : avg (fun ω => M' ω ^ 3) ≤ (3 * cU) ^ 3 * Q := by
    have h := maxFun_L3 (fun ω J => ‖rtrans (fun k => conj (lam k)) (x J) ω‖)
      fun ω J => norm_nonneg _
    have h' := hT _ hlc
    simp only [norm_trans_vec] at h'
    calc avg (fun ω => M' ω ^ 3)
        ≤ 27 * avg (fun ω => eNorm (fun J => ‖rtrans (fun k => conj (lam k)) (x J) ω‖) ^ 3) := h
      _ ≤ 27 * (cU ^ 3 * Q) := by linarith
      _ = (3 * cU) ^ 3 * Q := by ring
  -- the quadratic terms
  have h1 : ∑ I, avg (fun ω => u I ω * ‖rtrans lam (v I) ω‖ ^ 2 + v I ω * ‖rtrans lam (u I) ω‖ ^ 2) ≤
      9 / 2 * Q := by
    have ht := avg_mul_three_le hG0 (fun ω => norm_nonneg (trans lam (vec x) ω))
      (fun ω => norm_nonneg (trans lam (vec x) ω)) one_pos cU_pos cU_pos
      (by rw [one_pow, one_mul]) (hT lam hl) (hT lam hl)
    rw [show (1 : ℝ) * cU * cU = 9 / 2 by rw [one_mul, ← sq, cU_sq]] at ht
    rw [← avg_sum]
    refine (avg_mono fun ω => ?_).trans ht
    have e : ‖trans lam (vec x) ω‖ * ‖trans lam (vec x) ω‖ = ∑ I,
        (‖rtrans lam (v I) ω‖ ^ 2 + ‖rtrans lam (u I) ω‖ ^ 2) := by
      rw [← sq, norm_trans_vec, eNorm_sq, sumJ]
      simp only [hx, ite_true, Bool.false_eq_true, ite_false]
    rw [mul_assoc, e, mul_sum]
    refine sum_le_sum fun I _ => ?_
    have hI : u I ω + v I ω ≤ G ω :=
      (single_le_sum (fun i _ => add_nonneg (hu i ω) (hv i ω)) (mem_univ I)).trans (hG ω)
    have a := mul_le_mul_of_nonneg_right (by linarith [hv I ω] : u I ω ≤ G ω)
      (sq_nonneg ‖rtrans lam (v I) ω‖)
    have b := mul_le_mul_of_nonneg_right (by linarith [hu I ω] : v I ω ≤ G ω)
      (sq_nonneg ‖rtrans lam (u I) ω‖)
    rw [mul_add]
    exact add_le_add a b
  -- the cross terms
  have h2 : ∑ I, avg (fun ω => sqFun (cfun lam (u I) (v I)) ω * maxFun G ω) ≤
      9 / 2 * cS * (1 + cU) * Q := by
    have t1 := avg_mul_three_le hGs0 (fun ω => eNorm_nonneg _ : ∀ ω, 0 ≤ M ω)
      (sqFun_nonneg (vec x)) (by norm_num) (by norm_num) cS_pos hGs hM3 hS
    have t2 := avg_mul_three_le hGs0 (fun ω => eNorm_nonneg _ : ∀ ω, 0 ≤ M' ω)
      (sqFun_nonneg (vec x)) (by norm_num) (by linarith [cU_pos]) cS_pos hGs hM3' hS
    have t3 : avg (fun ω => maxFun G ω * (M ω + M' ω) * sqFun (vec x) ω) ≤
        9 / 2 * cS * (1 + cU) * Q := by
      have e : (fun ω => maxFun G ω * (M ω + M' ω) * sqFun (vec x) ω) = fun ω =>
          maxFun G ω * M ω * sqFun (vec x) ω + maxFun G ω * M' ω * sqFun (vec x) ω := by
        funext ω; ring
      rw [e, avg_add]
      linarith
    rw [← avg_sum]
    refine (avg_mono fun ω => ?_).trans t3
    set A : ι × Bool → ℝ := fun J => maxFun (fun η => x J η) ω +
      maxFun (fun η => ‖rtrans (fun k => conj (lam k)) (x J) η‖) ω with hA
    set Y : ι × Bool → ℝ := fun J =>
      if J.2 then sqFun (fun η => (u J.1 η : ℂ)) ω else sqFun (fun η => (v J.1 η : ℂ)) ω with hY
    have hp : ∀ I, sqFun (cfun lam (u I) (v I)) ω ≤ A (I, true) * Y (I, true) +
        A (I, false) * Y (I, false) := by
      intro I
      have h := sqFun_para_le hlc (fun η => (u I η : ℂ)) (fun η => (v I η : ℂ)) ω
      have nu : (fun η => ‖(u I η : ℂ)‖) = u I := funext fun η => by
        rw [Complex.norm_real, Real.norm_of_nonneg (hu I η)]
      have nv : (fun η => ‖(v I η : ℂ)‖) = v I := funext fun η => by
        rw [Complex.norm_real, Real.norm_of_nonneg (hv I η)]
      rw [nu, nv] at h
      simp only [hA, hY, hx, ite_true, Bool.false_eq_true, ite_false]
      rw [add_comm]
      exact h
    have hYn : eNorm Y = sqFun (vec x) ω := by
      rw [sqFun_vec, eNorm, eNorm, sumJ, sumJ]
      congr 1
      refine sum_congr rfl fun I _ => ?_
      simp only [hY, hx, ite_true, Bool.false_eq_true, ite_false]
      ring
    have hfin : ∑ I, sqFun (cfun lam (u I) (v I)) ω ≤ (M ω + M' ω) * sqFun (vec x) ω := by
      refine (sum_le_sum fun I _ => hp I).trans ?_
      rw [← sumJ fun J => A J * Y J, ← hYn]
      exact (sum_mul_le_eNorm A Y).trans
        (mul_le_mul_of_nonneg_right (eNorm_add_le _ _) (eNorm_nonneg _))
    rw [← sum_mul]
    calc _ ≤ (M ω + M' ω) * sqFun (vec x) ω * maxFun G ω :=
          mul_le_mul_of_nonneg_right hfin (hGs0 ω)
      _ = _ := by ring
  unfold node
  rw [sum_add_distrib, ← mul_sum, bLevel]
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * Real.sqrt 2 by positivity)
  linarith

end level

/-- **Cubic energy estimate.**  For `f ≥ 0`, `E ∑ᵢ fᵢ |U (K f)ᵢ|² ≤ n B E (∑ᵢ fᵢ)³`. -/
theorem cubic_energy {m n : ℕ} {lam : ℕ → ℂ} (hl : ∀ k, ‖lam k‖ ≤ 1) (f : Cube m → Cube n → ℝ)
    (hf : ∀ ω i, 0 ≤ f ω i) :
    avg (fun ω => ∑ i, f ω i * ‖rtrans lam (fun η => kOp (f η) i) ω‖ ^ 2) ≤
      n * bLevel * avg (fun ω => (∑ i, f ω i) ^ 3) := by
  obtain ⟨u, v, hu, hv, hs, he⟩ := energy_le (G := fun ω => ∑ i, f ω i) hl f hf (fun _ => 0)
    (fun ω => by rw [abs_zero, zero_add])
  have h0 : ∀ ω, rtrans lam (fun _ : Cube m => (0 : ℝ)) ω = 0 := fun ω => by
    have := rtrans_sub lam (fun _ : Cube m => (0 : ℝ)) (fun _ => 0) ω
    simpa using this
  simp only [energy, zero_add, h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, avg_const] at he
  refine he.trans ?_
  calc ∑ s ∈ range n, ∑ I, node lam (fun ω => ∑ i, f ω i) (u s I) (v s I)
      ≤ ∑ _s ∈ range n, bLevel * avg (fun ω => (∑ i, f ω i) ^ 3) :=
        sum_le_sum fun s hs' => level_le hl (u s) (v s) (hu s) (hv s) fun ω =>
          (hs s (mem_range.1 hs') ω).le
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

end HilbertUmdAllExponents.Dyadic
