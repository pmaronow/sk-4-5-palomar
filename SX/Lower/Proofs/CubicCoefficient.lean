module
public import SX.Lower.Statements.Cubic

namespace SKSharp.Lower.Proofs

open MeasureTheory Filter Set SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.MarkedNames Heat.Sites Cavity Heat.CompactRow Heat.Placement LowerFork
open SKSharp.Sides SKSharp.Scalar
open scoped Classical

private lemma small_pow_aux {d A : ℕ} {x : ℝ} (h : Small d A x) (k : ℕ) :
    Small d (k * A) (x ^ k) := by
  induction k with
  | zero => simpa using Small.unit d
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul h

private lemma small_two_pow_aux (d A y : ℕ) (h : y ≤ A * (d + 1) ^ 2) :
    Small d A ((2:ℝ) ^ y) := by
  refine ⟨by positivity, ?_⟩
  exact pow_le_pow_right₀ (by norm_num) h

private lemma small_mono_aux {d A B : ℕ} {x : ℝ} (h : Small d A x) (hAB : A ≤ B) :
    Small d B x := by
  refine ⟨h.1, h.2.trans ?_⟩
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hAB)

private lemma exp_le_two_pow_aux (x : ℝ) :
    ∃ m : ℕ, Real.exp x ≤ (2:ℝ) ^ m := by
  refine ⟨2 * ⌈x⌉₊, ?_⟩
  have h1 : Real.exp x ≤ Real.exp ((⌈x⌉₊ : ℕ) : ℝ) := Real.exp_le_exp.mpr (Nat.le_ceil x)
  have h2 : Real.exp (((⌈x⌉₊ : ℕ) : ℝ) * 1) = Real.exp 1 ^ ⌈x⌉₊ := Real.exp_nat_mul 1 _
  rw [mul_one] at h2
  have h3 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have h4 : Real.exp 1 ^ ⌈x⌉₊ ≤ (4:ℝ) ^ ⌈x⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le h3 _
  have h5 : (4:ℝ) ^ ⌈x⌉₊ = (2:ℝ) ^ (2 * ⌈x⌉₊) := by
    rw [pow_mul]; norm_num
  rw [h2] at h1
  exact h1.trans (h4.trans h5.le)

private lemma numeric_small_aux (m : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ A0 : ℕ, ∀ j : ℕ, Small j A0
      ((65536 * 6 * ((19 * (j + 1) : ℕ) : ℝ) * ((1 + 19 * (j + 1) : ℕ) : ℝ) ^ 6) +
        ((1 + 19 * (j + 1) : ℕ) : ℝ) ^ 6 *
          (4841 * (B / 2 * ((18 * (j + 1) : ℕ) : ℝ) ^ 4 *
            (2:ℝ) ^ (m * (2 * (18 * (j + 1)) + 2))))) := by
  refine ⟨1000000 + (⌈B⌉₊ + 38 * m), fun j => ?_⟩
  have hK : Small j 19 ((19 * (j + 1) : ℕ) : ℝ) := Small.of_nat le_rfl
  have hW : Small j 20 ((1 + 19 * (j + 1) : ℕ) : ℝ) := Small.of_nat (by omega)
  have hW6 := small_pow_aux hW 6
  have hc1 := Small.fixed (x := (65536 * 6 : ℝ)) j (by norm_num)
  have hN : Small j 18 ((18 * (j + 1) : ℕ) : ℝ) := Small.of_nat le_rfl
  have hN4 := small_pow_aux hN 4
  have hB2 := Small.fixed (x := B / 2) j (by linarith)
  have hE : Small j (38 * m) ((2:ℝ) ^ (m * (2 * (18 * (j + 1)) + 2))) := by
    apply small_two_pow_aux
    have h : 2 * (18 * (j + 1)) + 2 ≤ 38 * (j + 1) ^ 2 := by
      nlinarith [Nat.zero_le j, Nat.zero_le (j * j)]
    calc m * (2 * (18 * (j + 1)) + 2) ≤ m * (38 * (j + 1) ^ 2) := Nat.mul_le_mul_left m h
      _ = 38 * m * (j + 1) ^ 2 := by ring
  have hc2 := Small.fixed (x := (4841:ℝ)) j (by norm_num)
  have hS := (hB2.mul hN4).mul hE
  have hsum := ((hc1.mul hK).mul hW6).add (hW6.mul (hc2.mul hS))
  refine small_mono_aux hsum ?_
  have e1 : ⌈(65536 * 6 : ℝ)⌉₊ ≤ 400000 := Nat.ceil_le.mpr (by norm_num)
  have e2 : ⌈(4841 : ℝ)⌉₊ ≤ 5000 := Nat.ceil_le.mpr (by norm_num)
  have e3 : ⌈B / 2⌉₊ ≤ ⌈B⌉₊ := Nat.ceil_mono (by linarith)
  omega

private lemma scal_le_aux (β B : ℝ) (m N : ℕ) (hβ : 0 ≤ β ^ 2) (hB : β ^ 2 ≤ B)
    (hm : Real.exp B ≤ (2:ℝ) ^ m) :
    scalarMovingSlopeCap β N N ≤ B / 2 * (N:ℝ) ^ 4 * (2:ℝ) ^ (m * (2 * N + 2)) := by
  have hE0 : 0 ≤ Real.exp (β ^ 2) := (Real.exp_pos _).le
  have hE : Real.exp (β ^ 2) ≤ (2:ℝ) ^ m := (Real.exp_le_exp.mpr hB).trans hm
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : Real.exp (β ^ 2) ^ N ≤ ((2:ℝ) ^ m) ^ N := pow_le_pow_left₀ hE0 hE N
  have h2 : (N:ℝ) * Real.exp (β ^ 2) ^ N * Real.exp (β ^ 2)
      ≤ (N:ℝ) * ((2:ℝ) ^ m) ^ N * (2:ℝ) ^ m :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 hN0) hE hE0 (by positivity)
  have h3 : ((N:ℝ) * Real.exp (β ^ 2) ^ N * Real.exp (β ^ 2)) ^ 2
      ≤ ((N:ℝ) * ((2:ℝ) ^ m) ^ N * (2:ℝ) ^ m) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have h4 : (N:ℝ) ^ 2 * ((N:ℝ) * Real.exp (β ^ 2) ^ N * Real.exp (β ^ 2)) ^ 2
      ≤ (N:ℝ) ^ 2 * ((N:ℝ) * ((2:ℝ) ^ m) ^ N * (2:ℝ) ^ m) ^ 2 :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : β ^ 2 / 2 * ((N:ℝ) ^ 2 * ((N:ℝ) * Real.exp (β ^ 2) ^ N * Real.exp (β ^ 2)) ^ 2)
      ≤ B / 2 * ((N:ℝ) ^ 2 * ((N:ℝ) * ((2:ℝ) ^ m) ^ N * (2:ℝ) ^ m) ^ 2) :=
    mul_le_mul (by linarith) h4 (by positivity) (by linarith)
  have h6 : (N:ℝ) ^ 2 * ((N:ℝ) * ((2:ℝ) ^ m) ^ N * (2:ℝ) ^ m) ^ 2
      = (N:ℝ) ^ 4 * (2:ℝ) ^ (m * (2 * N + 2)) := by
    rw [pow_mul (2:ℝ) m (2 * N + 2)]
    ring
  unfold scalarMovingSlopeCap scalarTreeSlopeCap
  calc _ ≤ _ := h5
    _ = B / 2 * (N:ℝ) ^ 4 * (2:ℝ) ^ (m * (2 * N + 2)) := by rw [h6]; ring

private lemma final_ineq_aux {cb c3 L Kr Kb Wr Wb scal Sb δ ε : ℝ}
    (hcb : 0 ≤ cb) (hc3 : 0 ≤ c3) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hKr0 : 0 ≤ Kr) (hKb : Kr ≤ Kb) (hWr0 : 0 ≤ Wr) (hWb : Wr ≤ Wb)
    (hscal0 : 0 ≤ scal) (hscal : scal ≤ Sb) (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε) :
    cb * (L * (Kr * ε) * Wr) + Wr * (c3 * (scal * δ))
      ≤ ε * (cb * L * Kb * Wb + Wb * (c3 * Sb)) := by
  have h1 : L * (Kr * ε) * Wr ≤ L * (Kb * ε) * Wb := by
    have a1 : Kr * ε ≤ Kb * ε := mul_le_mul_of_nonneg_right hKb hε
    have a2 : L * (Kr * ε) ≤ L * (Kb * ε) := mul_le_mul_of_nonneg_left a1 hL
    exact mul_le_mul a2 hWb hWr0 (mul_nonneg hL (mul_nonneg (hKr0.trans hKb) hε))
  have h2 : cb * (L * (Kr * ε) * Wr) ≤ cb * (L * (Kb * ε) * Wb) :=
    mul_le_mul_of_nonneg_left h1 hcb
  have h3 : scal * δ ≤ Sb * ε := mul_le_mul hscal hδ hδ0 (hscal0.trans hscal)
  have h4 : c3 * (scal * δ) ≤ c3 * (Sb * ε) := mul_le_mul_of_nonneg_left h3 hc3
  have h5 : Wr * (c3 * (scal * δ)) ≤ Wb * (c3 * (Sb * ε)) :=
    mul_le_mul hWb h4 (mul_nonneg hc3 (mul_nonneg hscal0 hδ0)) (hWr0.trans hWb)
  calc cb * (L * (Kr * ε) * Wr) + Wr * (c3 * (scal * δ))
      ≤ cb * (L * (Kb * ε) * Wb) + Wb * (c3 * (Sb * ε)) := add_le_add h2 h5
    _ = ε * (cb * L * Kb * Wb + Wb * (c3 * Sb)) := by ring

public theorem CubicCoefficient : SKSharp.Low.CubicCoefficientStatement := by
  unfold SKSharp.Low.CubicCoefficientStatement
  intro hN P D
  obtain ⟨m, hm⟩ := exp_le_two_pow_aux (P.β ^ 2)
  obtain ⟨A0, hA0⟩ := numeric_small_aux m (P.β ^ 2) (sq_nonneg _)
  refine ⟨D + A0, ?_⟩
  intro X Z _ μ f j Y A hA S R hR

  have hs0 : 0 < X.D.s := X.D.floorRange.1
  have hs1 : X.D.s ≤ 1 := by linarith [X.D.floorRange.2]
  have : IsFiniteMeasure (freeMeasure X.D) := ⟨by
    unfold freeMeasure
    rw [parisiFreeMeasure_univ]
    exact ENNReal.ofReal_lt_top⟩
  have hmass : (freeMeasure X.D).real univ = 1 - X.D.s := by
    rw [measureReal_def, freeMeasure, parisiFreeMeasure_univ,
      ENNReal.toReal_ofReal (by linarith)]

  have hbw : X.cubicWeights.Bounded 1 (1 - X.D.s) := by
    have hb := CompactWeights.ofFree_bounded X.D.s (freeMeasure X.D)
    have hc : ‖X.D.s‖ + (freeMeasure X.D).real univ = 1 := by
      rw [Real.norm_of_nonneg hs0.le, hmass]; ring
    rw [hc, hmass] at hb
    exact hb

  have hn2 : 2 ≤ X.n := X.hn
  have hXN : X.D.N = X.n := X.hN
  have hm1 : 0 < X.n - 1 := by omega
  have hNe : X.D.N = X.n - 1 + 1 := by omega
  have hsc : X.Q.scalarRate = SKUpper.scalarSpeed X.D :=
    (hN.1 X.D (X.n - 1) hm1 hNe X.ht X.hc X.mass).2.2.2.2.2.2.2.1
  have hnD : 2 ≤ X.D.N := by omega
  have hsb : SKUpper.scalarSpeed X.D ∈ Icc (X.D.β ^ 2 / 2) (X.D.β ^ 2) :=
    SKSharp.speedBounds X.D hnD
  have hr0 : 0 ≤ X.Q.scalarRate := by
    rw [hsc]
    exact le_trans (by positivity) hsb.1
  have hr1 : X.Q.scalarRate ≤ P.β ^ 2 := by
    rw [hsc, ← X.hβ]
    exact hsb.2
  have hβsq : (Real.sqrt X.Q.scalarRate) ^ 2 = X.Q.scalarRate := Real.sq_sqrt hr0
  have hβle : (Real.sqrt X.Q.scalarRate) ^ 2 ≤ P.β ^ 2 := by
    rw [hβsq]; exact hr1

  have he : 0 ≤ Y.e := measureReal_nonneg.trans (Y.occupy 0)
  have hε : 0 ≤ Sides.price j D * Y.e := mul_nonneg (price_pos j D).le he

  unfold SKSharp.Low.CubicStamp.change
  intro x hx σ u v hsu hsv

  have hPiv : S.p ∈ S.tree.forkNodes := history_pivot
  have hxm : S.p ∈ insert 0 S.tree.forkNodes := Finset.mem_insert_of_mem hPiv
  have hp_old : u S.p = S.Ξ x S.p := S.motion.rootPanelAt_old x σ hxm hx

  obtain ⟨hL, hRg, hC⟩ := S.move x hx
  have hLeft : ∀ q, |X.cubicWeights.left (Function.update u S.p (Y.t x) q) - X.cubicWeights.left (u q)|
      ≤ Sides.price j D * Y.e := by
    intro q
    by_cases hq : q = S.p
    · subst hq
      rw [Function.update_self, hp_old, abs_sub_comm]
      exact hL
    · rw [Function.update_of_ne hq, sub_self, abs_zero]
      exact hε
  have hRight : ∀ q, |X.cubicWeights.right (Function.update u S.p (Y.t x) q) - X.cubicWeights.right (u q)|
      ≤ Sides.price j D * Y.e := by
    intro q
    by_cases hq : q = S.p
    · subst hq
      rw [Function.update_self, hp_old, abs_sub_comm]
      exact hRg
    · rw [Function.update_of_ne hq, sub_self, abs_zero]
      exact hε
  have hδ : |((X.Q.levelClock (Y.t x) : ℝ)) - (X.Q.levelClock (u S.p) : ℝ)|
      ≤ Sides.price j D * Y.e := by
    rw [hp_old]
    exact hC

  have hTnd : (S.tree.windowForks univ).Nodup := by
    rw [comb_clocks, Multiset.add_comm, Multiset.cons_add, zero_add]
    exact S.panel.unique
  have hRnd := route_unique_clocks S.panel.fresh hR hTnd
  have hmem : S.p ∈ R.tree.forkNodes := (route_has_slot hR S.p).mpr (Or.inr history_pivot)
  have hP : R.tree.windowForks {S.p} = S.p ::ₘ 0 := unique_slot hRnd hmem
  have hNames := S.panel.route_labels hR

  have hbound := panel_coeff_change X.Q X.D.profile.val X.cubicWeights hbw hε
    (none, false) (none, true) (by simp) A hR S.p hP hNames u (Y.t x) hsu.2 hsv.2 hLeft hRight
  dsimp only at hbound
  have hcb : cumulantBound A = 65536 := by
    simp only [cumulantBound, hA]; norm_num
  have hc3 : cumulantMoveCap A.card = 4841 := by
    rw [hA]; norm_num [cumulantMoveCap]
  rw [hcb, hc3] at hbound

  have hTsize : S.tree.size = 3 * S.bs.length + 3 := comb_size ..
  have hRsize := (route_size hR).1
  have hYk : Y.k ≤ j + 1 := Y.size
  have hlen : S.slots.length = 6 := S.arity
  have hbl : S.bs.length = Y.k := S.length
  have hKn : 1 + (S.tree.size + 2 * S.slots.length) ≤ 19 * (j + 1) := by omega
  have hRn : R.tree.size ≤ 18 * (j + 1) := by omega
  have hKb : 1 + ((S.tree.size + 2 * S.slots.length : ℕ) : ℝ) ≤ ((19 * (j + 1) : ℕ) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hKn
    push_cast at h ⊢
    linarith
  have hWr : (1 + (1 + ((S.tree.size + 2 * S.slots.length : ℕ) : ℝ)) * 1) ^ S.slots.length
      ≤ ((1 + 19 * (j + 1) : ℕ) : ℝ) ^ 6 := by
    have h1 : 1 + (1 + ((S.tree.size + 2 * S.slots.length : ℕ) : ℝ)) * 1
        ≤ ((1 + 19 * (j + 1) : ℕ) : ℝ) := by
      push_cast at hKb ⊢
      linarith
    have he6 : (1 + (1 + ((S.tree.size + 2 * S.slots.length : ℕ) : ℝ)) * 1) ^ S.slots.length
        = (1 + (1 + ((S.tree.size + 2 * S.slots.length : ℕ) : ℝ)) * 1) ^ 6 := by
      rw [hlen]
    rw [he6]
    exact pow_le_pow_left₀ (by positivity) h1 6
  have hscal : scalarMovingSlopeCap (Real.sqrt X.Q.scalarRate) R.tree.size R.tree.size
      ≤ P.β ^ 2 / 2 * ((18 * (j + 1) : ℕ) : ℝ) ^ 4 * (2:ℝ) ^ (m * (2 * (18 * (j + 1)) + 2)) :=
    (scalarMovingSlopeCap_mono _ hRn hRn).trans
      (scal_le_aux _ (P.β ^ 2) m _ (sq_nonneg _) hβle hm)
  have hL6 : ((S.slots.length : ℕ) : ℝ) = 6 := by
    rw [hlen]; norm_num

  have hG := (hA0 j).2
  refine le_trans hbound (le_trans
    (final_ineq_aux (by norm_num) (by norm_num) (by positivity) hε
      (by positivity) hKb (by positivity) hWr
      (scalarMovingSlopeCap_nonneg _ _ _) hscal (by positivity) hδ) ?_)
  rw [hL6]
  refine le_trans (mul_le_mul_of_nonneg_left hG hε) (le_of_eq ?_)
  have hpp : Sides.price j D * Sides.price j A0 = Sides.price j (D + A0) := by
    unfold Sides.price
    rw [← pow_add]
    congr 1
    ring
  calc Sides.price j D * Y.e * Sides.price j A0
      = (Sides.price j D * Sides.price j A0) * Y.e := by ring
    _ = Sides.price j (D + A0) * Y.e := by rw [hpp]

end SKSharp.Lower.Proofs
