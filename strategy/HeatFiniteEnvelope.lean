module
public import HeatGridSupported
public import HeatJointEndpoint
public import RowBound

@[expose] public section

open Set Multiset MeasureTheory
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon QuantitativePaper SpinGlass.Targets Signed

namespace Cascade

variable {S I X : Type} [Fintype S] [Fintype I] [Nonempty S] (d : Cascade S I X)

omit [Nonempty S] in
theorem value_nonneg (hobs : ∀ x σ, 0 ≤ d.observation x σ) (h : ℕ) (u : ℝ) (A : Tree X h) (H : FiniteStateField S) :
    0 ≤ d.value h u A H := by
  induction h generalizing u H with
  | zero =>
    rw [d.value_zero]
    refine Finset.sum_nonneg (fun σ _ => mul_nonneg (Real.exp_nonneg _) ?_)
    exact Multiset.prod_nonneg (by
      intro p hp
      obtain ⟨x,_,rfl⟩ := mem_map.mp hp
      exact hobs x σ)
  | succ h ih =>
    rw [d.value_succ]
    unfold node
    apply mul_nonneg (Real.exp_nonneg _)
    apply Multiset.prod_nonneg
    intro p hp
    obtain ⟨T,_,rfl⟩ := mem_map.mp hp
    unfold average
    exact integral_nonneg (fun _ => ih _ T _)

theorem abs_jointMoment_root (L : Finset X) (F : Assignment S L → ℝ) (h : ℕ) (A : Tree X h)
    (hocc : ∀ x ∈ L, (Signed.labels h A).count x=1) (hobs : d.observation = fun _ _ => 1)
    {C : ℝ} (hF : ∀ a, |F a| ≤ C) :
    |d.jointMoment L F (h+1) (d.mass h) (A ::ₘ 0) 0| ≤ C*d.rootNormalizer h := by
  have hp (a : Assignment S L) :
      0 ≤ (d.observe (indicatorObs d.observation L a)).value (h+1) (d.mass h) (A ::ₘ 0) 0 := by
    apply value_nonneg
    intro x σ
    by_cases hx : x∈L
    · simp only [observe,indicatorObs,dite_eq_left hx,Cascade.stateIndicator]
      split <;> norm_num
    · simp [observe,indicatorObs,hx,hobs]
  have h1 : d.jointMoment L (fun _ => 1) (h+1) (d.mass h) (A ::ₘ 0) 0 = d.rootNormalizer h := by
    apply d.jointMoment_const_one L _ _ _
    · simp only [Signed.labels,cons_bind,zero_bind,add_zero]
      exact hocc
    · intro x
      rw [hobs]
    · omega
  rw [← h1]
  unfold Cascade.jointMoment
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a _ => ?_))
  rw [abs_mul,abs_of_nonneg (hp a),one_mul]
  exact mul_le_mul_of_nonneg_right (hF a) (hp a)

end Cascade

namespace SKRow.Schedule

open MarkedNames Cavity

variable {n k : ℕ} (P : Schedule n k) {O : Type} [Fintype O]

theorem level_range (j : ℕ) : P.level j ∈ Icc (0:ℝ) 1 := by
  cases j with
  | zero => simp [level]
  | succ j => exact ⟨P.scheme.q_nonneg (Nat.sub_le _ _),P.scheme.q_le_one (Nat.sub_le _ _)⟩

theorem clock_range {q : ℝ} (h : q ∈ Icc (0:ℝ) 1) : P.clock q ∈ Icc (0:ℝ) 1 :=
  ⟨P.clock_zero ▸ P.clock_mono h.1,P.clock_one ▸ P.clock_mono h.2⟩

theorem alpha_nonneg : 0 ≤ P.alpha := mul_nonneg (Nat.cast_nonneg _) P.bondVariance_nonneg

omit [Fintype O] in
theorem restPair_bounded (hn : 0 < n) (hα : P.alpha ≠ 0) (t : P.MarkTree O) (i : ℕ)
    (z : Name O → Configuration n) : |P.restPair t i z| ≤ P.scalarRate := by
  unfold restPair
  dsimp only
  split_ifs with hz
  · simpa only [abs_zero] using P.scalarRate_nonneg
  · let r := overlap n (z (mark i false)) (z (mark i true))
    let q := P.level (P.markHeight t i)
    have hr := abs_le.mp (abs_overlap_le_one hn (z (mark i false)) (z (mark i true)))
    change -1 ≤ r ∧ r ≤ 1 at hr
    have hq := P.level_range (P.markHeight t i)
    have hp := P.clock_range hq
    have hA := P.alpha_nonneg
    have hC := P.fieldRate_nonneg
    have hD := P.scalarRate_nonneg
    change |(P.alpha/2)*(r-P.effectiveCenter q)| ≤ P.scalarRate
    have hscale : (P.alpha/2)*(r-P.effectiveCenter q) =
        (P.alpha*r+P.fieldRate*q-P.scalarRate*P.clock q)/2 := by
      unfold effectiveCenter
      field_simp [hα]
      ring
    have hra₁ : -P.alpha ≤ P.alpha*r := by simpa only [mul_neg,mul_one] using mul_le_mul_of_nonneg_left hr.1 hA
    have hra₂ : P.alpha*r ≤ P.alpha := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr.2 hA
    have hqc₁ : 0 ≤ P.fieldRate*q := mul_nonneg hC hq.1
    have hqc₂ : P.fieldRate*q ≤ P.fieldRate := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hq.2 hC
    have hpd₁ : 0 ≤ P.scalarRate*P.clock q := mul_nonneg hD hp.1
    have hpd₂ : P.scalarRate*P.clock q ≤ P.scalarRate := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp.2 hD
    rw [hscale,abs_le]
    constructor <;> linarith [show P.scalarRate = P.fieldRate+P.alpha from rfl]

omit [Fintype O] in
theorem abs_lastPart (L : (O → Bool) → ℝ) (b : Bool) (U : Cavity.Labels) (z : Name O → Bool)
    {C : ℝ} (hC : 1 ≤ C) (hL : ∀ w, |L w| ≤ C) : |lastPart L b U z| ≤ C := by
  have hspin (x : Bool) : |Paper.spinSign x|=1 := by cases x <;> norm_num [Paper.spinSign]
  unfold lastPart lastPair
  rw [abs_mul,Finset.abs_prod]
  simp_rw [abs_mul,hspin,one_mul]
  rw [Finset.prod_const_one,mul_one]
  cases b
  · simpa using hC
  · simpa using hL (fun x => z (.inl x))

abbrev normalizer (ζ : ℝ) : ℝ :=
  (P.actualCascade (X := Name O) (fun _ _ => 1) ζ).rootNormalizer P.rootIndex

theorem abs_W_envelope (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    {C G : ℝ} (hC : 0 ≤ C) (hG : 1 ≤ G) (hF : ∀ w, |F w| ≤ C) (hL : ∀ w, |L w| ≤ G)
    (hn : 0 < n) (hα : P.alpha ≠ 0) (b : Bool) {A U : Cavity.Labels} {t : P.MarkTree O}
    (ht : valid P.rootIndex A t) (ζ : ℝ) :
    |P.W F L b A U t ζ| ≤ (C*G*P.scalarRate^A.card)*P.normalizer (O := O) ζ := by
  unfold W
  rw [P.jointValue_eq_jointMoment]
  apply Cascade.abs_jointMoment_root _ _ _ _ _ (fun x hx => count_valid ht hx) rfl
  intro a
  unfold markedJointTest markedJointTestOn restPart
  rw [abs_mul,abs_mul,Finset.abs_prod]
  have hP : (∏ i ∈ A, |P.restPair t i (fun x => restConfiguration (readAssignment a x))|) ≤ P.scalarRate^A.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => P.restPair_bounded hn hα t i _)
  calc
    _ ≤ (C*P.scalarRate^A.card)*G := by
      apply mul_le_mul _ (abs_lastPart L b U _ hG hL) (abs_nonneg _) (mul_nonneg hC (pow_nonneg P.scalarRate_nonneg _))
      exact mul_le_mul (hF _) hP (Finset.prod_nonneg fun _ _ => abs_nonneg _) hC
    _ = _ := by ring

theorem W_one_partition (t : P.MarkTree O) (ht : valid P.rootIndex ∅ t) (ζ : ℝ) :
    P.W (fun _ => 1) (fun _ => 1) false ∅ ∅ t ζ = P.normalizer (O := O) ζ := by
  unfold W
  rw [P.jointValue_eq_jointMoment]
  have he : P.markedJointTest (fun _ => 1) (fun _ => 1) false ∅ ∅ t = fun _ => 1 := by
    funext a
    simp [markedJointTestOn,restPart,lastPart]
  rw [he]
  apply Cascade.jointMoment_const_one _ _ _ _
  · intro x hx
    rw [P.root_labels]
    exact count_valid ht hx
  · intro x
    rfl
  · intro h
    change P.depth=0 at h
    change k+3=0 at h
    omega

theorem abs_scalarMoment_bound (L : (O → Bool) → ℝ) {C : ℝ} (hC : 1 ≤ C) (hL : ∀ w, |L w| ≤ C) (b : Bool)
    {A U : Cavity.Labels} {t : P.MarkTree O} (ht : valid P.rootIndex A t) :
    |P.scalarMoment L t b U| ≤ C := by
  rw [P.scalarMoment_eq L ht,abs_div,abs_of_pos (P.scalarZ_pos (O := O)),div_le_iff₀ (P.scalarZ_pos (O := O))]
  unfold scalarRoot
  have h := Cascade.abs_jointMoment_root (P.scalarCascade (fun _ _ => 1)) (active A)
    (fun a => lastPart L b U (readAssignment a)) P.rootIndex t
    (fun x hx => count_valid ht hx) rfl (fun a => abs_lastPart L b U (readAssignment a) hC hL)
  exact h

theorem abs_scalarMoment_false (L : (O → Bool) → ℝ)
    {A U : Cavity.Labels} {t : P.MarkTree O} (ht : valid P.rootIndex A t) :
    |P.scalarMoment L t false U| ≤ 1 :=
  P.abs_scalarMoment_bound (fun _ => 1) le_rfl (fun _ => by simp) false ht

end SKRow.Schedule
end
end SKSharp.Heat
