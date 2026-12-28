module
public import SX.Lower.Statements.Off

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal

noncomputable section
open SKSharp.Low SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.MarkedNames SKSharp.Heat.Placement
open SKSharp.Thermal

section Algebra
variable {ι : Type} [DecidableEq ι]

private def subst (A B : Finset ι) (v : ι → ℝ) : ι → ℝ :=
  fun a => if a ∈ A then (if a ∈ B then 1 else 0) else v a

private def coef (f : (ι → ℝ) → ℝ) (A C : Finset ι) (v : ι → ℝ) : ℝ :=
  ∑ B ∈ C.powerset, (-1:ℝ)^(C.card - B.card) * f (subst A B v)

private def Affine (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ v a c, f (Function.update v a c) =
    f (Function.update v a 0) + c * (f (Function.update v a 1) - f (Function.update v a 0))

private theorem subst_insert_out (A B : Finset ι) (a : ι) (v : ι → ℝ)
    (ha : a ∉ A) (hB : a ∉ B) :
    subst (insert a A) B v = subst A B (Function.update v a 0) := by
  funext b
  by_cases hb : b = a
  · subst hb; simp [subst, ha, hB]
  · simp [subst, hb]

private theorem subst_insert_in (A B : Finset ι) (a : ι) (v : ι → ℝ)
    (ha : a ∉ A) :
    subst (insert a A) (insert a B) v = subst A B (Function.update v a 1) := by
  funext b
  by_cases hb : b = a
  · subst hb; simp [subst, ha]
  · simp [subst, hb]

private theorem coef_insert_out (f : (ι → ℝ) → ℝ) (A C : Finset ι) (a : ι)
    (v : ι → ℝ) (ha : a ∉ A) (hC : C ⊆ A) :
    coef f (insert a A) C v = coef f A C (Function.update v a 0) := by
  unfold coef
  apply Finset.sum_congr rfl
  intro B hB
  rw [subst_insert_out A B a v ha (fun h => ha (hC (Finset.mem_powerset.mp hB h)))]

private theorem coef_insert_in (f : (ι → ℝ) → ℝ) (A C : Finset ι) (a : ι)
    (v : ι → ℝ) (ha : a ∉ A) (hC : C ⊆ A) :
    coef f (insert a A) (insert a C) v =
      coef f A C (Function.update v a 1) - coef f A C (Function.update v a 0) := by
  have haC : a ∉ C := fun h => ha (hC h)
  unfold coef
  rw [Finset.sum_powerset_insert haC, Finset.card_insert_of_notMem haC, ← Finset.sum_sub_distrib,
    add_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B hB
  have hBC : B ⊆ C := Finset.mem_powerset.mp hB
  have haB : a ∉ B := fun h => haC (hBC h)
  have hcard : B.card ≤ C.card := Finset.card_le_card hBC
  rw [Finset.card_insert_of_notMem haB, subst_insert_in A B a v ha,
    subst_insert_out A B a v ha haB, show C.card + 1 - B.card = (C.card - B.card) + 1 by omega,
    show C.card + 1 - (B.card + 1) = C.card - B.card by omega, pow_succ]
  ring

private theorem expand (f : (ι → ℝ) → ℝ) (hf : Affine f) (A : Finset ι) :
    ∀ v, f v = ∑ C ∈ A.powerset, coef f A C v * ∏ a ∈ C, v a := by
  induction A using Finset.induction_on with
  | empty =>
    intro v
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty, mul_one, coef,
      Finset.card_empty, Nat.sub_self, pow_zero, one_mul]
    have hs : subst (∅ : Finset ι) ∅ v = v := by
      funext b
      unfold subst
      simp
    rw [hs]
  | insert a A ha ih =>
    intro v
    have h1 := hf v a (v a)
    rw [Function.update_eq_self] at h1
    have hp (C : Finset ι) (hC : C ∈ A.powerset) (c : ℝ) :
        ∏ b ∈ C, Function.update v a c b = ∏ b ∈ C, v b := by
      apply Finset.prod_congr rfl
      intro b hb
      have : b ≠ a := fun h => ha (Finset.mem_powerset.mp hC (h ▸ hb))
      rw [Function.update_of_ne this]
    have e0 : ∑ C ∈ A.powerset, coef f A C (Function.update v a 0) *
          ∏ b ∈ C, Function.update v a 0 b =
        ∑ C ∈ A.powerset, coef f (insert a A) C v * ∏ b ∈ C, v b := by
      apply Finset.sum_congr rfl
      intro C hC
      rw [hp C hC 0, coef_insert_out f A C a v ha (Finset.mem_powerset.mp hC)]
    have e1 : ∑ C ∈ A.powerset, coef f A C (Function.update v a 1) *
          ∏ b ∈ C, Function.update v a 1 b =
        ∑ C ∈ A.powerset, coef f A C (Function.update v a 1) * ∏ b ∈ C, v b := by
      apply Finset.sum_congr rfl
      intro C hC
      rw [hp C hC 1]
    have e2 : ∑ C ∈ A.powerset, coef f (insert a A) (insert a C) v * ∏ b ∈ insert a C, v b =
        ∑ C ∈ A.powerset, v a * ((coef f A C (Function.update v a 1) -
          coef f (insert a A) C v) * ∏ b ∈ C, v b) := by
      apply Finset.sum_congr rfl
      intro C hC
      rw [coef_insert_in f A C a v ha (Finset.mem_powerset.mp hC),
        Finset.prod_insert (fun h => ha (Finset.mem_powerset.mp hC h)),
        coef_insert_out f A C a v ha (Finset.mem_powerset.mp hC)]
      ring
    have e3 : ∑ C ∈ A.powerset, coef f A C (Function.update v a 0) *
          ∏ b ∈ C, Function.update v a 0 b =
        ∑ C ∈ A.powerset, coef f (insert a A) C v * ∏ b ∈ C, v b := e0
    rw [h1, ih (Function.update v a 0), ih (Function.update v a 1), e3, e1,
      Finset.sum_powerset_insert ha, e2, ← Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro C _
    ring

private theorem coef_congr (f : (ι → ℝ) → ℝ) (A C : Finset ι) (v v' : ι → ℝ)
    (h : ∀ b, b ∉ A → v b = v' b) : coef f A C v = coef f A C v' := by
  unfold coef
  apply Finset.sum_congr rfl
  intro B _
  congr 2
  funext b
  unfold subst
  by_cases hb : b ∈ A
  · simp only [hb, ite_true]
  · simp only [hb, ite_false]
    exact h b hb

end Algebra

private theorem offPoly_affine {P : Parameters} (X : Sample P) :
    ∀ (t : History.Word) (x : ℝ), Affine (X.offPoly t x)
  | [], _ => fun _ a _ => a.elim0
  | e :: t, x => by
    intro v a c
    induction a using Fin.lastCases with
    | last =>
      simp only [Sample.offPoly, Function.update_self]
      have h (c' : ℝ) : (fun b : Fin t.length => Function.update v (Fin.last t.length) c' b.castSucc) =
          fun b => v b.castSucc := by
        funext b
        rw [Function.update_of_ne (Fin.castSucc_lt_last b).ne]
      rw [h c, h 0, h 1]
      ring
    | cast b =>
      simp only [Sample.offPoly]
      have h (c' : ℝ) : (fun a : Fin t.length => Function.update v b.castSucc c' a.castSucc) =
          Function.update (fun a => v a.castSucc) b c' := by
        funext a
        by_cases hab : a = b
        · subst hab; simp
        · rw [Function.update_of_ne hab, Function.update_of_ne (fun h => hab (Fin.castSucc_inj.mp h))]
      have hl (c' : ℝ) : Function.update v b.castSucc c' (Fin.last t.length) = v (Fin.last t.length) :=
        Function.update_of_ne (Fin.castSucc_lt_last b).ne' _ _
      rw [h c, h 0, h 1, hl c, hl 0, hl 1, offPoly_affine X t x (fun a => v a.castSucc) b c]
      ring

private theorem test_eq_offPoly {P : Parameters} (X : Sample P) :
    ∀ (t : History.Word) (x : ℝ) (w : JointName t.length → Configuration X.D.N),
      X.test t x w = X.offPoly t x (fun a => X.charge t a x w)
  | [], _, _ => rfl
  | e :: t, x, w => by
    simp only [Sample.test, Sample.offPoly, Sample.extend]
    rw [test_eq_offPoly X t x (Sample.prev w)]
    congr 2
    · congr 1
      funext a
      simp only [Sample.charge, Sample.prev, Sample.past, Sample.offsets, Sample.widths,
        Fin.snoc_castSucc]
      rfl
    · simp only [Sample.charge, Sample.past, Sample.offsets, Sample.widths, Fin.snoc_last,
        Sample.mark]

section Trees
variable {Y : Type}

private theorem branchAt_forkNodes (r : ClockLevel) (y : Y) (t : CompactTree Y) (q : ClockLevel) :
    q ∈ (CompactTree.branchAt r y t).forkNodes ↔ q = r ∨ q ∈ t.forkNodes := by
  simp [CompactTree.branchAt, CompactTree.twig, CompactTree.forkNodes, CompactTree.forestForkNodes]

private theorem ae_ne_of_null {μ : Measure ClockLevel} {q : ClockLevel} (hq : μ {q} = 0) :
    ∀ᵐ r ∂μ, r ≠ q := by
  rw [ae_iff]
  simpa using hq

mutual
  private theorem choose_noFork (w : CompactWeights) (q : ClockLevel) (hq : w.free {q} = 0)
      (y : Y) (lower : ClockLevel) (t : CompactTree Y) (ht : q ∉ t.forkNodes)
      (f : CompactTree Y → ℝ) (hf : ∀ u, q ∉ u.forkNodes → f u = 0) :
      CompactTree.choose w y lower t f = 0 := by
    cases t with
    | leaf M =>
      rw [CompactTree.choose, hf (.leaf (y ::ₘ M)) (by simp [CompactTree.forkNodes])]
      have hz : (∫ r in Ioc lower 1, f (CompactTree.branchAt r y (.leaf M)) ∂w.free) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_of_ae (ae_ne_of_null hq)] with r hr
        apply hf
        rw [branchAt_forkNodes]
        simp [CompactTree.forkNodes, Ne.symm hr]
      rw [hz, sub_zero]
    | fork r cs =>
      have hrq : q ≠ r := fun h => ht (by simp [CompactTree.forkNodes, h])
      have hcs : q ∉ CompactTree.forestForkNodes cs := fun h => ht (by simp [CompactTree.forkNodes, h])
      rw [CompactTree.choose, chooseForest_noFork w q hq y r cs hcs _ (fun ds hd => hf _ (by
        simp [CompactTree.forkNodes, hrq, hd]))]
      have hz₁ : f (.fork r (.cons (.twig y) cs)) = 0 := hf _ (by
        simp [CompactTree.forkNodes, CompactTree.forestForkNodes, CompactTree.twig, hrq, hcs])
      have hz₂ : (∫ z in Ioo lower r, f (CompactTree.branchAt z y (.fork r cs)) ∂w.free) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_of_ae (ae_ne_of_null hq)] with z hz
        apply hf
        rw [branchAt_forkNodes]
        rintro (h | h)
        · exact hz h.symm
        · exact ht h
      rw [hz₁, hz₂, mul_zero, add_zero, sub_zero]
  termination_by structural t

  private theorem chooseForest_noFork (w : CompactWeights) (q : ClockLevel) (hq : w.free {q} = 0)
      (y : Y) (lower : ClockLevel) (cs : CompactForest Y) (ht : q ∉ CompactTree.forestForkNodes cs)
      (f : CompactForest Y → ℝ) (hf : ∀ ds, q ∉ CompactTree.forestForkNodes ds → f ds = 0) :
      CompactTree.chooseChildren w y lower cs f = 0 := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      have h1 : q ∉ t.forkNodes := fun h => ht (by simp [CompactTree.forestForkNodes, h])
      have h2 : q ∉ CompactTree.forestForkNodes ts :=
        fun h => ht (by simp [CompactTree.forestForkNodes, h])
      rw [CompactTree.chooseChildren, choose_noFork w q hq y lower t h1 (fun u => f (.cons u ts))
          (fun u hu => hf _ (by simp [CompactTree.forestForkNodes, hu, h2])),
        chooseForest_noFork w q hq y lower ts h2 (fun us => f (.cons t us))
          (fun us hu => hf _ (by simp [CompactTree.forestForkNodes, hu, h1])), zero_add]
  termination_by structural cs
end

private theorem run_noFork (w : CompactWeights) (q : ClockLevel) (hq : w.free {q} = 0)
    (lower : ClockLevel) (xs : List Y) (T : CompactTree Y) (hT : q ∉ T.forkNodes)
    (f : CompactTree Y → ℝ) (hf : ∀ u, q ∉ u.forkNodes → f u = 0) :
    T.run w lower xs f = 0 := by
  induction xs generalizing T with
  | nil => exact hf T hT
  | cons y xs ih =>
    rw [CompactTree.run]
    exact choose_noFork w q hq y lower T hT _ (fun u hu => ih u hu)

mutual
  private theorem sharedLevel_ne_of (a b : Y) (q : ClockLevel) (hq1 : q ≠ 1) (t : CompactTree Y)
      (ht : q ∉ t.forkNodes) : t.sharedLevel a b ≠ q := by
    cases t with
    | leaf M => exact fun h => hq1 h.symm
    | fork r cs =>
      have hrq : r ≠ q := fun h => ht (by simp [CompactTree.forkNodes, h])
      have hcs : q ∉ CompactTree.forestForkNodes cs := fun h => ht (by simp [CompactTree.forkNodes, h])
      exact sharedLevelForest_ne_of a b q hq1 r hrq cs hcs
  termination_by structural t

  private theorem sharedLevelForest_ne_of (a b : Y) (q : ClockLevel) (hq1 : q ≠ 1) (r : ClockLevel)
      (hr : r ≠ q) (cs : CompactForest Y) (ht : q ∉ CompactTree.forestForkNodes cs) :
      CompactTree.sharedLevelForest a b r cs ≠ q := by
    cases cs with
    | nil => exact hr
    | cons t ts =>
      have h1 : q ∉ t.forkNodes := fun h => ht (by simp [CompactTree.forestForkNodes, h])
      have h2 : q ∉ CompactTree.forestForkNodes ts :=
        fun h => ht (by simp [CompactTree.forestForkNodes, h])
      unfold CompactTree.sharedLevelForest
      split_ifs
      · exact sharedLevel_ne_of a b q hq1 t h1
      · exact sharedLevelForest_ne_of a b q hq1 r hr ts h2
  termination_by structural cs
end

private theorem comb_trim (a b : Y) (keep : Y → Prop) (ha : keep a) (hb : keep b) (r : ClockLevel) :
    ∀ (B : Observations Y), (∀ z ∈ B, (keep z.2.1 ↔ keep z.2.2)) →
      (combTree a b r B).trimKeep keep = some (combTree a b r (B.filter (fun z => keep z.2.1)))
  | [], _ => by
    simp [comb_empty, Scalar.scalarPairTree, CompactTree.trimKeep, CompactForest.trimKeep,
      CompactTree.twig, ha, hb]
  | (q, c, d) :: B, hB => by
    have ih := comb_trim a b keep ha hb r B (fun z hz => hB z (List.mem_cons_of_mem _ hz))
    have hcd := hB (q, c, d) List.mem_cons_self
    by_cases hc : keep c
    · have hd : keep d := hcd.mp hc
      simp [hc, hd, comb_cons, CompactTree.trimKeep, CompactForest.trimKeep,
        CompactTree.twig, ih]
    · have hd : ¬ keep d := fun h => hc (hcd.mpr h)
      simp [hc, hd, comb_cons, CompactTree.trimKeep, CompactForest.trimKeep,
        CompactTree.twig, ih]

end Trees

section Terms
open CompactShape
variable {P : Parameters} (X : Sample P) (s : History.Word) (i j : ℕ) (x : ℝ) (e : Bool)

private def keepSet (R : Finset (OffIndex s)) : Finset (OffName s) :=
  (active (O := JointName (row s).length) ({i,j} : Cavity.Labels)).filter
    (fun n => ∀ b ∈ R, n ≠ .inl (some b, false) ∧ n ≠ .inl (some b, true))

private def flu (V : OffTree s) (w : OffName s → Configuration X.D.N) : ℝ :=
  ∏ m ∈ ({i,j} : Cavity.Labels), markedFluctuation X.D m V w

private def tst (g : (OffName s → Configuration X.D.N) → ℝ) (M : Finset (OffName s))
    (V : OffTree s) (z : Assignment (Configuration X.D.N) M) : ℝ :=
  g (readAssignment z) * flu X s i j V (readAssignment z)

private def hit (A : Finset (OffIndex s)) (V : OffTree s) : ℝ :=
  if X.offHits s x i j V = A then 1 else 0

private def clip (M : Finset (OffName s)) (g : (OffName s → Configuration X.D.N) → ℝ)
    (W : AnisotropicDisorderBrownianSample X.D.N → ℝ) (V : OffTree s) : ℝ :=
  clippedAnchorNamed (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s (.inl (offL s)) V M
    (tst X s i j g M V) W

private def term (A : Finset (OffIndex s)) (M : Finset (OffName s))
    (g : (OffName s → Configuration X.D.N) → ℝ)
    (W : AnisotropicDisorderBrownianSample X.D.N → ℝ) (V : OffTree s) : ℝ :=
  clockGateProduct (hardClockGate (X.offEnd s e x)) (offGates _ i j) V *
    (scalarFactor X.Q X.D.profile.val (pair (offL s) (offR s)) {i,j} V *
      (hit X s i j x A V * clip X s i j M g W V))

private theorem mf_bound (m : ℕ) (V : OffTree s) (w : OffName s → Configuration X.D.N) :
    ‖markedFluctuation X.D m V w‖ ≤ 2 := by
  unfold markedFluctuation
  split_ifs
  · simp
  · exact centeredDrawOverlap_bound X.D _ (w (mark m false), w (mark m true))

private theorem flu_bound (V : OffTree s) (w : OffName s → Configuration X.D.N) :
    ‖flu X s i j V w‖ ≤ 2 ^ ({i,j} : Cavity.Labels).card := by
  unfold flu
  rw [norm_prod]
  calc ∏ m ∈ ({i,j} : Cavity.Labels), ‖markedFluctuation X.D m V w‖
      ≤ ∏ _m ∈ ({i,j} : Cavity.Labels), (2:ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun m _ => mf_bound X s m V w)
    _ = _ := Finset.prod_const _

private theorem mf_cont (m : ℕ) (T : CompactShape (OffName s)) (w : OffName s → Configuration X.D.N) :
    Continuous (fun q : clocks T => markedFluctuation X.D m (CompactShape.realize T q) w) := by
  have hp : Continuous (expectedSelfOverlap X.D) :=
    continuous_vectorMeanOverlap X.D.profile.val X.D.β (oldTime X.D) X.D.s (oldTimeBound X.D)
  simp only [markedFluctuation, shareLeaf_realize]
  by_cases hs : coincide (mark m false) (mark m true) T
  · simp only [hs, ↓reduceIte]
    exact continuous_const
  · simp only [hs, ↓reduceIte]
    exact continuous_const.sub (hp.comp (continuous_sharedLevel (mark m false) (mark m true) T))

private theorem flu_cont (T : CompactShape (OffName s)) (w : OffName s → Configuration X.D.N) :
    Continuous (fun q : clocks T => flu X s i j (CompactShape.realize T q) w) :=
  continuous_finsetProd _ (fun m _ => mf_cont X s m T w)

private theorem tst_bound (g : (OffName s → Configuration X.D.N) → ℝ) (M : Finset (OffName s))
    (V : OffTree s) (z : Assignment (Configuration X.D.N) M) :
    ‖tst X s i j g M V z‖ ≤
      (∑ z' : Assignment (Configuration X.D.N) M, ‖g (readAssignment z')‖) *
        2 ^ ({i,j} : Cavity.Labels).card := by
  unfold tst
  rw [norm_mul]
  exact mul_le_mul
    (Finset.single_le_sum (f := fun z' => ‖g (readAssignment z')‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ z))
    (flu_bound X s i j V _) (norm_nonneg _)
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _))

private theorem clip_adm (M : Finset (OffName s)) (g : (OffName s → Configuration X.D.N) → ℝ)
    (W : AnisotropicDisorderBrownianSample X.D.N → ℝ) (hW : Measurable W) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ ω, ‖W ω‖ ≤ K) : Admissible (clip X s i j M g W) := by
  constructor
  · intro t
    let _ := clockBorel t
    have hc : Continuous (fun q : clocks t =>
        clippedAnchorNamed (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s (.inl (offL s))
          (CompactShape.realize t q) M (tst X s i j g M (CompactShape.realize t q)) W) :=
      clippedAnchorNamed_cont (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s
        (.inl (offL s)) t M (fun q z => tst X s i j g M (CompactShape.realize t q) z)
        (fun z => continuous_const.mul (flu_cont X s i j t _)) W hW hK
    exact hc.measurable
  · have hC : 0 ≤ (∑ z' : Assignment (Configuration X.D.N) M, ‖g (readAssignment z')‖) *
        2 ^ ({i,j} : Cavity.Labels).card :=
      mul_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (pow_nonneg zero_le_two _)
    have hb (V : OffTree s) := clippedAnchorNamed_bound (trialCompleted X.D X.ht.1)
      X.D.profile.val X.D.s (.inl (offL s)) V M (tst X s i j g M V) W hC hK0
      (tst_bound X s i j g M V) hK
    exact ⟨_, mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC hK0), hb⟩

private theorem split_meas (m : ℕ) (T : CompactShape (OffName s)) (c : ClockLevel) :
    MeasurableSet {q : clocks T | c = offSplit (CompactShape.realize T q) m} := by
  let _ := clockBorel T
  have h := (continuous_sharedLevel (markLeft (O := JointName (row s).length) m)
    (markRight m) T).measurable (measurableSet_singleton c)
  convert h using 1
  ext q
  simp [offSplit, eq_comm]

private theorem hit_prod (A : Finset (OffIndex s)) (V : OffTree s) :
    hit X s i j x A V = ∏ a : OffIndex s,
      (if (a ∈ A ↔ (X.offOld s x a = offSplit V i ∨ X.offOld s x a = offSplit V j))
        then (1:ℝ) else 0) := by
  have hmem (a : OffIndex s) : a ∈ X.offHits s x i j V ↔
      (X.offOld s x a = offSplit V i ∨ X.offOld s x a = offSplit V j) := by
    simp [Sample.offHits]
  unfold hit
  by_cases h : X.offHits s x i j V = A
  · rw [ite_eq_left h]
    symm
    apply Finset.prod_eq_one
    intro a _
    have hc : (a ∈ A ↔ (X.offOld s x a = offSplit V i ∨ X.offOld s x a = offSplit V j)) := by
      rw [← hmem, h]
    simp only [hc, ite_true]
  · rw [ite_eq_right h]
    symm
    obtain ⟨a, ha⟩ : ∃ a, ¬ (a ∈ A ↔ a ∈ X.offHits s x i j V) := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact h (Finset.ext fun a => (hc a).symm)
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    have hc : ¬ (a ∈ A ↔ (X.offOld s x a = offSplit V i ∨ X.offOld s x a = offSplit V j)) := by
      rwa [← hmem]
    simp only [hc, ite_false]

private theorem hit_adm (A : Finset (OffIndex s)) : Admissible (hit X s i j x A) := by
  constructor
  · intro t
    simp only [hit_prod]
    apply Finset.measurable_prod
    intro a _
    apply Measurable.ite _ measurable_const measurable_const
    by_cases ha : a ∈ A
    · simp only [ha, true_iff]
      exact (split_meas s i t _).union (split_meas s j t _)
    · simp only [ha, false_iff, not_or]
      exact (split_meas s i t _).compl.inter (split_meas s j t _).compl
  · refine ⟨1, zero_le_one, fun V => ?_⟩
    unfold hit
    split_ifs <;> simp

private theorem term_adm (A : Finset (OffIndex s)) (M : Finset (OffName s))
    (g : (OffName s → Configuration X.D.N) → ℝ)
    (W : AnisotropicDisorderBrownianSample X.D.N → ℝ) (hW : Measurable W) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ ω, ‖W ω‖ ≤ K) : Admissible (term X s i j x e A M g W) :=
  pairClockGate_admissible (X.offEnd s e x) (offGates _ i j)
    ((scalar_admissible X.Q X.D.profile.val (pair (offL s) (offR s))
      (fun z => (pair_abs _ _ z).le) {i,j}).mul
      ((hit_adm X s i j x A).mul (clip_adm X s i j M g W hW hK0 hK)))

private theorem offHits_rearranged {T U : OffTree s} (h : Rearranged T U) (hn : T.labels.Nodup) :
    X.offHits s x i j T = X.offHits s x i j U := by
  unfold Sample.offHits offSplit
  simp only [h.level _ _ hn]

private theorem flu_rearranged {T U : OffTree s} (h : Rearranged T U) (hn : T.labels.Nodup) :
    flu X s i j T = flu X s i j U := by
  funext w
  unfold flu markedFluctuation
  simp only [h.share, h.level _ _ hn]

private theorem term_stable (A : Finset (OffIndex s)) (M : Finset (OffName s))
    (g : (OffName s → Configuration X.D.N) → ℝ)
    (W : AnisotropicDisorderBrownianSample X.D.N → ℝ) :
    Rearranged.Stable (term X s i j x e A M g W) := by
  intro T U h
  by_cases hn : T.labels.Nodup
  · have hc : scalarFactor X.Q X.D.profile.val (pair (offL s) (offR s)) {i,j} T =
        scalarFactor X.Q X.D.profile.val (pair (offL s) (offR s)) {i,j} U :=
      Cavity.cumulant_congr (fun b A _ => h.m_eq hn X.Q X.D.profile.val _ b A)
    have ht : tst X s i j g M T = tst X s i j g M U := by
      funext z
      unfold tst
      rw [flu_rearranged X s i j h hn]
    unfold term hit clip
    rw [Scalar.clockGateProduct_rearranged h hn, hc, offHits_rearranged X s i j x h hn, ht,
      clippedAnchorNamed_stable _ _ _ _ h M _ W]
  · have hU : ¬ U.labels.Nodup := h.labels ▸ hn
    simp only [term, clip, clippedAnchorNamed, hn, hU, ↓reduceIte, mul_zero]

private theorem term_ready (A : Finset (OffIndex s)) (M : Finset (OffName s))
    (g : (OffName s → Configuration X.D.N) → ℝ)
    (W : AnisotropicDisorderBrownianSample X.D.N → ℝ) (hW : Measurable W) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ ω, ‖W ω‖ ≤ K) : Deletion.Ready (term X s i j x e A M g W) := by
  have h := term_adm X s i j x e A M g W hW hK0 hK
  obtain ⟨B, hB, hBd⟩ := h.bdd
  exact ⟨term_stable X s i j x e A M g W, h.scalar_treeMeasurable,
    fun _ => ⟨B, hB, fun U _ => hBd U⟩⟩

private theorem mark_keep (R : Finset (OffIndex s)) (m : ℕ) (hm : m ∈ ({i,j} : Cavity.Labels))
    (b : Bool) : mark m b ∈ keepSet s i j R := by
  unfold keepSet
  rw [Finset.mem_filter]
  refine ⟨(active_mark _ m b).mpr hm, fun c _ => ⟨?_, ?_⟩⟩ <;> simp [mark]

private theorem offL_keep (R : Finset (OffIndex s)) : (Sum.inl (offL s) : OffName s) ∈ keepSet s i j R := by
  unfold keepSet
  rw [Finset.mem_filter]
  exact ⟨active_original _ _, fun c _ => ⟨by simp [offL], by simp [offL]⟩⟩

private theorem keepSet_sub (R : Finset (OffIndex s)) :
    keepSet s i j R ⊆ active (O := JointName (row s).length) ({i,j} : Cavity.Labels) :=
  Finset.filter_subset _ _

private theorem term_trim (A R : Finset (OffIndex s)) (g : (OffName s → Configuration X.D.N) → ℝ)
    (W : AnisotropicDisorderBrownianSample X.D.N → ℝ) (V J : OffTree s) (hV : V.orderedForks)
    (hL : V.labels = (active (O := JointName (row s).length) ({i,j} : Cavity.Labels)).val)
    (hJ : V.trimKeep (· ∈ keepSet s i j R) = some J) :
    term X s i j x e A (keepSet s i j R) g W V = term X s i j x e A (keepSet s i j R) g W J := by
  let keep : OffName s → Prop := (· ∈ keepSet s i j R)
  have hn : V.labels.Nodup := hL ▸ Finset.nodup _
  have hmem (n : OffName s) (h : n ∈ keepSet s i j R) : n ∈ V.labels := by
    rw [hL]; exact keepSet_sub s i j R h
  have hcnt (n : OffName s) (h : n ∈ keepSet s i j R) :
      @Multiset.count _ (fun a b => Classical.propDecidable (a = b)) n V.labels = 1 := by
    convert Multiset.count_eq_one_of_mem hn (hmem n h)
  have hVf : V.forward 0 := forward 0 V (Deletion.from_strict hV)
  have hfacts := CompactTree.trimKeep_facts keep 0 V hV J hJ
  have hJn : J.labels.Nodup := by
    rw [hfacts.labels]
    exact @Multiset.Nodup.filter _ keep (fun a => Classical.propDecidable (keep a)) _ hn
  have hJf : J.forward 0 := V.trimKeep_forward keep 0 hVf hJ
  have hLx : (Sum.inl (offL s) : OffName s) ∈ V.labels := hmem _ (offL_keep s i j R)
  have hJx : (Sum.inl (offL s) : OffName s) ∈ J.labels := by
    rw [hfacts.labels]
    exact (@Multiset.mem_filter _ keep (fun a => Classical.propDecidable (keep a)) _ _).mpr
      ⟨hLx, offL_keep s i j R⟩
  have geo (m : ℕ) (hm : m ∈ ({i,j} : Cavity.Labels)) :=
    CompactTree.trim_pair_geometry keep V J hV (mark_keep s i j R m hm false)
      (mark_keep s i j R m hm true) (hcnt _ (mark_keep s i j R m hm false))
      (hcnt _ (mark_keep s i j R m hm true)) hJ
  have hi : i ∈ ({i,j} : Cavity.Labels) := by simp
  have hj : j ∈ ({i,j} : Cavity.Labels) := by simp

  have hgate : clockGateProduct (hardClockGate (X.offEnd s e x)) (offGates _ i j) V =
      clockGateProduct (hardClockGate (X.offEnd s e x)) (offGates _ i j) J := by
    apply Scalar.clockGateProduct_trim hV hn keep hJ
    intro g hg
    simp only [offGates, pairClockGate, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨⟨hmem _ (mark_keep s i j R i hi false), hmem _ (mark_keep s i j R i hi true)⟩,
        mark_keep s i j R i hi false, mark_keep s i j R i hi true⟩
    · exact ⟨⟨hmem _ (mark_keep s i j R j hj false), hmem _ (mark_keep s i j R j hj true)⟩,
        mark_keep s i j R j hj false, mark_keep s i j R j hj true⟩

  have hscal : scalarFactor X.Q X.D.profile.val (pair (offL s) (offR s)) {i,j} V =
      scalarFactor X.Q X.D.profile.val (pair (offL s) (offR s)) {i,j} J := by
    apply Cavity.cumulant_congr
    intro l A' hA
    refine m_trim (Q := X.Q) (μ := X.D.profile.val) (L := pair (offL s) (offR s)) (T := V) (U := J)
      l A' hVf hn hmem hJ ?_
    intro z z' hz
    have hr : (Sum.inl (offR s) : OffName s) ∈ keepSet s i j R := by
      unfold keepSet
      rw [Finset.mem_filter]
      exact ⟨active_original _ _, fun c _ => ⟨by simp [offR], by simp [offR]⟩⟩
    simp only [SKRow.Schedule.lastPart, pair, hz _ (offL_keep s i j R), hz _ hr]
    congr 1
    apply Finset.prod_congr rfl
    intro m hm
    rw [SKRow.Schedule.lastPair, SKRow.Schedule.lastPair, hz _ (mark_keep s i j R m (hA hm) false),
      hz _ (mark_keep s i j R m (hA hm) true)]

  have hhits : X.offHits s x i j V = X.offHits s x i j J := by
    unfold Sample.offHits offSplit
    rw [(geo i hi).2, (geo j hj).2]

  have hflu : flu X s i j V = flu X s i j J := by
    funext w
    unfold flu
    apply Finset.prod_congr rfl
    intro m hm
    unfold markedFluctuation
    simp only [(geo m hm).1, (geo m hm).2]
  have htst : tst X s i j g (keepSet s i j R) V = tst X s i j g (keepSet s i j R) J := by
    funext z
    unfold tst
    rw [hflu]
  unfold term hit clip
  rw [hgate, hscal, hhits, htst,
    clippedAnchorNamed_eq _ _ _ _ V hVf _ _ _ hn hLx,
    clippedAnchorNamed_eq _ _ _ _ J hJf _ _ _ hJn hJx,
    CompactTree.anchoredNamed_onTrim _ _ _ _ V J hVf hn hLx _ _ _ keep (offL_keep s i j R)
      (fun z hz => hz) hJ]

end Terms

section BaseSec
variable {P : Parameters} (X : Sample P) (s : History.Word) (i j : ℕ) (x : ℝ) (e : Bool)

private theorem jointPast_fst' {k : ℕ} (u : Fin k → Level) :
    (jointPast u).map Prod.fst = List.ofFn u := by
  unfold jointPast
  rw [List.map_ofFn]
  rfl

private theorem mem_jointPast' {k : ℕ} (u : Fin k → Level)
    (z : Level × Name (JointName k) × Name (JointName k)) :
    z ∈ jointPast u ↔ ∃ b, z = (u b, Sum.inl (some b, false), Sum.inl (some b, true)) := by
  unfold jointPast
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨b, hb⟩; exact ⟨b, hb.symm⟩
  · rintro ⟨b, hb⟩; exact ⟨b, hb.symm⟩

private theorem pastList_nodup {k : ℕ} (u : Fin k → Level) :
    ((jointPast u).flatMap
      (fun z : Level × Name (JointName k) × Name (JointName k) => [z.2.1, z.2.2]) ++
      [Sum.inl ((none, false) : JointName k), Sum.inl ((none, true) : JointName k)]).Nodup := by
  refine List.nodup_append.mpr ⟨?_, by simp, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun z hz => ?_, ?_⟩
    · obtain ⟨b, rfl⟩ := (mem_jointPast' u z).mp hz
      simp
    · rw [jointPast, List.pairwise_ofFn]
      intro a b hab y hy hy'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy hy'
      rcases hy with rfl | rfl <;> rcases hy' with h | h <;> simp at h <;>
        exact absurd h (ne_of_lt hab)
  · intro y hy z hz
    obtain ⟨w, hw, hw'⟩ := List.mem_flatMap.mp hy
    obtain ⟨b, rfl⟩ := (mem_jointPast' u w).mp hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw' hz
    rcases hw' with rfl | rfl <;> rcases hz with rfl | rfl <;> simp

private theorem jointTree_labels' {k : ℕ} (y : JointTimes k) :
    (jointTree y).labels = (active (O := JointName k) ∅).val := by
  unfold jointTree
  rw [comb_labels]
  have hc : (↑((jointPast y.1).flatMap
        fun z : Level × Name (JointName k) × Name (JointName k) => [z.2.1, z.2.2]) :
        Multiset (Name (JointName k))) +
      (Sum.inl ((none, false) : JointName k) ::ₘ Sum.inl ((none, true) : JointName k) ::ₘ 0) =
      (((jointPast y.1).flatMap
        (fun z : Level × Name (JointName k) × Name (JointName k) => [z.2.1, z.2.2]) ++
        [Sum.inl ((none, false) : JointName k), Sum.inl ((none, true) : JointName k)] :
          List (Name (JointName k))) : Multiset (Name (JointName k))) := by
    rw [← Multiset.coe_add]
    rfl
  rw [hc]
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (pastList_nodup y.1)) (Finset.nodup _)).2 ?_
  intro n
  rw [Multiset.mem_coe, Finset.mem_val]
  constructor
  · intro _
    rcases n with o | ⟨m, b⟩
    · exact active_original _ o
    · exfalso
      rcases List.mem_append.mp ‹_› with h | h
      · obtain ⟨z, hz, hz'⟩ := List.mem_flatMap.mp h
        obtain ⟨b', rfl⟩ := (mem_jointPast' y.1 z).mp hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
        rcases hz' with h' | h' <;> cases h'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h <;> cases h
  · intro hn
    rcases n with ⟨o, b⟩ | ⟨m, b⟩
    · rcases o with _ | c
      · cases b <;> simp
      · apply List.mem_append_left
        apply List.mem_flatMap.mpr
        refine ⟨(y.1 c, Sum.inl (some c, false), Sum.inl (some c, true)),
          (mem_jointPast' y.1 _).mpr ⟨c, rfl⟩, ?_⟩
        cases b <;> simp
    · exfalso
      have := (active_mark (O := JointName k) ∅ m b).mp hn
      simp at this

private theorem inl_keep_iff (R : Finset (OffIndex s)) (b : OffIndex s) (t : Bool) :
    (Sum.inl (some b, t) : OffName s) ∈ keepSet s i j R ↔ b ∉ R := by
  unfold keepSet
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩ hb
    have := h b hb
    cases t
    · exact this.1 rfl
    · exact this.2 rfl
  · intro hb
    refine ⟨active_original _ _, fun c hc => ⟨?_, ?_⟩⟩
    · intro h
      exact hb ((Option.some.inj (congrArg Prod.fst (Sum.inl.inj h))) ▸ hc)
    · intro h
      exact hb ((Option.some.inj (congrArg Prod.fst (Sum.inl.inj h))) ▸ hc)

variable {X s x e}

private structure Base (X : Sample P) (s : History.Word) (x : ℝ) (e : Bool) : Prop where
  pw : (List.ofFn (X.past (row s) x) ++ [X.mark (row s) e x]).Pairwise (· < ·)
  mem : ∀ t ∈ List.ofFn (X.past (row s) x) ++ [X.mark (row s) e x], t ∈ Ioo (0:Level) 1

private theorem base_of (hC : X.Charts) (hs : s.length < X.d) (hx : x ∈ X.region) :
    Base X s x e := by
  have hd : depth (row s) ≤ X.d := by
    unfold depth row
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have h := hC.strict (row s) hd e x hx
  exact ⟨h.1, fun t ht => (h.2 t ht).1⟩

private theorem Base.mono (hB : Base X s x e) {a b : OffIndex s} (h : a < b) :
    X.past (row s) x a < X.past (row s) x b :=
  (List.pairwise_ofFn.mp (List.pairwise_append.mp hB.pw).1) h

private theorem Base.inj (hB : Base X s x e) {a b : OffIndex s}
    (h : X.past (row s) x a = X.past (row s) x b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (hB.mono hab).ne
  · exact hab
  · exact absurd h (hB.mono hab).ne'

private theorem Base.lt_top (hB : Base X s x e) (a : OffIndex s) :
    X.past (row s) x a < X.mark (row s) e x :=
  (List.pairwise_append.mp hB.pw).2.2 _ (List.mem_ofFn.mpr ⟨a, rfl⟩) _ (List.mem_singleton_self _)

private theorem Base.lt_one (hB : Base X s x e) (a : OffIndex s) :
    X.past (row s) x a < 1 :=
  (hB.mem _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨a, rfl⟩))).2

private theorem Base.ordered (hB : Base X s x e) :
    (jointTree (X.times (row s) e x)).orderedForks := by
  have h : StrictAt 0 (jointTree (X.times (row s) e x)) := by
    unfold jointTree
    rw [comb_order]
    show List.Pairwise (· < ·) (0 :: ((jointPast (X.past (row s) x)).map Prod.fst ++
      [X.mark (row s) e x]))
    rw [jointPast_fst', List.pairwise_cons]
    exact ⟨fun t ht => (hB.mem t ht).1, hB.pw⟩
  exact h.2

private theorem reached_labels (U : OffTree s)
    (hU : U.labels = ↑(Cavity.tags (marks (O := JointName (row s).length)) ({i,j} : Cavity.Labels)) +
      (jointTree (X.times (row s) e x)).labels) :
    U.labels = (active (O := JointName (row s).length) ({i,j} : Cavity.Labels)).val := by
  rw [hU, jointTree_labels', MarkedNames.tags_labels]

private theorem tags_keep (R : Finset (OffIndex s)) (n : OffName s)
    (hn : n ∈ Cavity.tags (marks (O := JointName (row s).length)) ({i,j} : Cavity.Labels)) :
    n ∈ keepSet s i j R := by
  simp only [Cavity.tags, List.mem_flatMap, Finset.mem_toList, marks, List.mem_cons,
    List.not_mem_nil, or_false] at hn
  obtain ⟨m, hm, rfl | rfl⟩ := hn
  · exact mark_keep s i j R m hm false
  · exact mark_keep s i j R m hm true

private theorem free_mass (X : Sample P) :
    X.D.s + (freeMeasure X.D).real univ = 1 := by
  rw [measureReal_def, show freeMeasure X.D univ = ENNReal.ofReal (1 - X.D.s) from
      parisiFreeMeasure_univ X.D.profile.val X.D.s,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (X.D.floorRange.2.trans (by norm_num)))]
  ring

private theorem atomless (X : Sample P) : ∀ q, freeMeasure X.D {q} = 0 :=
  trialFree_atomless X.D (SKSharp.Heat.CompactRow.trialVarianceClock_properties X.D X.hc).2.1 X.mass

private theorem vanish (hB : Base X s x e) (A R : Finset (OffIndex s)) (a : OffIndex s)
    (haR : a ∈ R) (hRA : R ⊆ A) (g : (OffName s → Configuration X.D.N) → ℝ)
    (W : AnisotropicDisorderBrownianSample X.D.N → ℝ) (hW : Measurable W) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ ω, ‖W ω‖ ≤ K) :
    (jointTree (X.times (row s) e x)).run (.ofFree X.D.s (freeMeasure X.D)) 0
      (Cavity.tags marks ({i,j} : Cavity.Labels)) (term X s i j x e A (keepSet s i j R) g W) = 0 := by
  let ν := freeMeasure X.D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite X.D.profile.val X.D.s
  let w := CompactWeights.ofFree X.D.s ν
  let keep : OffName s → Prop := (· ∈ keepSet s i j R)
  let T0 := jointTree (X.times (row s) e x)
  let u := X.past (row s) x
  let p := X.mark (row s) e x
  have hT0 : T0.orderedForks := hB.ordered
  have hr : (Sum.inl (offR s) : OffName s) ∈ keepSet s i j R := by
    unfold keepSet
    rw [Finset.mem_filter]
    exact ⟨active_original _ _, fun c _ => ⟨by simp [offR], by simp [offR]⟩⟩
  have hTrim' := comb_trim (Sum.inl (offL s)) (Sum.inl (offR s)) keep (offL_keep s i j R) hr p
    (jointPast u) (by
      intro z hz
      obtain ⟨b, rfl⟩ := (mem_jointPast' u z).mp hz
      exact (inl_keep_iff s i j R b false).trans (inl_keep_iff s i j R b true).symm)
  obtain ⟨J0, hTrim, hq⟩ : ∃ J0 : OffTree s, T0.trimKeep keep = some J0 ∧ u a ∉ J0.forkNodes := by
    refine ⟨_, hTrim', ?_⟩
    rw [comb_forks]
    rintro (h | h)
    · obtain ⟨z, hz, hz1⟩ := List.mem_map.mp h
      have hz' := List.mem_filter.mp hz
      obtain ⟨b, rfl⟩ := (mem_jointPast' u z).mp hz'.1
      have hb : b ∉ R := (inl_keep_iff s i j R b false).mp
        (@of_decide_eq_true _ (Classical.propDecidable _) hz'.2)
      exact hb (hB.inj hz1 ▸ haR)
    · exact (hB.lt_top a).ne h

  have step1 : T0.run w 0 (Cavity.tags marks ({i,j} : Cavity.Labels))
        (term X s i j x e A (keepSet s i j R) g W) =
      T0.run w 0 (Cavity.tags marks ({i,j} : Cavity.Labels))
        (fun V => term X s i j x e A (keepSet s i j R) g W ((V.trimKeep keep).getD T0)) := by
    apply run_congr (keep := fun _ => False) w (fun _ _ => id) 0 T0 hT0
    intro U hU _ hUl
    have hL := reached_labels i j U hUl
    have hx : (Sum.inl (offL s) : OffName s) ∈ U.labels := by
      rw [hL]; exact active_original _ _
    obtain ⟨J, hJ⟩ := keep_member keep _ (offL_keep s i j R) U hx
    rw [hJ, Option.getD_some]
    exact term_trim X s i j x e A R g W U J hU hL hJ
  rw [step1, Deletion.run_trimKeep (free_mass X) (atomless X) (Deletion.from_strict hT0) hTrim
    (fun n hn => tags_keep i j R n hn) (term_ready X s i j x e A _ g W hW hK0 hK) T0]
  apply run_noFork w (u a) (atomless X (u a)) 0 _ J0 hq
  intro V hV
  have hh : hit X s i j x A V = 0 := by
    unfold hit
    rw [ite_eq_right]
    intro hA
    have ha : a ∈ X.offHits s x i j V := hA ▸ hRA haR
    simp only [Sample.offHits, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at ha
    have h1 := (hB.lt_one a).ne
    rcases ha with h | h
    · exact sharedLevel_ne_of _ _ (u a) h1 V hV h.symm
    · exact sharedLevel_ne_of _ _ (u a) h1 V hV h.symm
  simp only [term, hh, zero_mul, mul_zero]

end BaseSec

section Rep
variable {P : Parameters} (X : Sample P) (s : History.Word) (i j : ℕ) (x : ℝ)

private def Reads (M : Finset (OffName s)) (g : (OffName s → Configuration X.D.N) → ℝ) : Prop :=
  ∀ w w' : OffName s → Configuration X.D.N, (∀ n ∈ M, w n = w' n) → g w = g w'

private theorem rep (V : OffTree s) (hV : V.orderedForks)
    (hL : V.labels = (active (O := JointName (row s).length) ({i,j} : Cavity.Labels)).val)
    (M : Finset (OffName s)) (hM : M ⊆ active (O := JointName (row s).length) ({i,j} : Cavity.Labels))
    (hmk : ∀ m ∈ ({i,j} : Cavity.Labels), ∀ b, mark m b ∈ M)
    (g : (OffName s → Configuration X.D.N) → ℝ) (hg : Reads X s M g)
    (W : AnisotropicDisorderBrownianSample X.D.N → ℝ) (hW : Measurable W) {K : ℝ}
    (hK : ∀ ω, ‖W ω‖ ≤ K) (F : LeafFocus (OffName s))
    (hF : V.focus (.inl (offL s)) = some F) :
    clip X s i j M g W V = ∫ z, W z.1.1 * (g (anchoredSpins X.D F.stem F.terminal z) *
      flu X s i j V (anchoredSpins X.D F.stem F.terminal z)) ∂anchoredLaw X.D X.ht.1 F.stem := by
  have hn : V.labels.Nodup := hL ▸ Finset.nodup _
  have hx : (Sum.inl (offL s) : OffName s) ∈ V.labels := by rw [hL]; exact active_original _ _
  have hVf : V.forward 0 := forward 0 V (Deletion.from_strict hV)
  obtain ⟨hTeq, _⟩ := CompactTree.focus_facts _ V F hF
  have hc : ∀ n ∈ M, @Multiset.count _ (fun a b => Classical.propDecidable (a = b)) n
      (F.stem.plug (.leaf F.terminal)).labels = 1 := by
    intro n hnM
    rw [← hTeq]
    have hm : n ∈ V.labels := by rw [hL]; exact hM hnM
    convert Multiset.count_eq_one_of_mem hn hm
  unfold clip
  rw [clippedAnchorNamed_eq _ _ _ _ V hVf _ _ _ hn hx, CompactTree.anchoredNamed, hF,
    Option.elim_some, Spine.anchoredNamed_sideLaw _ _ _ F.stem F.terminal M _ W hW hK hc]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  have hr : ∀ n ∈ M, readAssignment (CompactShape.readNames M (F.stem.sideSpinShape F.terminal)
      (F.stem.readSideSpin F.terminal z)) n = anchoredSpins X.D F.stem F.terminal z n :=
    fun n hn => (read_mem _ hn).trans rfl
  show W z.1.1 * tst X s i j g M V _ = _
  unfold tst
  rw [hg _ _ hr]
  congr 2
  unfold flu
  apply Finset.prod_congr rfl
  intro m hm
  unfold markedFluctuation atPair
  rw [hr _ (hmk m hm false), hr _ (hmk m hm true)]

private theorem focus_exists (V : OffTree s)
    (hL : V.labels = (active (O := JointName (row s).length) ({i,j} : Cavity.Labels)).val) :
    ∃ F, V.focus (.inl (offL s)) = some F := by
  have hn : V.labels.Nodup := hL ▸ Finset.nodup _
  have hx : (Sum.inl (offL s) : OffName s) ∈ V.labels := by rw [hL]; exact active_original _ _
  obtain ⟨F, hF, -⟩ := V.focus_of_nodup _ hn hx
  exact ⟨F, hF⟩

private theorem active_marks (m : ℕ) (hm : m ∈ ({i,j} : Cavity.Labels)) (b : Bool) :
    mark m b ∈ active (O := JointName (row s).length) ({i,j} : Cavity.Labels) :=
  (active_mark _ m b).mpr hm

private theorem clip_change (V : OffTree s) (hV : V.orderedForks)
    (hL : V.labels = (active (O := JointName (row s).length) ({i,j} : Cavity.Labels)).val)
    (R : Finset (OffIndex s)) (g : (OffName s → Configuration X.D.N) → ℝ)
    (hg : Reads X s (keepSet s i j R) g)
    (W : AnisotropicDisorderBrownianSample X.D.N → ℝ) (hW : Measurable W) {K : ℝ}
    (hK : ∀ ω, ‖W ω‖ ≤ K) :
    clip X s i j (active {i,j}) g W V = clip X s i j (keepSet s i j R) g W V := by
  obtain ⟨F, hF⟩ := focus_exists s i j V hL
  have hg' : Reads X s (active {i,j}) g :=
    fun w w' h => hg w w' (fun n hn => h n (keepSet_sub s i j R hn))
  rw [rep X s i j V hV hL _ subset_rfl (active_marks s i j) g hg' W hW hK F hF,
    rep X s i j V hV hL _ (keepSet_sub s i j R) (mark_keep s i j R) g hg W hW hK F hF]

private theorem pm_clip (hij : i ≠ j) (V : OffTree s) (hV : V.orderedForks)
    (hL : V.labels = (active (O := JointName (row s).length) ({i,j} : Cavity.Labels)).val) :
    productMoment X.D X.ht.1 (X.test (row s) x) {i,j} V =
      clip X s i j (active {i,j}) (fun w => X.test (row s) x (old w)) (fun _ => 1) V := by
  obtain ⟨F, hF⟩ := focus_exists s i j V hL
  have hg : Reads X s (active {i,j}) (fun w => X.test (row s) x (old w)) := by
    intro w w' h
    have : old w = old w' := funext fun o => h _ (active_original _ o)
    simp only [this]
  rw [rep X s i j V hV hL _ subset_rfl (active_marks s i j) _ hg (fun _ => 1) measurable_const
    (K := 1) (fun _ => by simp) F hF]
  have hn : V.labels.Nodup := hL ▸ Finset.nodup _
  have hVf : V.forward 0 := forward 0 V (Deletion.from_strict hV)
  obtain ⟨hTeq, _⟩ := CompactTree.focus_facts _ V F hF
  have hS : F.stem.ordered 0 := by
    rw [hTeq] at hVf
    exact ((F.stem.clockOrdered_plug 0 (.leaf F.terminal)).mp hVf).1
  have hn' : (F.stem.plug (.leaf F.terminal)).labels.Nodup := hTeq ▸ hn
  have h := productMoment_anchored X.D X.ht.1 (X.test (row s) x) i j hij F.stem hS F.terminal hn'
  rw [← hTeq] at h
  rw [h]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  simp only [flu, Finset.prod_pair hij, one_mul, mul_assoc]

private theorem clip_sum {ι : Type} (S : Finset ι) (M : Finset (OffName s))
    (g : ι → (OffName s → Configuration X.D.N) → ℝ)
    (W : AnisotropicDisorderBrownianSample X.D.N → ℝ) (V : OffTree s) :
    clip X s i j M (fun w => ∑ k ∈ S, g k w) W V = ∑ k ∈ S, clip X s i j M (g k) W V := by
  unfold clip clippedAnchorNamed
  split_ifs
  · simp only [tst, Finset.sum_mul]
    exact Finset.sum_comm
  · simp

end Rep

section Linear
variable {Y : Type}

private theorem adm_zero : Admissible (fun _ : CompactTree Y => (0:ℝ)) :=
  ⟨fun _ => measurable_const, 0, le_rfl, fun _ => by simp⟩

private theorem adm_add {f g : CompactTree Y → ℝ} (hf : Admissible f) (hg : Admissible g) :
    Admissible (fun t => f t + g t) := by
  obtain ⟨C, hC, hfb⟩ := hf.bdd
  obtain ⟨E, hE, hgb⟩ := hg.bdd
  exact ⟨fun t => (hf.meas t).add (hg.meas t), C + E, add_nonneg hC hE,
    fun t => (norm_add_le _ _).trans (add_le_add (hfb t) (hgb t))⟩

private theorem adm_cmul (c : ℝ) {f : CompactTree Y → ℝ} (hf : Admissible f) :
    Admissible (fun t => c * f t) := by
  obtain ⟨C, hC, hfb⟩ := hf.bdd
  exact ⟨fun t => measurable_const.mul (hf.meas t), ‖c‖ * C, mul_nonneg (norm_nonneg _) hC,
    fun t => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hfb t) (norm_nonneg _)⟩

private theorem adm_sum {ι : Type} (S : Finset ι) (F : ι → CompactTree Y → ℝ)
    (hF : ∀ k ∈ S, Admissible (F k)) : Admissible (fun t => ∑ k ∈ S, F k t) := by
  induction S using Finset.induction_on with
  | empty => simpa using (adm_zero (Y := Y))
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact adm_add (hF a (Finset.mem_insert_self _ _))
      (ih (fun k hk => hF k (Finset.mem_insert_of_mem hk)))

private theorem run_add (s₀ : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν] (a : ClockLevel)
    (xs : List Y) (T : CompactTree Y) {f g : CompactTree Y → ℝ} (hf : Admissible f)
    (hg : Admissible g) :
    T.run (.ofFree s₀ ν) a xs (fun u => f u + g u) =
      T.run (.ofFree s₀ ν) a xs f + T.run (.ofFree s₀ ν) a xs g := by
  have h := hf.run_sub (adm_cmul (-1) hg) s₀ ν a xs T
  rw [run_mul] at h
  have e : (fun u => f u - (-1) * g u) = fun u => f u + g u := by
    funext u; ring
  rw [e] at h
  rw [h]
  ring

private theorem run_sum {ι : Type} (s₀ : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (a : ClockLevel) (xs : List Y) (T : CompactTree Y) (S : Finset ι) (F : ι → CompactTree Y → ℝ)
    (hF : ∀ k ∈ S, Admissible (F k)) :
    T.run (.ofFree s₀ ν) a xs (fun u => ∑ k ∈ S, F k u) =
      ∑ k ∈ S, T.run (.ofFree s₀ ν) a xs (F k) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using run_mul (.ofFree s₀ ν) a xs T 0 (fun _ => (0:ℝ))
  | insert b S hb ih =>
    simp only [Finset.sum_insert hb]
    rw [run_add s₀ ν a xs T (hF b (Finset.mem_insert_self _ _))
      (adm_sum S F (fun k hk => hF k (Finset.mem_insert_of_mem hk))),
      ih (fun k hk => hF k (Finset.mem_insert_of_mem hk))]

end Linear

section Main
variable {P : Parameters} (X : Sample P) (s : History.Word) (i j : ℕ) (x : ℝ) (e : Bool)

private def ch (a : OffIndex s) (w : OffName s → Configuration X.D.N) : ℝ :=
  X.charge (row s) a x (old w)

private def gC (A C : Finset (OffIndex s)) (w : OffName s → Configuration X.D.N) : ℝ :=
  coef (X.offPoly (row s) x) A C (fun a => ch X s x a w) * ∏ a ∈ C, ch X s x a w

private def gB (A B : Finset (OffIndex s)) (w : OffName s → Configuration X.D.N) : ℝ :=
  X.offCoeff s x A (old w) * ∏ a ∈ A \ B, X.charge (row s) a x (old w)

private def WB (B : Finset (OffIndex s)) (ω : AnisotropicDisorderBrownianSample X.D.N) : ℝ :=
  ∏ a ∈ B, anchorPredictor X.D X.ht.1 (X.offOld s x a) ω / X.widths (row s) a

private theorem ch_congr (a : OffIndex s) (w w' : OffName s → Configuration X.D.N)
    (h1 : w (Sum.inl (some a, false)) = w' (Sum.inl (some a, false)))
    (h2 : w (Sum.inl (some a, true)) = w' (Sum.inl (some a, true))) :
    ch X s x a w = ch X s x a w' := by
  unfold ch Sample.charge
  simp only [old, h1, h2]

private theorem ch_reads (R : Finset (OffIndex s)) (w w' : OffName s → Configuration X.D.N)
    (h : ∀ n ∈ keepSet s i j R, w n = w' n) (a : OffIndex s) (ha : a ∉ R) :
    ch X s x a w = ch X s x a w' :=
  ch_congr X s x a w w' (h _ ((inl_keep_iff s i j R a false).mpr ha))
    (h _ ((inl_keep_iff s i j R a true).mpr ha))

private theorem gC_reads (A C : Finset (OffIndex s)) :
    Reads X s (keepSet s i j (A \ C)) (gC X s x A C) := by
  intro w w' h
  unfold gC
  rw [coef_congr _ A C _ _ (fun b hb => ch_reads X s i j x (A \ C) w w' h b
      (fun h' => hb (Finset.mem_sdiff.mp h').1)),
    Finset.prod_congr rfl (fun a ha => ch_reads X s i j x (A \ C) w w' h a
      (fun h' => (Finset.mem_sdiff.mp h').2 ha))]

private theorem offCoeff_eq (A : Finset (OffIndex s)) (w : OffName s → Configuration X.D.N) :
    X.offCoeff s x A (old w) = coef (X.offPoly (row s) x) A A (fun a => ch X s x a w) := rfl

private theorem gB_reads (A B : Finset (OffIndex s)) (hB : B ⊆ A) :
    Reads X s (keepSet s i j B) (gB X s x A B) := by
  intro w w' h
  unfold gB
  rw [offCoeff_eq, offCoeff_eq, coef_congr _ A A _ _ (fun b hb => ch_reads X s i j x B w w' h b
      (fun h' => hb (hB h')))]
  congr 1
  apply Finset.prod_congr rfl
  intro a ha
  exact ch_reads X s i j x B w w' h a (Finset.mem_sdiff.mp ha).2

private theorem WB_meas (B : Finset (OffIndex s)) : Measurable (WB X s x B) :=
  Finset.measurable_prod _ (fun _ _ => (anchorPredictor_measurable X.D X.ht.1 _).div_const _)

private theorem WB_bound (B : Finset (OffIndex s)) (ω : AnisotropicDisorderBrownianSample X.D.N) :
    ‖WB X s x B ω‖ ≤ ∏ a ∈ B, 2 / |X.widths (row s) a| := by
  unfold WB
  rw [norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro a _
  rw [norm_div, Real.norm_eq_abs (X.widths (row s) a)]
  exact div_le_div_of_nonneg_right (anchorPredictor_bound X.D X.ht.1 _ ω) (abs_nonneg _)

private theorem WB_nonneg (B : Finset (OffIndex s)) : 0 ≤ ∏ a ∈ B, 2 / |X.widths (row s) a| :=
  Finset.prod_nonneg (fun _ _ => div_nonneg zero_le_two (abs_nonneg _))

private theorem one_meas : Measurable (fun _ : AnisotropicDisorderBrownianSample X.D.N => (1:ℝ)) :=
  measurable_const

private theorem one_bound : ∀ ω : AnisotropicDisorderBrownianSample X.D.N, ‖(fun _ => (1:ℝ)) ω‖ ≤ 1 :=
  fun _ => by simp

private theorem gate_sum (A0 : Finset (OffIndex s)) (G : Finset (OffIndex s) → OffTree s → ℝ)
    (V : OffTree s) (h : X.offHits s x i j V = A0) :
    clockGateProduct (hardClockGate (X.offEnd s e x)) (offGates _ i j) V *
      (scalarFactor X.Q X.D.profile.val (pair (offL s) (offR s)) {i,j} V * G A0 V) =
    ∑ A : Finset (OffIndex s), clockGateProduct (hardClockGate (X.offEnd s e x)) (offGates _ i j) V *
      (scalarFactor X.Q X.D.profile.val (pair (offL s) (offR s)) {i,j} V *
        (hit X s i j x A V * G A V)) := by
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  unfold hit
  simp only [h, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

private theorem lhs_point (hij : i ≠ j) (V : OffTree s) (hV : V.orderedForks)
    (hL : V.labels = (active (O := JointName (row s).length) ({i,j} : Cavity.Labels)).val) :
    clockGateProduct (hardClockGate (X.offEnd s e x)) (offGates _ i j) V *
      (scalarFactor X.Q X.D.profile.val (pair (offL s) (offR s)) {i,j} V *
        productMoment X.D X.ht.1 (X.test (row s) x) {i,j} V) =
    ∑ A : Finset (OffIndex s), ∑ C ∈ A.powerset,
      term X s i j x e A (active {i,j}) (gC X s x A C) (fun _ => 1) V := by
  have hexp (A : Finset (OffIndex s)) :
      (fun w => X.test (row s) x (old w)) = fun w => ∑ C ∈ A.powerset, gC X s x A C w := by
    funext w
    rw [test_eq_offPoly X (row s) x (old w)]
    exact expand _ (offPoly_affine X (row s) x) A _
  rw [pm_clip X s i j x hij V hV hL, hexp (X.offHits s x i j V), clip_sum,
    gate_sum X s i j x e _ (fun A V => ∑ C ∈ A.powerset,
      clip X s i j (active {i,j}) (gC X s x A C) (fun _ => 1) V) V rfl]
  apply Finset.sum_congr rfl
  intro A _
  unfold term
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

private theorem rhs_point (V : OffTree s) :
    clockGateProduct (hardClockGate (X.offEnd s e x)) (offGates _ i j) V *
      (scalarFactor X.Q X.D.profile.val (pair (offL s) (offR s)) {i,j} V *
        X.offMoment s x i j (X.offHits s x i j V) V) =
    ∑ A : Finset (OffIndex s), ∑ B ∈ A.powerset,
      (-1:ℝ)^B.card * term X s i j x e A (active {i,j}) (gB X s x A B) (WB X s x B) V := by
  have hm (A : Finset (OffIndex s)) : X.offMoment s x i j A V = ∑ B ∈ A.powerset,
      (-1:ℝ)^B.card * clip X s i j (active {i,j}) (gB X s x A B) (WB X s x B) V := rfl
  rw [gate_sum X s i j x e _ (fun A V => X.offMoment s x i j A V) V rfl]
  apply Finset.sum_congr rfl
  intro A _
  rw [hm A]
  unfold term
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  ring

private theorem gB_empty (A : Finset (OffIndex s)) : gB X s x A ∅ = gC X s x A A := by
  funext w
  unfold gB gC
  rw [offCoeff_eq, Finset.sdiff_empty]
  rfl

private theorem WB_empty : WB X s x ∅ = fun _ => 1 := by
  funext ω
  simp [WB]

variable {X s x e}

private theorem main (hij : i ≠ j) (hB : Base X s x e) :
    X.offRaw s i j e x = X.offRun s i j e x := by
  let ν := freeMeasure X.D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite X.D.profile.val X.D.s
  let w := CompactWeights.ofFree X.D.s ν
  let T0 := jointTree (X.times (row s) e x)
  let xs := Cavity.tags (marks (O := JointName (row s).length)) ({i,j} : Cavity.Labels)
  have hT0 : T0.orderedForks := hB.ordered
  have admC (A C : Finset (OffIndex s)) :
      Admissible (term X s i j x e A (active {i,j}) (gC X s x A C) (fun _ => 1)) :=
    term_adm X s i j x e A _ _ _ (one_meas X) zero_le_one (one_bound X)
  have admB (A B : Finset (OffIndex s)) :
      Admissible (fun U => (-1:ℝ)^B.card *
        term X s i j x e A (active {i,j}) (gB X s x A B) (WB X s x B) U) :=
    adm_cmul _ (term_adm X s i j x e A _ _ _ (WB_meas X s x B) (WB_nonneg X s B)
      (WB_bound X s x B))
  have zC (A C : Finset (OffIndex s)) (hC : C ∈ A.powerset) (hne : C ≠ A) :
      T0.run w 0 xs (term X s i j x e A (active {i,j}) (gC X s x A C) (fun _ => 1)) = 0 := by
    obtain ⟨a, ha⟩ : (A \ C).Nonempty := Finset.sdiff_nonempty.mpr
      (fun h => hne (subset_antisymm (Finset.mem_powerset.mp hC) h))
    rw [run_congr (keep := fun _ => False) w (fun _ _ => id) 0 T0 hT0 _
      (term X s i j x e A (keepSet s i j (A \ C)) (gC X s x A C) (fun _ => 1)) (by
        intro U hU _ hUl
        have hL := reached_labels i j U hUl
        unfold term
        rw [clip_change X s i j U hU hL (A \ C) _ (gC_reads X s i j x A C) _ (one_meas X)
          (one_bound X)])]
    exact vanish i j hB A (A \ C) a ha Finset.sdiff_subset _ _ (one_meas X) zero_le_one
      (one_bound X)
  have zB (A B : Finset (OffIndex s)) (hBA : B ∈ A.powerset) (hne : B ≠ ∅) :
      T0.run w 0 xs (term X s i j x e A (active {i,j}) (gB X s x A B) (WB X s x B)) = 0 := by
    obtain ⟨a, ha⟩ : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hsub : B ⊆ A := Finset.mem_powerset.mp hBA
    rw [run_congr (keep := fun _ => False) w (fun _ _ => id) 0 T0 hT0 _
      (term X s i j x e A (keepSet s i j B) (gB X s x A B) (WB X s x B)) (by
        intro U hU _ hUl
        have hL := reached_labels i j U hUl
        unfold term
        rw [clip_change X s i j U hU hL B _ (gB_reads X s i j x A B hsub) _ (WB_meas X s x B)
          (WB_bound X s x B)])]
    exact vanish i j hB A B a ha hsub _ _ (WB_meas X s x B) (WB_nonneg X s B) (WB_bound X s x B)
  have hLeft : X.offRaw s i j e x = ∑ A : Finset (OffIndex s),
      T0.run w 0 xs (term X s i j x e A (active {i,j}) (gC X s x A A) (fun _ => 1)) := by
    show T0.run w 0 xs (fun U => clockGateProduct (hardClockGate (X.offEnd s e x))
      (offGates _ i j) U * (scalarFactor X.Q X.D.profile.val (pair (offL s) (offR s)) {i,j} U *
        productMoment X.D X.ht.1 (X.test (row s) x) {i,j} U)) = _
    rw [run_congr (keep := fun _ => False) w (fun _ _ => id) 0 T0 hT0 _
      (fun U => ∑ A : Finset (OffIndex s), ∑ C ∈ A.powerset,
        term X s i j x e A (active {i,j}) (gC X s x A C) (fun _ => 1) U)
      (fun U hU _ hUl => lhs_point X s i j x e hij U hU (reached_labels i j U hUl))]
    rw [run_sum _ _ _ _ _ Finset.univ _ (fun A _ => adm_sum _ _ (fun C _ => admC A C))]
    apply Finset.sum_congr rfl
    intro A _
    rw [run_sum _ _ _ _ _ A.powerset _ (fun C _ => admC A C),
      Finset.sum_eq_single A (fun C hC hne => zC A C hC hne)
        (fun h => absurd (Finset.mem_powerset_self A) h)]
  have hRight : X.offRun s i j e x = ∑ A : Finset (OffIndex s),
      T0.run w 0 xs (term X s i j x e A (active {i,j}) (gC X s x A A) (fun _ => 1)) := by
    show T0.run w 0 xs (fun U => clockGateProduct (hardClockGate (X.offEnd s e x))
      (offGates _ i j) U * (scalarFactor X.Q X.D.profile.val (pair (offL s) (offR s)) {i,j} U *
        X.offMoment s x i j (X.offHits s x i j U) U)) = _
    have hpt := funext (rhs_point X s i j x e)
    rw [hpt, run_sum _ _ _ _ _ Finset.univ _ (fun A _ => adm_sum _ _ (fun B _ => admB A B))]
    apply Finset.sum_congr rfl
    intro A _
    rw [run_sum _ _ _ _ _ A.powerset _ (fun B _ => admB A B),
      Finset.sum_eq_single ∅ (fun B hB hne => by rw [run_mul, zB A B hB hne, mul_zero])
        (fun h => absurd (Finset.empty_mem_powerset A) h),
      run_mul, Finset.card_empty, pow_zero, one_mul, gB_empty, WB_empty]
  rw [hLeft, hRight]

end Main

end

public theorem OffDeletion : SKSharp.Low.OffDeletionStatement := by
  intro _hShared P X hCharts s hs i j hij e x hx
  exact main i j hij (base_of (e := e) hCharts hs hx)

end SKSharp.Lower.Proofs
