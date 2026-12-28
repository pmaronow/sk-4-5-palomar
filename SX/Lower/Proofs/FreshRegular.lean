module
public import SX.Lower.Statements.Cubic

namespace SKSharp.Lower.Proofs

open MeasureTheory Filter Set SKUpper
open SKSharp.Low (Parameters)
open QuantitativePaper (Configuration)
open scoped Classical ENNReal
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Cavity Heat.CompactShape Heat.CompactRow Heat.Placement LowerFork

private theorem retime_comb_aux {X : Type} (g : ClockLevel → ClockLevel) (x y : X)
    (p : ClockLevel) (b : Observations X) :
    (combTree x y p b).retimeClocks g = combTree x y (g p) (b.map fun z => (g z.1, z.2)) := by
  induction b with
  | nil => rfl
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    rw [comb_cons, List.map_cons, comb_cons]
    simp only [CompactTree.retimeClocks, CompactForest.retimeClocks, CompactTree.retimeTwig, ih]

private theorem jointTree_retime_aux {j : ℕ} (y x : SKSharp.JointTimes j)
    (σ : Times) (h2 : σ y.2 = x.2) (h1 : ∀ i, σ (y.1 i) = x.1 i) :
    (SKSharp.jointTree y).retimeClocks σ = SKSharp.jointTree x := by
  unfold SKSharp.jointTree
  rw [retime_comb_aux, h2]
  congr 1
  unfold SKSharp.jointPast
  rw [List.map_ofFn]
  congr 1
  funext i
  simp [Function.comp, h1 i]

private noncomputable def baseVal (j k : ℕ) : ℝ := ((k:ℝ) + 1) / ((k:ℝ) + (j:ℝ) + 2)

private theorem baseVal_mem (j k : ℕ) : baseVal j k ∈ Icc (0:ℝ) 1 := by
  unfold baseVal
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith

private noncomputable def lvl (j k : ℕ) : ClockLevel := ⟨baseVal j k, baseVal_mem j k⟩

private theorem lvl_inj {j k k' : ℕ} (h : lvl j k = lvl j k') : k = k' := by
  have h' : baseVal j k = baseVal j k' := congrArg Subtype.val h
  unfold baseVal at h'
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
  rw [div_eq_div_iff (by positivity) (by positivity)] at h'
  have h2 : ((k:ℝ) - k') * ((j:ℝ) + 1) = 0 := by linear_combination h'
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact_mod_cast sub_eq_zero.mp h3
  · exfalso
    linarith

private noncomputable def baseY (j : ℕ) : SKSharp.JointTimes j :=
  (fun i : Fin j => lvl j i, lvl j j)

private noncomputable def chartTimes {j : ℕ} (τ : ℝ → SKSharp.JointTimes j) (x : ℝ) : Times :=
  fun q => if h : ∃ i : Fin j, lvl j i = q then (τ x).1 h.choose
    else if q = lvl j j then (τ x).2 else q

private theorem lvl_ne_top {j : ℕ} (i : Fin j) : lvl j i ≠ lvl j j := by
  intro h
  exact Nat.ne_of_lt i.isLt (lvl_inj h)

private theorem chartTimes_top {j : ℕ} (τ : ℝ → SKSharp.JointTimes j) (x : ℝ) :
    chartTimes τ x (lvl j j) = (τ x).2 := by
  unfold chartTimes
  have hn : ¬ ∃ i : Fin j, lvl j i = lvl j j := by
    rintro ⟨i, hi⟩
    exact lvl_ne_top i hi
  simp [hn]

private theorem chartTimes_base {j : ℕ} (τ : ℝ → SKSharp.JointTimes j) (x : ℝ) (i : Fin j) :
    chartTimes τ x (lvl j i) = (τ x).1 i := by
  unfold chartTimes
  have hp : ∃ i' : Fin j, lvl j i' = lvl j i := ⟨i, rfl⟩
  have hc : hp.choose = i := Fin.ext (lvl_inj hp.choose_spec)
  simp [hp, hc]

private theorem chartTimes_measurable {j : ℕ} (τ : ℝ → SKSharp.JointTimes j)
    (hτ : Measurable τ) : Measurable (chartTimes τ) := by
  refine Measurable.of_eval fun q => ?_
  unfold chartTimes
  by_cases hq : ∃ i : Fin j, lvl j i = q
  · simp only [hq, dite_true]
    exact (measurable_pi_apply _).comp (measurable_fst.comp hτ)
  · simp only [hq, dite_false]
    by_cases hq2 : q = lvl j j
    · simp only [hq2, ite_true]
      exact measurable_snd.comp hτ
    · simp only [hq2, ite_false]
      exact measurable_const

private theorem baseY_retime {j : ℕ} (τ : ℝ → SKSharp.JointTimes j) (x : ℝ) :
    (SKSharp.jointTree (baseY j)).retimeClocks (chartTimes τ x) = SKSharp.jointTree (τ x) :=
  jointTree_retime_aux _ _ _ (chartTimes_top τ x) (chartTimes_base τ x)

private theorem mem_forkNodes_jointTree {j : ℕ} (τ : SKSharp.JointTimes j) (q : ClockLevel) :
    q ∈ (SKSharp.jointTree τ).forkNodes ↔ q = τ.2 ∨ ∃ i : Fin j, τ.1 i = q := by
  unfold SKSharp.jointTree
  rw [comb_forks]
  have hmap : (SKSharp.jointPast τ.1).map Prod.fst = List.ofFn τ.1 := by
    unfold SKSharp.jointPast
    rw [List.map_ofFn]
    rfl
  rw [hmap, List.mem_ofFn, or_comm]

private def gateProp {j : ℕ} (τ : SKSharp.JointTimes j) (A : Finset ℕ)
    (U : CompactTree (Name (SKSharp.JointName j))) : Prop :=
  ∀ i ∈ A, U.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true) ∉
    (SKSharp.jointTree τ).forkNodes

private noncomputable def gateInd {j : ℕ} (τ : SKSharp.JointTimes j) (A : Finset ℕ)
    (U : CompactTree (Name (SKSharp.JointName j))) : ℝ :=
  if gateProp τ A U then 1 else 0

private theorem gateInd_nonneg_le {j : ℕ} (τ : SKSharp.JointTimes j) (A : Finset ℕ)
    (U : CompactTree (Name (SKSharp.JointName j))) : |gateInd τ A U| ≤ 1 := by
  unfold gateInd
  split_ifs <;> simp

private theorem gateInd_measurable {j : ℕ} (τ : ℝ → SKSharp.JointTimes j)
    (hτ : Measurable τ) (A : Finset ℕ) :
    TreeTestMeasurable (fun (z : ℝ) (U : CompactTree (Name (SKSharp.JointName j))) =>
      gateInd (τ z) A U) := by
  intro t
  have := CompactShape.clockBorel t
  have hsl (i : ℕ) : Measurable (fun p : ℝ × clocks t =>
      ((CompactTree.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true)
        (CompactShape.realize t p.2) : ClockLevel) : ℝ)) :=
    measurable_subtype_coe.comp
      ((CompactShape.continuous_sharedLevel (MarkedNames.mark i false)
        (MarkedNames.mark i true) t).measurable.comp measurable_snd)
  have htop : Measurable (fun p : ℝ × clocks t => (((τ p.1).2 : ClockLevel) : ℝ)) :=
    measurable_subtype_coe.comp (measurable_snd.comp (hτ.comp measurable_fst))
  have htk (k : Fin j) : Measurable (fun p : ℝ × clocks t => (((τ p.1).1 k : ClockLevel) : ℝ)) :=
    measurable_subtype_coe.comp
      ((measurable_pi_apply k).comp (measurable_fst.comp (hτ.comp measurable_fst)))

  have hset : {p : ℝ × clocks t | gateProp (τ p.1) A (CompactShape.realize t p.2)} =
      ⋂ i ∈ A, ({p : ℝ × clocks t |
        ((CompactTree.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true)
          (CompactShape.realize t p.2) : ClockLevel) : ℝ) ≠ (((τ p.1).2 : ClockLevel) : ℝ) ∧
        ∀ k : Fin j, (((τ p.1).1 k : ClockLevel) : ℝ) ≠
          ((CompactTree.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true)
            (CompactShape.realize t p.2) : ClockLevel) : ℝ)}) := by
    ext p
    simp [gateProp, mem_forkNodes_jointTree, Subtype.ext_iff, ne_eq]
  have hmeas : MeasurableSet {p : ℝ × clocks t | gateProp (τ p.1) A (CompactShape.realize t p.2)} := by
    rw [hset]
    refine Finset.measurableSet_biInter A fun i _ => ?_
    refine MeasurableSet.inter ?_ ?_
    · exact (measurableSet_eq_fun (hsl i) htop).compl
    · have hk : MeasurableSet (⋂ k : Fin j, {p : ℝ × clocks t |
          (((τ p.1).1 k : ClockLevel) : ℝ) ≠
            ((CompactTree.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true)
              (CompactShape.realize t p.2) : ClockLevel) : ℝ)}) :=
        MeasurableSet.iInter fun k : Fin j =>
          (measurableSet_eq_fun (htk k) (hsl i)).compl
      have hEq : (⋂ k : Fin j, {p : ℝ × clocks t |
          (((τ p.1).1 k : ClockLevel) : ℝ) ≠
            ((CompactTree.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true)
              (CompactShape.realize t p.2) : ClockLevel) : ℝ)}) =
          {p : ℝ × clocks t | ∀ k : Fin j,
          (((τ p.1).1 k : ClockLevel) : ℝ) ≠
            ((CompactTree.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true)
              (CompactShape.realize t p.2) : ClockLevel) : ℝ)} := by
        ext p
        simp
      rw [hEq] at hk
      exact hk
  unfold gateInd
  exact Measurable.ite hmeas measurable_const measurable_const

private noncomputable def testGt {P : Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (z : ℝ) (w : JointName s.length → Configuration X.D.N) : ℝ :=
  X.region.piecewise (fun x => X.test s x w) (fun _ => 0) z

private theorem testGt_measurable {P : Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (hm : MeasurableSet X.region)
    (hc : ∀ w, ContinuousOn (fun x => X.test s x w) X.region)
    (w : JointName s.length → Configuration X.D.N) :
    Measurable (fun z => testGt X s z w) :=
  ContinuousOn.measurable_piecewise (hc w) continuousOn_const hm

private theorem testGt_abs_le {P : Parameters} (X : SKSharp.Low.Sample P) (s : History.Word)
    {M : ℝ} (hM : ∀ x w, |X.test s x w| ≤ M) (z : ℝ)
    (w : JointName s.length → Configuration X.D.N) :
    |testGt X s z w| ≤ max M 0 := by
  unfold testGt
  by_cases hz : z ∈ X.region
  · rw [Set.piecewise_eq_of_mem _ _ _ hz]
    exact (hM z w).trans (le_max_left _ _)
  · rw [Set.piecewise_eq_of_notMem _ _ _ hz]
    simp

private theorem testGt_eq {P : Parameters} (X : SKSharp.Low.Sample P) (s : History.Word)
    {z : ℝ} (hz : z ∈ X.region) (w : JointName s.length → Configuration X.D.N) :
    testGt X s z w = X.test s z w := by
  unfold testGt
  rw [Set.piecewise_eq_of_mem _ _ _ hz]

private theorem times_measurable {P : Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) : Measurable (fun z : ℝ => X.times s e z) := by
  show Measurable (fun z : ℝ => (X.past s z, X.mark s e z))
  refine Measurable.prodMk ?_ ?_
  · exact Measurable.of_eval fun i => translatedMark_measurable _
  · exact translatedMark_measurable _

private noncomputable def famTest {P : Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) (A : Finset ℕ) (z : ℝ)
    (U : CompactTree (Name (JointName s.length))) : ℝ :=
  gateInd (X.times s e z) A U *
    endpointCubicTest X.D X.ht.1 X.Q id (testGt X s z)
      (pair ((none, false) : JointName s.length) ((none, true) : JointName s.length)) A U

private theorem pair_le_one_aux (s : History.Word) :
    ∀ z : JointName s.length → Bool,
      |pair ((none, false) : JointName s.length) ((none, true) : JointName s.length) z| ≤ 1 :=
  fun z => (Sites.pair_abs _ _ z).le

private theorem famTest_measurable {P : Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) (A : Finset ℕ) (hm : MeasurableSet X.region)
    (hc : ∀ w, ContinuousOn (fun x => X.test s x w) X.region) :
    TreeTestMeasurable (famTest X s e A) := by
  intro t
  have hg := gateInd_measurable (fun z => X.times s e z) (times_measurable X s e) A
  have he := endpointCubicTest_measurable X.D X.ht.1 X.Q id measurable_id
    (fun z => testGt X s z) (fun w => testGt_measurable X s hm hc w)
    (pair ((none, false) : JointName s.length) ((none, true) : JointName s.length))
    (pair_le_one_aux s) A
  exact (hg t).mul (he t)

private theorem famTest_bound {P : Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) (A : Finset ℕ) {M : ℝ}
    (hM : ∀ x w, |X.test s x w| ≤ M) (z : ℝ)
    (U : CompactTree (Name (JointName s.length))) :
    ‖famTest X s e A z U‖ ≤ |cumulantBound A * (max M 0 * 2 ^ A.card)| := by
  unfold famTest
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := gateInd_nonneg_le (X.times s e z) A U
  have h2 := endpointCubicTest_bound X.D X.ht.1 X.Q id zero_le_two (le_max_right M 0)
    (fun x hx => hx) (testGt X s z) (testGt_abs_le X s hM z)
    (pair ((none, false) : JointName s.length) ((none, true) : JointName s.length))
    (pair_le_one_aux s) A U
  calc |gateInd (X.times s e z) A U| *
        |endpointCubicTest X.D X.ht.1 X.Q id (testGt X s z)
          (pair ((none, false) : JointName s.length) ((none, true) : JointName s.length)) A U|
      ≤ |endpointCubicTest X.D X.ht.1 X.Q id (testGt X s z)
          (pair ((none, false) : JointName s.length) ((none, true) : JointName s.length)) A U| :=
        mul_le_of_le_one_left (abs_nonneg _) h1
    _ ≤ |cumulantBound A * (max M 0 * 2 ^ A.card)| := by
        rw [← Real.norm_eq_abs]
        exact h2.trans (le_abs_self _)

private noncomputable def famRun {P : Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) (A : Finset ℕ) (z : ℝ)
    (V : CompactTree (Name (JointName s.length))) : ℝ :=
  V.run (CompactWeights.ofFree X.D.s (freeMeasure X.D)) 0 (tags marks A) (famTest X s e A z)

private theorem famRun_measurable {P : Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) (A : Finset ℕ) (hm : MeasurableSet X.region)
    (hc : ∀ w, ContinuousOn (fun x => X.test s x w) X.region) :
    TreeTestMeasurable (famRun X s e A) := by
  have :IsFiniteMeasure (freeMeasure X.D) := by
    unfold freeMeasure
    infer_instance
  have :SFinite (CompactWeights.ofFree X.D.s (freeMeasure X.D)).free := by
    show SFinite (freeMeasure X.D)
    infer_instance
  exact (famTest_measurable X s e A hm hc).run_each _
    (CompactWeights.ofFree_left_measurable X.D.s (freeMeasure X.D))
    (CompactWeights.ofFree_right_measurable X.D.s (freeMeasure X.D)) 0 (tags marks A)

private theorem famRun_bound {P : Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) (A : Finset ℕ) {M : ℝ}
    (hM : ∀ x w, |X.test s x w| ≤ M) (z : ℝ)
    (V : CompactTree (Name (JointName s.length))) (k : ℕ) (hk : V.size ≤ k) :
    ‖famRun X s e A z V‖ ≤
      compactRunEnvelope (1 + (‖X.D.s‖ + (freeMeasure X.D).real univ) + (freeMeasure X.D).real univ)
        |cumulantBound A * (max M 0 * 2 ^ A.card)|
        (tags (marks (O := JointName s.length)) A).length k := by
  have : IsFiniteMeasure (freeMeasure X.D) := by
    unfold freeMeasure
    infer_instance
  have : IsFiniteMeasure (CompactWeights.ofFree X.D.s (freeMeasure X.D)).free := by
    show IsFiniteMeasure (freeMeasure X.D)
    infer_instance
  unfold famRun
  exact CompactTree.run_bound _ (CompactWeights.ofFree_bounded X.D.s (freeMeasure X.D))
    (abs_nonneg _) 0 (tags marks A) V _ (famTest_bound X s e A hM z) k hk

private theorem ordered_of_domain {D : Trial} {j : ℕ} (τ : SKSharp.JointTimes j)
    (h : τ ∈ SKSharp.jointDomain D j (· < ·)) : (SKSharp.jointTree τ).orderedForks := by
  simp only [SKSharp.jointDomain, Set.mem_ofPred_eq] at h
  obtain ⟨hpw, hmem⟩ := h
  have hlist : (SKSharp.jointPast τ.1).map Prod.fst ++ [τ.2] = List.ofFn τ.1 ++ [τ.2] := by
    unfold SKSharp.jointPast
    rw [List.map_ofFn]
    rfl
  have hS : StrictAt 0 (SKSharp.jointTree τ) := by
    unfold SKSharp.jointTree
    rw [comb_order, hlist]
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, hpw⟩
    exact (hmem b hb).1.1
  exact hS.2

private theorem fresh_run_eq {P : Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) (x : ℝ) (hdom : X.times s e x ∈ SKSharp.jointDomain X.D s.length (· < ·))
    (hxr : x ∈ X.region) (A : Finset ℕ) :
    (SKSharp.jointTree (X.times s e x)).run (CompactWeights.ofFree X.D.s (freeMeasure X.D)) 0
      (tags marks A) (fun U =>
        if ∀ i ∈ A, U.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true) ∉
            (SKSharp.jointTree (X.times s e x)).forkNodes then
          scalarFactor X.Q X.D.profile.val (pair ((none, false) : JointName s.length)
            ((none, true) : JointName s.length)) A U *
            productMoment X.D X.ht.1 (X.test s x) A U
        else 0) =
    famRun X s e A x (SKSharp.jointTree (X.times s e x)) := by
  unfold famRun
  have hT : (SKSharp.jointTree (X.times s e x)).orderedForks := ordered_of_domain _ hdom
  apply Sites.run_congr (keep := fun _ => False) _ (fun _ _ => id) _ _ hT
  intro U ho _ _
  have hprod : productMoment X.D X.ht.1 (X.test s x) A U =
      endpointProductMoment X.D X.ht.1 id (testGt X s x) A U := by
    rw [endpointProductMoment_ordered X.D X.ht.1 id (testGt X s x) A U ho]
    have hg : testGt X s x = X.test s x := funext fun w => testGt_eq X s hxr w
    rw [hg]
    rfl
  unfold famTest endpointCubicTest
  rw [hprod]
  unfold gateInd gateProp
  split_ifs <;> ring

private noncomputable def freshModel {P : Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) (x : ℝ) : ℝ :=
  poolAverage (Finset.range 4) 3 (fun A => (X.Q.alpha/2)^A.card *
    famRun X s e A x ((SKSharp.jointTree (baseY s.length)).retimeClocks
      (chartTimes (fun z => X.times s e z) x))) / (Nat.factorial 3 : ℝ)

private theorem poolAverage_congr' {K : Finset ℕ} {j : ℕ} {f g : Finset ℕ → ℝ}
    (h : ∀ S, f S = g S) : poolAverage K j f = poolAverage K j g := by
  unfold poolAverage
  simp only [h]

private theorem poolAverage_abs_le (K : Finset ℕ) (j : ℕ) (f : Finset ℕ → ℝ)
    (hj : 1 ≤ K.card.choose j) :
    |poolAverage K j f| ≤ ∑ S ∈ K.powersetCard j, |f S| := by
  unfold poolAverage
  rw [abs_mul]
  have hc : |((K.card.choose j : ℕ) : ℝ)⁻¹| ≤ 1 := by
    rw [abs_inv, abs_of_nonneg (Nat.cast_nonneg _)]
    apply inv_le_one_of_one_le₀
    exact_mod_cast hj
  calc |((K.card.choose j : ℕ) : ℝ)⁻¹| * |∑ S ∈ K.powersetCard j, f S|
      ≤ 1 * |∑ S ∈ K.powersetCard j, f S| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ ≤ ∑ S ∈ K.powersetCard j, |f S| := by
        rw [one_mul]
        exact Finset.abs_sum_le_sum_abs _ _

private theorem freshModel_measurable {P : Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) (hm : MeasurableSet X.region)
    (hc : ∀ w, ContinuousOn (fun x => X.test s x w) X.region) :
    Measurable (freshModel X s e) := by
  unfold freshModel poolAverage
  apply Measurable.div_const
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro A _
  apply Measurable.const_mul
  exact (times_family_eval (famRun X s e A) (famRun_measurable X s e A hm hc)
    (SKSharp.jointTree (baseY s.length))).comp
    (measurable_id.prodMk (chartTimes_measurable _ (times_measurable X s e)))

private theorem freshModel_bound {P : Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) {M : ℝ} (hM : ∀ x w, |X.test s x w| ≤ M) (x : ℝ) :
    |freshModel X s e x| ≤
      (∑ A ∈ (Finset.range 4).powersetCard 3,
        |(X.Q.alpha/2)^A.card| *
          compactRunEnvelope (1 + (‖X.D.s‖ + (freeMeasure X.D).real univ) + (freeMeasure X.D).real univ)
            |cumulantBound A * (max M 0 * 2 ^ A.card)|
            (tags (marks (O := JointName s.length)) A).length (3 * s.length + 3)) / 6 := by
  have hsz : ((SKSharp.jointTree (baseY s.length)).retimeClocks
      (chartTimes (fun z => X.times s e z) x)).size ≤ 3 * s.length + 3 := by
    rw [baseY_retime]
    unfold SKSharp.jointTree
    rw [comb_size]
    simp [SKSharp.jointPast]
  have hsum : |poolAverage (Finset.range 4) 3 (fun A => (X.Q.alpha/2)^A.card *
      famRun X s e A x ((SKSharp.jointTree (baseY s.length)).retimeClocks
        (chartTimes (fun z => X.times s e z) x)))| ≤
      ∑ A ∈ (Finset.range 4).powersetCard 3,
        |(X.Q.alpha/2)^A.card| *
          compactRunEnvelope (1 + (‖X.D.s‖ + (freeMeasure X.D).real univ) + (freeMeasure X.D).real univ)
            |cumulantBound A * (max M 0 * 2 ^ A.card)|
            (tags (marks (O := JointName s.length)) A).length (3 * s.length + 3) := by
    refine (poolAverage_abs_le (Finset.range 4) 3 _ (by decide)).trans
      (Finset.sum_le_sum fun A _ => ?_)
    rw [abs_mul]
    have hb := famRun_bound X s e A hM x _ _ hsz
    rw [Real.norm_eq_abs] at hb
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  unfold freshModel
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (Nat.factorial 3 : ℝ))]
  exact div_le_div_of_nonneg_right hsum (by positivity)

private theorem fresh_regular_aux {P : Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) {M : ℝ} (hM : ∀ x w, |X.test s x w| ≤ M)
    (hm : MeasurableSet X.region)
    (hc : ∀ w, ContinuousOn (fun x => X.test s x w) X.region)
    (hdom : ∀ x ∈ X.region, X.times s e x ∈ SKSharp.jointDomain X.D s.length (· < ·))
    [IsFiniteMeasure X.χ] : Integrable (X.fresh s e) X.χ := by
  have hfr : ∀ x ∈ X.region, X.fresh s e x = freshModel X s e x := by
    intro x hx
    unfold freshModel
    simp only [SKSharp.Low.Sample.fresh]
    congr 1
    apply poolAverage_congr'
    intro A
    simp only [baseY_retime]
    rw [fresh_run_eq X s e x (hdom x hx) hx A]
  have hae : ∀ᵐ x ∂X.χ, x ∈ X.region := ae_restrict_mem hm
  have hmeas : AEStronglyMeasurable (X.fresh s e) X.χ :=
    (freshModel_measurable X s e hm hc).aestronglyMeasurable.congr
      (by filter_upwards [hae] with x hx using (hfr x hx).symm)
  refine Integrable.of_bound hmeas
    ((∑ A ∈ (Finset.range 4).powersetCard 3,
        |(X.Q.alpha/2)^A.card| *
          compactRunEnvelope (1 + (‖X.D.s‖ + (freeMeasure X.D).real univ) + (freeMeasure X.D).real univ)
            |cumulantBound A * (max M 0 * 2 ^ A.card)|
            (tags (marks (O := JointName s.length)) A).length (3 * s.length + 3)) / 6)
    ?_
  filter_upwards [hae] with x hx
  rw [hfr x hx, Real.norm_eq_abs]
  exact freshModel_bound X s e hM x

public theorem FreshRegular : SKSharp.Low.FreshRegularStatement := by
  intro P G X hGeo hC s hs e
  have :IsFiniteMeasure X.χ := hGeo.finite
  obtain ⟨M, hM⟩ := hC.bounded s
  exact fresh_regular_aux X s e hM (LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η)
    (hC.continuous s hs) (fun x hx => hC.strict s hs e x hx)

end
end SKSharp.Lower.Proofs
