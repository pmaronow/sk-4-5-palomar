module
public import SX.Short.Statements.MovingPrices

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper
  QuantitativeFollowup
open SKSharp Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale
open scoped Classical Topology ENNReal
noncomputable section

private theorem mb_meas_forall {X : Type*} [MeasurableSpace X] {ι : Type*} [Finite ι]
    {P : ι → X → Prop} (hP : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | ∀ i, P i x} := by
  have e : {x | ∀ i, P i x} = ⋂ i, {x | P i x} := by
    ext x
    simp
  rw [e]
  exact MeasurableSet.iInter hP

private theorem mb_meas_imp {X : Type*} [MeasurableSpace X] (c : Prop) {Q : X → Prop}
    (hQ : MeasurableSet {x | Q x}) : MeasurableSet {x | c → Q x} := by
  by_cases hc : c
  · simpa [hc] using hQ
  · simp [hc]

private theorem mb_jointDomain_meas (D : Trial) (j : ℕ) :
    MeasurableSet (jointDomain D j (· ≤ ·)) := by
  have hA : MeasurableSet (Ioo (0:Level) 1 ∩ freeSupport D) :=
    measurableSet_Ioo.inter (Measure.isClosed_support (μ := freeMeasure D)).measurableSet
  have hset : jointDomain D j (· ≤ ·) = {x : JointTimes j |
      (∀ i k : Fin j, i < k → x.1 i ≤ x.1 k) ∧ (∀ i, x.1 i ≤ x.2) ∧
      (∀ i, x.1 i ∈ Ioo (0:Level) 1 ∩ freeSupport D) ∧
      x.2 ∈ Ioo (0:Level) 1 ∩ freeSupport D} := by
    ext x
    simp only [jointDomain]
    constructor
    · rintro ⟨hP, hM⟩
      have hP' := List.pairwise_append.mp hP
      have hM' := List.forall_mem_append.mp hM
      exact ⟨fun i k hik => List.pairwise_ofFn.mp hP'.1 hik,
        fun i => hP'.2.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _ (List.mem_singleton_self _),
        fun i => hM'.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩),
        hM'.2 _ (List.mem_singleton_self _)⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨List.pairwise_append.mpr ⟨List.pairwise_ofFn.mpr fun i k hik => h1 i k hik,
        List.pairwise_singleton _ _, fun a ha b hb => ?_⟩, ?_⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        rw [List.mem_singleton.mp hb]
        exact h2 i
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
          exact h3 i
        · rw [List.mem_singleton.mp hq]
          exact h4
  rw [hset]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · refine mb_meas_forall fun i => mb_meas_forall fun k => mb_meas_imp _ ?_
    exact measurableSet_le ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply k).comp measurable_fst)
  · refine mb_meas_forall fun i => ?_
    exact measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_snd
  · refine mb_meas_forall fun i => ?_
    exact hA.preimage ((measurable_pi_apply i).comp measurable_fst)
  · exact hA.preimage measurable_snd

private def mb_expectHat (D : Trial) (ht : 0 < D.ρ) {j : ℕ} (x : JointTimes j)
    (G : JointTest j D.N) : ℝ :=
  if x ∈ jointDomain D j (· ≤ ·) then jointExpect D ht (jointTree x) G else 0

private theorem mb_meas_expectHat (D : Trial) (ht : 0 < D.ρ) {j : ℕ}
    (hcont : ContinuousOn
      (fun z : JointTimes j × JointTest j D.N => jointExpect D ht (jointTree z.1) z.2)
      (jointDomain D j (· ≤ ·) ×ˢ univ)) :
    Measurable (fun p : JointTimes j × JointTest j D.N => mb_expectHat D ht p.1 p.2) := by
  have hm := hcont.measurable_piecewise (continuousOn_const (c := (0:ℝ)))
    ((mb_jointDomain_meas D j).prod MeasurableSet.univ)
  convert hm using 1
  funext p
  by_cases hp : p.1 ∈ jointDomain D j (· ≤ ·)
  · simp [mb_expectHat, Set.piecewise, hp]
  · simp [mb_expectHat, Set.piecewise, hp]

private def mb_gStep {D : Trial} {h : ℕ} (E : JointTimes h → JointTest h D.N → ℝ)
    (seed : ℕ) (clipped : Bool) (H W : ℝ) (x : JointTimes h)
    (G : JointTest h D.N) (i : Fin h) : JointTest h D.N :=
  fun w => (G w - (if i.val < seed then 0 else E x G)) *
    shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
      (overlap D.N (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (x.1 i))

private def mb_gFold {D : Trial} {h : ℕ} (E : JointTimes h → JointTest h D.N → ℝ)
    (seed : ℕ) (clipped : Bool) (H W : ℝ) (x : JointTimes h) : JointTest h D.N :=
  (List.finRange h).foldl (fun G i => mb_gStep E seed clipped H W x G i) (fun _ => 1)

private theorem mb_meas_growthSlot {D : Trial} (hρ : 0 < D.ρ) (H W : ℝ) (cl : Bool) :
    Measurable (fun p : Level × ℝ => shortGrowthSlot D H W cl p.1 p.2) := by
  cases cl
  · simp only [shortGrowthSlot, Bool.false_eq_true, ite_false]
    exact measurable_snd.div_const W
  · simp only [shortGrowthSlot, ite_true]
    have hclip : Measurable (fun u : ℝ => SKUpper.clip H u) := by
      unfold SKUpper.clip
      fun_prop
    exact ((hclip.comp measurable_snd).sub
      ((clipMeanAt_measurable D hρ H).comp measurable_fst)).div_const H

private theorem mb_gStep_measurable {D : Trial} (hρ : 0 < D.ρ) {h : ℕ}
    (E : JointTimes h → JointTest h D.N → ℝ) (hE : Measurable (Function.uncurry E))
    (seed : ℕ) (clipped : Bool) (H W : ℝ) (i : Fin h)
    (A : JointTimes h → JointTest h D.N) (hA : ∀ w, Measurable (fun x => A x w))
    (w : JointName h → Configuration D.N) :
    Measurable (fun x => mb_gStep E seed clipped H W x (A x) i w) := by
  have hAm : Measurable A := measurable_pi_iff.mpr hA
  have hMean : Measurable (expectedSelfOverlap D) :=
    (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable
  have hq : Measurable (fun x : JointTimes h => x.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hu : Measurable (fun x : JointTimes h =>
      overlap D.N (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (x.1 i)) :=
    measurable_const.sub (hMean.comp hq)
  have hslot : Measurable (fun x : JointTimes h =>
      shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
        (overlap D.N (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (x.1 i))) :=
    (mb_meas_growthSlot hρ H W (clipped && decide (i.val = 0))).comp (hq.prodMk hu)
  unfold mb_gStep
  by_cases hi : i.val < seed
  · simp only [hi, ite_true, sub_zero]
    exact (hA w).mul hslot
  · simp only [hi, ite_false]
    exact ((hA w).sub (hE.comp (measurable_id.prodMk hAm))).mul hslot

private theorem mb_gFold_measurable_aux {D : Trial} (hρ : 0 < D.ρ) {h : ℕ}
    (E : JointTimes h → JointTest h D.N → ℝ) (hE : Measurable (Function.uncurry E))
    (seed : ℕ) (clipped : Bool) (H W : ℝ) (L : List (Fin h)) :
    ∀ (A : JointTimes h → JointTest h D.N), (∀ w, Measurable (fun x => A x w)) →
      ∀ w, Measurable (fun x => L.foldl (fun G i => mb_gStep E seed clipped H W x G i)
        (A x) w) := by
  induction L with
  | nil =>
    intro A hA w
    exact hA w
  | cons i L ih =>
    intro A hA w
    have hA' : ∀ w', Measurable (fun x => mb_gStep E seed clipped H W x (A x) i w') :=
      fun w' => mb_gStep_measurable hρ E hE seed clipped H W i A hA w'
    simp only [List.foldl_cons]
    exact ih (fun x => mb_gStep E seed clipped H W x (A x) i) hA' w

private theorem mb_gFold_measurable {D : Trial} (hρ : 0 < D.ρ) {h : ℕ}
    (E : JointTimes h → JointTest h D.N → ℝ) (hE : Measurable (Function.uncurry E))
    (seed : ℕ) (clipped : Bool) (H W : ℝ) : Measurable (fun x => mb_gFold E seed clipped H W x) := by
  refine measurable_pi_iff.mpr fun w => ?_
  exact mb_gFold_measurable_aux hρ E hE seed clipped H W (List.finRange h)
    (fun _ => fun _ => 1) (fun _ => measurable_const) w

private theorem mb_fold_congr {D : Trial} {h : ℕ} (E1 E2 : JointTimes h → JointTest h D.N → ℝ)
    (seed : ℕ) (clipped : Bool) (H W : ℝ) (x : JointTimes h)
    (hE : ∀ G, E1 x G = E2 x G) (L : List (Fin h)) (t : JointTest h D.N) :
    L.foldl (fun G i => mb_gStep E1 seed clipped H W x G i) t =
      L.foldl (fun G i => mb_gStep E2 seed clipped H W x G i) t := by
  induction L generalizing t with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldl_cons]
    have he : mb_gStep E1 seed clipped H W x t i = mb_gStep E2 seed clipped H W x t i := by
      funext a
      simp [mb_gStep, hE]
    rw [he]
    exact ih _

private theorem mb_growth_fst_fold {D : Trial} (ht : 0 < D.ρ) {h n : ℕ} (x : JointTimes h)
    (seed : ℕ) (clipped : Bool) (H W L : ℝ) (l : List (Fin h))
    (t : JointTest h D.N × JointTest h n × (Sample D → ℝ)) :
    (l.foldl (fun (a : JointTest h D.N × JointTest h n × (Sample D → ℝ)) (i : Fin h) =>
      let c := if i.val < seed then 0 else jointExpect D ht (jointTree x) a.1
      (fun w => (a.1 w - c) * shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
          (overlap D.N (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (x.1 i)),
       fun w => (a.2.1 w - c) * SKUpper.clip L (shortGrowthSlot D H W
          (clipped && decide (i.val = 0)) (x.1 i)
          (overlap n (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (x.1 i))),
       fun p => (a.2.2 p - c) * shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
          (rawPlanted D (x.1 i) p))) t).1 =
      l.foldl (fun G i => mb_gStep (fun y G' => jointExpect D ht (jointTree y) G')
        seed clipped H W x G i) t.1 := by
  induction l generalizing t with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    exact ih _

private theorem mb_shortGrowth_fst_eq {D : Trial} (ht : 0 < D.ρ) {h n : ℕ}
    (x : JointTimes h) (seed : ℕ) (clipped : Bool) (H W L : ℝ)
    (w : JointName h → Configuration D.N) :
    (shortGrowthViews D ht x n seed clipped false H W L).1 w =
      mb_gFold (fun y G => jointExpect D ht (jointTree y) G) seed clipped H W x w := by
  unfold shortGrowthViews mb_gFold
  simp only [Bool.false_eq_true, ite_false, sub_zero]
  rw [mb_growth_fst_fold ht x seed clipped H W L (List.finRange h)]

private theorem mb_gFold_expectHat {D : Trial} (ht : 0 < D.ρ) {h : ℕ}
    (x : JointTimes h) (hx : x ∈ jointDomain D h (· ≤ ·)) (seed : ℕ) (clipped : Bool)
    (H W : ℝ) :
    mb_gFold (mb_expectHat D ht) seed clipped H W x =
      mb_gFold (fun y G => jointExpect D ht (jointTree y) G) seed clipped H W x := by
  unfold mb_gFold
  apply mb_fold_congr
  intro G
  simp [mb_expectHat, hx]

private theorem mb_continuity_expect (hOT : OrderedTraceStatement) (D : Trial)
    (m : ℕ) (hm : 0 < m) (hN : D.N = m+1) (ht : D.ρ ∈ Ioo (0:ℝ) 1)
    (hc : WeakClock D) (hV : VarianceClockMassTransport D) (j : ℕ) :
    ContinuousOn (fun z : JointTimes j × JointTest j D.N => jointExpect D ht.1
      (jointTree z.1) z.2) (jointDomain D j (· ≤ ·) ×ˢ univ) :=
  (hOT D m hm hN ht hc hV j 3 (Finset.range 4) (by norm_num) (by simp)).2.1

private theorem mb_rawHat_meas {s : SKSharp.ShortScope} {n : ℕ} {x : ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x)
    (w : History.Word) (hMarks : u.Marks w) (hOT : OrderedTraceStatement) :
    ∃ g : Z → JointTest (u.len w) x.D.N, Measurable g ∧
      ∀ z, u.lower w z ∈ jointDomain x.D (u.len w) (· ≤ ·) → g z = u.raw f w z := by
  obtain ⟨-, -, hpastM, hbaseM, hdomAE⟩ := hMarks
  let E : JointTimes (u.len w) → JointTest (u.len w) x.D.N → ℝ :=
    mb_expectHat x.D f.ht.1
  have hV : VarianceClockMassTransport x.D := x.geometry.2.2.1
  have hcont := mb_continuity_expect hOT x.D f.m f.hm f.size f.ht f.hc hV (u.len w)
  have hE : Measurable (Function.uncurry E) := mb_meas_expectHat x.D f.ht.1 hcont
  have hpastP : Measurable (fun z => u.past w z) := measurable_pi_iff.mpr hpastM
  have hlower : Measurable (u.lower w) := hpastP.prodMk hbaseM
  let g := fun z => mb_gFold E u.seed u.clip x.H x.W (u.lower w z)
  have hg : Measurable g := by
    dsimp [g]
    exact (mb_gFold_measurable f.ht.1 E hE u.seed u.clip x.H x.W).comp hlower
  refine ⟨g, hg, ?_⟩
  intro z hz
  dsimp [g]
  rw [mb_gFold_expectHat f.ht.1 (u.lower w z) hz u.seed u.clip x.H x.W]
  funext a
  exact (mb_shortGrowth_fst_eq f.ht.1 (u.lower w z) u.seed u.clip x.H x.W
    ((ell x.D.N)^32) a).symm

private theorem mb_rms_meas {s : SKSharp.ShortScope} {n : ℕ} {x : ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x)
    (w : History.Word) (hMarks : u.Marks w) (hOT : OrderedTraceStatement) :
    Measurable (Motion.rms u f w) := by
  obtain ⟨g, hg, hgeq⟩ := mb_rawHat_meas u f w hMarks hOT
  obtain ⟨-, -, hpastM, hbaseM, -⟩ := hMarks
  let lower := u.lower w
  have hlower : Measurable lower :=
    (measurable_pi_iff.mpr hpastM).prodMk hbaseM
  have hg2 : Measurable (fun z => g z ^ 2) := (hg.pow_const 2)
  have hpair : Measurable (fun z => (lower z, g z ^ 2)) := hlower.prodMk hg2
  have hE : Measurable (fun z => mb_expectHat x.D f.ht.1 (lower z) (g z ^ 2)) :=
    (mb_meas_expectHat x.D f.ht.1
      (mb_continuity_expect hOT x.D f.m f.hm f.size f.ht f.hc x.geometry.2.2.1
        (u.len w))).comp hpair
  have hdom : MeasurableSet {z : Z | lower z ∈ jointDomain x.D (u.len w) (· ≤ ·)} :=
    (mb_jointDomain_meas x.D (u.len w)).preimage hlower
  have heq : Motion.rms u f w = fun z =>
      if lower z ∈ jointDomain x.D (u.len w) (· ≤ ·) then
        Real.sqrt (mb_expectHat x.D f.ht.1 (lower z) (g z ^ 2)) else 0 := by
    funext z
    dsimp [Motion.rms, lower]
    split_ifs with hz
    · change Real.sqrt (jointExpect x.D f.ht.1 (jointTree (lower z))
        (fun a => (u.raw f w z a) ^ 2)) = Real.sqrt
          (mb_expectHat x.D f.ht.1 (lower z) (g z ^ 2))
      have hz' : lower z ∈ jointDomain x.D (u.len w) (· ≤ ·) := by
        simpa [lower] using hz
      simp [mb_expectHat, hz', hgeq z hz]
      have hpow : (fun a : JointName (u.len w) → Configuration x.D.N =>
          (u.raw f w z a) ^ 2) = (u.raw f w z) ^ 2 := by
        funext a
        rfl
      rw [hpow]
    · rfl
  rw [heq]
  have hsqrt : Measurable (fun z => Real.sqrt
      (mb_expectHat x.D f.ht.1 (lower z) (g z ^ 2))) := by fun_prop
  exact Measurable.ite hdom hsqrt measurable_const

private theorem mb_rms_nonneg {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x)
    (w : History.Word) (z : Z) : 0 ≤ Motion.rms u f w z := by
  unfold Motion.rms
  split_ifs <;> positivity

private theorem mb_cap_meas {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x)
    (w : History.Word) (hMarks : u.Marks w) {k : ℕ} (hpart : ShortGrowthPartitionAt x.D u.χ
      (Motion.planted u f w) w.length u.seed k u.clip) (hOT : OrderedTraceStatement) :
    Measurable (Motion.cap u f w) := by
  unfold ShortGrowthPartitionAt at hpart
  have hp : Measurable (Function.uncurry (Motion.planted u f w)) := hpart.1
  let b (z : Z) := Real.sqrt (∫ p, (Motion.planted u f w z p)^2 ∂physicalLaw x.D)
  have hsq : Measurable (fun z => ∫ p, (Motion.planted u f w z p)^2 ∂physicalLaw x.D) :=
    (hp.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have hb : Measurable b := by
    dsimp [b]
    fun_prop
  have hr := mb_rms_meas u f w hMarks hOT
  have hs : MeasurableSet {z : Z | b z ≤ Motion.rms u f w z} :=
    measurableSet_le hb hr
  change Measurable (fun z => if b z ≤ Motion.rms u f w z then 1
    else Motion.rms u f w z / b z)
  exact Measurable.ite hs measurable_const (hr.div hb)

private theorem mb_cap_bounds {s : SKSharp.ShortScope} {n : ℕ} {x : ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x)
    (w : History.Word) (z : Z) :
    0 ≤ Motion.cap u f w z ∧ Motion.cap u f w z ≤ 1 ∧
      Motion.cap u f w z * Real.sqrt (∫ p, (Motion.planted u f w z p)^2
        ∂physicalLaw x.D) ≤ Motion.rms u f w z := by
  let b := Real.sqrt (∫ p, (Motion.planted u f w z p)^2 ∂physicalLaw x.D)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hr : 0 ≤ Motion.rms u f w z := mb_rms_nonneg u f w z
  change 0 ≤ (if b ≤ Motion.rms u f w z then 1 else Motion.rms u f w z / b) ∧
    (if b ≤ Motion.rms u f w z then 1 else Motion.rms u f w z / b) ≤ 1 ∧
    (if b ≤ Motion.rms u f w z then 1 else Motion.rms u f w z / b) * b ≤
      Motion.rms u f w z
  split_ifs with h
  · exact ⟨by norm_num, by norm_num, by simpa using h⟩
  · have hlt : Motion.rms u f w z < b := lt_of_not_ge h
    have hbpos : 0 < b := lt_of_le_of_lt hr hlt
    refine ⟨div_nonneg hr hb, ?_, ?_⟩
    · rw [div_le_iff₀ hbpos, one_mul]
      exact hlt.le
    · have heq : Motion.rms u f w z / b * b = Motion.rms u f w z := by
        field_simp [hbpos.ne']
      exact heq.le

private theorem mb_row_meas {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x)
    (w : History.Word) (hMarks : u.Marks w) {k : ℕ} (hpart : ShortGrowthPartitionAt x.D u.χ
      (Motion.planted u f w) w.length u.seed k u.clip) (hOT : OrderedTraceStatement) :
    Measurable (Function.uncurry (Motion.F u f w)) := by
  unfold Motion.F Motion.row
  have hp : Measurable (Function.uncurry (Motion.planted u f w)) := hpart.1
  have hc := mb_cap_meas u f w hMarks hpart hOT
  exact measurable_const.mul ((hc.comp measurable_fst).mul hp)

private theorem mb_center_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Measurable g) :
    (∫ ω, (g ω - ∫ v, g v ∂P)^2 ∂P) ≤ ∫ ω, (g ω)^2 ∂P := by
  have h := variance_le_expectation_sq (μ := P) hg.aestronglyMeasurable
  rw [variance_eq_integral hg.aemeasurable] at h
  simpa using h

private theorem mb_jensen {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] {g : Y → ℝ} (hg : MemLp g 2 ν) :
    (∫ y, g y ∂ν)^2 ≤ ∫ y, (g y)^2 ∂ν := by
  have h := variance_nonneg g ν
  rw [variance_eq_sub hg] at h
  simp only [Pi.pow_apply] at h
  linarith

private theorem mb_abs_int_le {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] {g : Y → ℝ} {C : ℝ} (hg : ∀ y, |g y| ≤ C) :
    |∫ y, g y ∂ν| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := g) (C := C)
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hg y)
  simpa [Real.norm_eq_abs] using h

private theorem mb_memLp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {a : Ω → ℝ} (ha : Measurable a) {C : ℝ} (hC : ∀ ω, |a ω| ≤ C) :
    MemLp a 2 P :=
  MemLp.of_bound ha.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

private theorem mb_slice {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {F : X → Y → ℝ} (h : Measurable (Function.uncurry F)) (z : X) : Measurable (F z) :=
  h.comp measurable_prodMk_left

private theorem mb_shorten {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {a p : Ω → ℝ} (ha : Measurable a) (hp : Measurable p)
    {Ca Cp : ℝ} (haC : ∀ ω, |a ω| ≤ Ca) (hpC : ∀ ω, |p ω| ≤ Cp) {R : ℝ} (hR : 0 ≤ R)
    (hA : R < Real.sqrt (∫ ω, (p ω)^2 ∂P) → ∫ ω, (a ω)^2 ∂P ≤ R^2) :
    (∫ ω, (a ω - (if Real.sqrt (∫ ω, (p ω)^2 ∂P) ≤ R then 1
        else R / Real.sqrt (∫ ω, (p ω)^2 ∂P)) * p ω)^2 ∂P) ≤
      4 * ∫ ω, (a ω - p ω)^2 ∂P := by
  have ma := mb_memLp P ha haC
  have mp := mb_memLp P hp hpC
  have me : MemLp (fun ω => a ω - p ω) 2 P := ma.sub mp
  have hI0 : 0 ≤ ∫ ω, (a ω - p ω)^2 ∂P := integral_nonneg fun _ => sq_nonneg _
  set b := Real.sqrt (∫ ω, (p ω)^2 ∂P) with hbdef
  by_cases hb : b ≤ R
  · simp only [hb, ite_true, one_mul]
    linarith
  simp only [hb, ite_false]
  have hlt : R < b := lt_of_not_ge hb
  have hbpos : 0 < b := lt_of_le_of_lt hR hlt
  have hA2 := hA hlt
  set c := R / b with hc
  set I := ∫ ω, (a ω - p ω)^2 ∂P with hIdef
  have hp2 : ∫ ω, (p ω)^2 ∂P = b^2 := (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm

  have hstep1 : (∫ ω, (a ω - c * p ω)^2 ∂P) ≤ 2 * I + (2 * (1 - c)^2) * b^2 := by
    have hL : Integrable (fun ω => (a ω - c * p ω)^2) P :=
      (show MemLp (fun ω => a ω - c * p ω) 2 P from ma.sub (mp.const_mul c)).integrable_sq
    have hE : Integrable (fun ω => (a ω - p ω)^2) P := me.integrable_sq
    have hP : Integrable (fun ω => (p ω)^2) P := mp.integrable_sq
    have hR' : Integrable (fun ω => 2 * (a ω - p ω)^2 + (2 * (1 - c)^2) * (p ω)^2) P :=
      (hE.const_mul 2).add (hP.const_mul _)
    calc (∫ ω, (a ω - c * p ω)^2 ∂P)
        ≤ ∫ ω, 2 * (a ω - p ω)^2 + (2 * (1 - c)^2) * (p ω)^2 ∂P := by
          refine integral_mono hL hR' fun ω => ?_
          nlinarith [sq_nonneg ((a ω - p ω) - (1 - c) * p ω)]
      _ = 2 * I + (2 * (1 - c)^2) * b^2 := by
          rw [integral_add (hE.const_mul 2) (hP.const_mul _), integral_const_mul,
            integral_const_mul, hp2]

  set A2 := ∫ ω, (a ω)^2 ∂P with hA2def
  have hA0 : 0 ≤ A2 := integral_nonneg fun _ => sq_nonneg _
  have hcs := SKUpper.W.K_III_8V3_recovery_2_126c0a31cbdb.cs_bound P a
    (fun ω => a ω - p ω) ma me
  have hexp : b^2 = A2 - 2 * (∫ ω, a ω * (a ω - p ω) ∂P) + I := by
    have h1 : Integrable (fun ω => (a ω)^2) P := ma.integrable_sq
    have h2 : Integrable (fun ω => a ω * (a ω - p ω)) P := by
      refine Integrable.of_bound (ha.mul (ha.sub hp)).aestronglyMeasurable (Ca * (Ca + Cp))
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (haC ω) ((abs_sub _ _).trans (add_le_add (haC ω) (hpC ω)))
        (abs_nonneg _) ((abs_nonneg _).trans (haC ω))
    have h3 : Integrable (fun ω => (a ω - p ω)^2) P := me.integrable_sq
    rw [← hp2]
    have hpt : (fun ω => (p ω)^2) =
        fun ω => (a ω)^2 - 2 * (a ω * (a ω - p ω)) + (a ω - p ω)^2 := by
      funext ω; ring
    rw [hpt, integral_add ?_ h3, integral_sub h1 (h2.const_mul 2), integral_const_mul]
    exact h1.sub (h2.const_mul 2)
  have hsA : Real.sqrt A2 ≤ R := by
    calc Real.sqrt A2 ≤ Real.sqrt (R^2) := Real.sqrt_le_sqrt hA2
      _ = R := Real.sqrt_sq hR
  have hsA2 : (Real.sqrt A2)^2 = A2 := Real.sq_sqrt hA0
  have hsI2 : (Real.sqrt I)^2 = I := Real.sq_sqrt hI0
  have hsA0 := Real.sqrt_nonneg A2
  have hsI0 := Real.sqrt_nonneg I
  have hmink : b ≤ Real.sqrt A2 + Real.sqrt I := by
    have hcs' : -(2 * (∫ ω, a ω * (a ω - p ω) ∂P)) ≤ 2 * (Real.sqrt A2 * Real.sqrt I) := by
      have := neg_abs_le (∫ ω, a ω * (a ω - p ω) ∂P)
      linarith
    have hsq : b^2 ≤ (Real.sqrt A2 + Real.sqrt I)^2 := by nlinarith
    nlinarith
  have hbR : (1 - c) * b = b - R := by
    rw [hc]; field_simp
  have hbI : (b - R)^2 ≤ I := by
    have h0 : 0 ≤ b - R := by linarith
    have h1 : b - R ≤ Real.sqrt I := by linarith
    nlinarith
  calc (∫ ω, (a ω - c * p ω)^2 ∂P) ≤ 2 * I + (2 * (1 - c)^2) * b^2 := hstep1
    _ = 2 * I + 2 * ((1 - c) * b)^2 := by ring
    _ ≤ 4 * I := by rw [hbR]; linarith

private theorem mb_side (D : Trial) {j : ℕ} (t : JointTimes j) (G : JointTest j D.N) :
    Measurable (fun ω : Sample D => jointSideAverage D t G ω) ∧
    (∀ ω : Sample D, |jointSideAverage D t G ω| ≤ ∑ v, |G v|) ∧
    ∀ ω : Sample D, (jointSideAverage D t G ω)^2 ≤
      jointSideAverage D t (fun v => (G v)^2) ω := by
  let S := comb (jointPast t.1)
  let _ := S.trialSideKernel_markov D
  let _ := CompactShape.forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  have hC : ∀ v, |G v| ≤ ∑ v', |G v'| := fun v =>
    Finset.single_le_sum (f := fun v' => |G v'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
  let g : Heat.Spine.SideOutcome D.N S → ℝ := fun y =>
    G (fun o => Heat.Spine.readSideName D S y (.inl o))
  have hg : Measurable g := measurable_of_finite g
  refine ⟨?_, ?_, ?_⟩
  · change Measurable (fun ω : Sample D => ∫ y, g y ∂S.trialSideKernel D ω)
    exact ((hg.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
      (κ := S.trialSideKernel D)).measurable
  · intro ω
    change |∫ y, g y ∂S.trialSideKernel D ω| ≤ _
    exact mb_abs_int_le _ fun y => hC _
  · intro ω
    change (∫ y, g y ∂S.trialSideKernel D ω)^2 ≤ ∫ y, (g y)^2 ∂S.trialSideKernel D ω
    exact mb_jensen _ (MemLp.of_bound hg.aestronglyMeasurable (∑ v', |G v'|)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hC _))

private theorem mb_abs_jointExpect_le (D : Trial) (ht : 0 < D.ρ) {O : Type}
    (T : CompactTree (Name O)) (G : (O → Configuration D.N) → ℝ) {C : ℝ}
    (hG : ∀ w, |G w| ≤ C) : |jointExpect D ht T G| ≤ C := by
  unfold jointExpect CompactTree.namedEval
  let _ := CompactShape.spinLaw_probability (Thermal.trialCompleted D ht) D.profile.val D.s
    (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2
  dsimp only
  exact mb_abs_int_le _ fun σ => hG _

private theorem mb_slot_bound (D : Trial) {H : ℝ} (hH : 0 ≤ H) (W : ℝ) (cl : Bool)
    (q : Level) {y : ℝ} (hy : |y| ≤ 4) :
    |shortGrowthSlot D H W cl q y| ≤ 2 + 4 * |W|⁻¹ := by
  have hK : 0 ≤ 4 * |W|⁻¹ := by positivity
  cases cl
  · simp only [shortGrowthSlot, Bool.false_eq_true, ite_false]
    rw [abs_div, div_eq_mul_inv]
    have := mul_le_mul_of_nonneg_right hy (inv_nonneg.mpr (abs_nonneg W))
    linarith
  · simp only [shortGrowthSlot, ite_true]
    have hc : |SKUpper.clip H y| ≤ H := by
      unfold SKUpper.clip
      exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hm : |clipMeanAt D H q| ≤ H :=
      SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.absint_le D H (pairClipAt_abs_le D hH q)
    rcases hH.eq_or_lt with h0 | hpos
    · rw [← h0, div_zero, abs_zero]
      linarith
    · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      have := abs_sub (SKUpper.clip H y) (clipMeanAt D H q)
      nlinarith

private theorem mb_read_bound (D : Trial) {N : ℕ} (hN : 0 < N) (σ τ : Configuration N)
    (q : Level) : |overlap N σ τ - expectedSelfOverlap D q| ≤ 4 := by
  have h1 := abs_vectorOverlap_le_one hN σ τ
  have h2 := SKSharp.Path.mean01 D q
  have h3 : |expectedSelfOverlap D q| ≤ 1 := (abs_of_nonneg h2.1).trans_le h2.2
  linarith [abs_sub (overlap N σ τ) (expectedSelfOverlap D q)]

private theorem mb_fold_bound {D : Trial} (ht : 0 < D.ρ) {h n : ℕ} (x : JointTimes h)
    (seed : ℕ) (clipped : Bool) {H : ℝ} (hH : 0 ≤ H) (W L : ℝ) (l : List (Fin h)) :
    ∀ (t : JointTest h D.N × JointTest h n × (Sample D → ℝ)) (B : ℝ), 0 ≤ B →
    (∀ w, |t.1 w| ≤ B) → (∀ p, |t.2.2 p| ≤ B) →
    (∀ w, |(l.foldl (fun (a : JointTest h D.N × JointTest h n × (Sample D → ℝ)) (i : Fin h) =>
      let c := if i.val < seed then 0 else jointExpect D ht (jointTree x) a.1
      (fun w => (a.1 w - c) * shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
          (overlap D.N (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (x.1 i)),
       fun w => (a.2.1 w - c) * SKUpper.clip L (shortGrowthSlot D H W
          (clipped && decide (i.val = 0)) (x.1 i)
          (overlap n (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (x.1 i))),
       fun p => (a.2.2 p - c) * shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
          (rawPlanted D (x.1 i) p))) t).1 w| ≤ B * (2 * (2 + 4 * |W|⁻¹))^l.length) ∧
    (∀ p, |(l.foldl (fun (a : JointTest h D.N × JointTest h n × (Sample D → ℝ)) (i : Fin h) =>
      let c := if i.val < seed then 0 else jointExpect D ht (jointTree x) a.1
      (fun w => (a.1 w - c) * shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
          (overlap D.N (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (x.1 i)),
       fun w => (a.2.1 w - c) * SKUpper.clip L (shortGrowthSlot D H W
          (clipped && decide (i.val = 0)) (x.1 i)
          (overlap n (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (x.1 i))),
       fun p => (a.2.2 p - c) * shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
          (rawPlanted D (x.1 i) p))) t).2.2 p| ≤ B * (2 * (2 + 4 * |W|⁻¹))^l.length) := by
  have hK : 0 ≤ 2 + 4 * |W|⁻¹ := by positivity
  induction l with
  | nil =>
    intro t B _ h1 h3
    simp only [List.foldl_nil, List.length_nil, pow_zero, mul_one]
    exact ⟨h1, h3⟩
  | cons i l ih =>
    intro t B hB h1 h3
    simp only [List.foldl_cons, List.length_cons]
    set c : ℝ := if i.val < seed then 0 else jointExpect D ht (jointTree x) t.1 with hcdef
    have hc : |c| ≤ B := by
      rw [hcdef]
      split_ifs
      · simpa using hB
      · exact mb_abs_jointExpect_le D ht _ _ h1
    have hB' : 0 ≤ B * (2 * (2 + 4 * |W|⁻¹)) := by positivity
    rw [pow_succ', ← mul_assoc]
    refine ih _ (B * (2 * (2 + 4 * |W|⁻¹))) hB' ?_ ?_
    · intro w
      dsimp only
      rw [abs_mul]
      have hs := mb_slot_bound D hH W (clipped && decide (i.val = 0)) (x.1 i)
        (mb_read_bound D D.positiveSize (w (some i, false)) (w (some i, true)) (x.1 i))
      have hd : |t.1 w - c| ≤ 2 * B := (abs_sub _ _).trans (by linarith [h1 w])
      calc |t.1 w - c| * |shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
            (overlap D.N (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (x.1 i))|
          ≤ (2 * B) * (2 + 4 * |W|⁻¹) := mul_le_mul hd hs (abs_nonneg _) (by linarith)
        _ = B * (2 * (2 + 4 * |W|⁻¹)) := by ring
    · intro p
      dsimp only
      rw [abs_mul]
      have hs := mb_slot_bound D hH W (clipped && decide (i.val = 0)) (x.1 i)
        (rawPlanted_bound D (x.1 i) p)
      have hd : |t.2.2 p - c| ≤ 2 * B := (abs_sub _ _).trans (by linarith [h3 p])
      calc |t.2.2 p - c| * |shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
            (rawPlanted D (x.1 i) p)|
          ≤ (2 * B) * (2 + 4 * |W|⁻¹) := mul_le_mul hd hs (abs_nonneg _) (by linarith)
        _ = B * (2 * (2 + 4 * |W|⁻¹)) := by ring

private theorem mb_views_bound (D : Trial) (ht : 0 < D.ρ) {h : ℕ} (x : JointTimes h)
    (n seed : ℕ) (clipped : Bool) {H : ℝ} (hH : 0 ≤ H) (W L : ℝ) (p : Sample D) :
    |(shortGrowthViews D ht x n seed clipped false H W L).2.2 p| ≤
      (2 * (2 + 4 * |W|⁻¹))^h := by
  have key := (mb_fold_bound (n := n) ht x seed clipped hH W L (List.finRange h)
    (fun _ => 1, fun _ => 1, fun _ => 1) 1 zero_le_one (by simp) (by simp)).2 p
  rw [List.length_finRange, one_mul] at key
  unfold shortGrowthViews
  simpa using key

private theorem mb_planted_bound {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ z p, |Motion.planted u f w z p| ≤ U := by
  have hr : 0 ≤ x.r := by
    show 0 ≤ radius x.D.N
    unfold SKSharp.radius
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hA : 0 ≤ x.A := le_trans zero_le_one x.one
  have hH : 0 ≤ x.H := by
    show 0 ≤ x.r * x.A ^ (1/250:ℝ)
    exact mul_nonneg hr (Real.rpow_nonneg hA _)
  refine ⟨(2 * (2 + 4 * |x.W|⁻¹))^(u.len w), by positivity, fun z p => ?_⟩
  unfold Motion.planted
  split_ifs
  · exact mb_views_bound x.D f.ht.1 (u.lower w z) f.m u.seed u.clip hH x.W _ p
  · simp only [abs_zero]
    positivity

private theorem mb_partition_transfer {T : Type} [MeasurableSpace T] (D : Trial)
    (χ : Measure T) (F : T → Sample D → ℝ) (c : T → ℝ) (hc : Measurable c)
    (hc0 : ∀ z, 0 ≤ c z) (hc1 : ∀ z, c z ≤ 1) (m seed j k : ℕ) (clipped : Bool)
    (hjk : j ≤ k) (hρ : 0 < D.ρ)
    (hrow : Measurable (Function.uncurry (fun z p => c z * F z p)))
    (h : ShortGrowthPartitionAt D χ F m seed j clipped) :
    ShortGrowthPartitionAt D χ (fun z p => c z * F z p) m seed k clipped := by
  unfold ShortGrowthPartitionAt at h ⊢
  dsimp only at h ⊢
  refine ⟨hrow, ?_⟩
  intro I _ η hη hle a ha haB
  obtain ⟨h1, h2, h3⟩ := h.2 I η hη hle (fun i z => a i z * c z) (fun i => (ha i).mul hc)
    (fun i z => by
      rw [abs_mul, abs_of_nonneg (hc0 z)]
      exact (mul_le_mul (haB i z) (hc1 z) (hc0 z) zero_le_one).trans_eq (mul_one 1))
  have he : ∀ (s : ℝ) i z p, a i z * c z * (s * F z p) = a i z * (s * (c z * F z p)) := by
    intros; ring
  simp only [he] at h1 h2 h3
  refine ⟨h1, h2, h3.trans ?_⟩
  have hM : 0 < clockMass D.N D.β D.ρ := by
    change 0 < (D.N : ℝ) * (D.β^2 * D.ρ)
    exact mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (sq_pos_of_pos D.positiveBeta) hρ)
  have hp : Sides.price m j ≤ Sides.price m k := by
    unfold Sides.price
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hjk)
  gcongr

public theorem MovingBounded : SKSharp.MovingBoundedStatement := by
  intro expand Z _ s j
  filter_upwards [Filter.eventually_ge_atTop j] with k hk
  filter_upwards with n
  intro x hx u hu f w hw hdata
  obtain ⟨hcharts, hraw⟩ := hdata
  obtain ⟨hMarks, hStage⟩ := hcharts
  have hOT : OrderedTraceStatement := expand.2.2.2.2
  have hSR : SpineReadoutStatement := expand.2.2.1
  have hρ : 0 < x.D.ρ := f.ht.1
  have hN2 : 2 ≤ x.D.N := by have := f.size; have := f.hm; omega
  have hV : VarianceClockMassTransport x.D := x.geometry.2.2.1
  have hP : IsProbabilityMeasure (physicalLaw x.D) :=
    vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hfm := mb_row_meas u f w hMarks hraw.partition hOT
  have hpm : Measurable (Function.uncurry (Motion.planted u f w)) := hraw.partition.1
  have hcm := mb_cap_meas u f w hMarks hraw.partition hOT
  have hrowm : Measurable (Function.uncurry (Motion.row u f w)) :=
    (hcm.comp measurable_fst).mul hpm
  obtain ⟨U, hU0, hU⟩ := mb_planted_bound u f w
  have hpj : Sides.price w.length j ≤ Sides.price w.length k := by
    unfold Sides.price
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hk)
  show Motion.Bounded u f w k
  refine ⟨hfm, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨|Motion.scale u w| * U, mul_nonneg (abs_nonneg _) hU0, fun z p => ?_⟩
    obtain ⟨hc0, hc1, -⟩ := mb_cap_bounds u f w z
    show |Motion.scale u w * (Motion.cap u f w z * Motion.planted u f w z p)| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) hc1).trans (hU z p)) (abs_nonneg _)
  ·
    filter_upwards [hraw.price] with z hz
    have hc := mb_center_le (physicalLaw x.D) (g := Motion.F u f w z)
      (mb_slice hfm z)
    show (∫ p, (Motion.F u f w z p - ∫ v, Motion.F u f w z v ∂physicalLaw x.D)^2
      ∂physicalLaw x.D) ≤ _
    refine hc.trans ?_
    have hFsq : (fun p => (Motion.F u f w z p)^2) = fun p =>
        (Motion.scale u w * Motion.cap u f w z)^2 * (Motion.planted u f w z p)^2 := by
      funext p
      simp only [Motion.F, Motion.row]
      ring
    rw [hFsq, integral_const_mul]
    obtain ⟨hc0, -, hcb⟩ := mb_cap_bounds u f w z
    have hb2 : (∫ p, (Motion.planted u f w z p)^2 ∂physicalLaw x.D) =
        (Real.sqrt (∫ p, (Motion.planted u f w z p)^2 ∂physicalLaw x.D))^2 :=
      (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
    rw [hb2]
    have hcb' : (Motion.cap u f w z *
        Real.sqrt (∫ p, (Motion.planted u f w z p)^2 ∂physicalLaw x.D))^2 ≤
        (Sides.price w.length k)^2 :=
      pow_le_pow_left₀ (mul_nonneg hc0 (Real.sqrt_nonneg _)) (hcb.trans (hz.trans hpj)) 2
    show _ ≤ (Sides.price w.length k * Motion.scale u w)^2
    calc (Motion.scale u w * Motion.cap u f w z)^2 *
          (Real.sqrt (∫ p, (Motion.planted u f w z p)^2 ∂physicalLaw x.D))^2
        = (Motion.scale u w)^2 * (Motion.cap u f w z *
          Real.sqrt (∫ p, (Motion.planted u f w z p)^2 ∂physicalLaw x.D))^2 := by ring
      _ ≤ (Motion.scale u w)^2 * (Sides.price w.length k)^2 :=
          mul_le_mul_of_nonneg_left hcb' (sq_nonneg _)
      _ = (Sides.price w.length k * Motion.scale u w)^2 := by ring
  ·
    exact mb_partition_transfer x.D u.χ (Motion.planted u f w) (Motion.cap u f w) hcm
      (fun z => (mb_cap_bounds u f w z).1) (fun z => (mb_cap_bounds u f w z).2.1)
      w.length u.seed j k u.clip hk hρ hrowm hraw.partition
  ·
    refine (hraw.error.scale (by norm_num : (0:ℝ) ≤ 4)).mono ?_
    filter_upwards [hMarks.2.2.2.2, hraw.ignores] with z hz hign
    obtain ⟨hdom, -, -⟩ := hz
    obtain ⟨hsm, hsb, hsj⟩ := mb_side x.D (u.lower w z) (u.raw f w z)
    obtain ⟨hsm2, hsb2, -⟩ := mb_side x.D (u.lower w z) (fun v => (u.raw f w z v)^2)
    have hign2 : IgnoresMovingPair (D := x.D) (fun v => (u.raw f w z v)^2)
        (none, false) (none, true) := fun a b hab => by
      simp only
      rw [hign a b hab]
    obtain ⟨-, hY, -⟩ := hSR x.D f.ht hN2 f.hc hV (u.len w) (u.lower w z) hdom
      (fun v => (u.raw f w z v)^2) hign2
    have hY' : jointExpect x.D f.ht.1 (jointTree (u.lower w z)) (fun v => (u.raw f w z v)^2) =
        ∫ ω, jointSideAverage x.D (u.lower w z) (fun v => (u.raw f w z v)^2) ω
          ∂physicalLaw x.D :=
      hY.trans (Thermal.integralCompletion (physicalLaw x.D) hsm2)
    have hJ0 : ∀ ω : Sample x.D,
        0 ≤ jointSideAverage x.D (u.lower w z) (fun v => (u.raw f w z v)^2) ω :=
      fun ω => (sq_nonneg _).trans (hsj ω)
    have hrms : Motion.rms u f w z = Real.sqrt (jointExpect x.D f.ht.1 (jointTree (u.lower w z))
        (fun v => (u.raw f w z v)^2)) := by
      unfold Motion.rms
      simp only [hdom, ↓reduceIte]
    have hA : (∫ ω, (Motion.actual u f w z ω)^2 ∂physicalLaw x.D) ≤ (Motion.rms u f w z)^2 := by
      rw [hrms, Real.sq_sqrt (by rw [hY']; exact integral_nonneg hJ0), hY']
      have i1 : Integrable (fun ω : Sample x.D => (Motion.actual u f w z ω)^2)
          (physicalLaw x.D) := (mb_memLp (physicalLaw x.D) hsm hsb).integrable_sq
      have i2 : Integrable (fun ω : Sample x.D =>
          jointSideAverage x.D (u.lower w z) (fun v => (u.raw f w z v)^2) ω)
          (physicalLaw x.D) := (mb_memLp (physicalLaw x.D) hsm2 hsb2).integrable one_le_two
      exact integral_mono i1 i2 fun ω => hsj ω
    have key := mb_shorten (physicalLaw x.D) (a := fun ω : Sample x.D => Motion.actual u f w z ω)
      (p := Motion.planted u f w z) hsm (mb_slice hpm z) hsb (fun p => hU z p)
      (mb_rms_nonneg u f w z) (fun _ => hA)
    exact key

end

end SKSharp.Short.Proofs
