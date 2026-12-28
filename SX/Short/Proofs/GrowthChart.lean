module
public import SX.Short.Statements.GrowthBlocks

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology

open UpperFlank BudgetScale Heat Heat.CompactRow Heat.Spine Heat.Sites Heat.MarkedNames Cavity

noncomputable section

private theorem take_step {α β : Type} (f : β → α → β) (init : β) (l : List α) (k : ℕ)
    (hk : k < l.length) :
    (l.take (k + 1)).foldl f init = f ((l.take k).foldl f init) (l[k]'hk) := by
  have h1 : l.take (k + 1) = l.take k ++ [l[k]'hk] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk]
    rfl
  rw [h1, List.foldl_append]
  rfl

private theorem clip_meas (b : ℝ) : Measurable (SKUpper.clip b) := by
  unfold SKUpper.clip
  exact measurable_const.max (measurable_const.min measurable_id)

private theorem slot_meas (D : Trial) (hρ : 0 < D.ρ) (H W : ℝ) (b : Bool) :
    Measurable (fun x : Level × ℝ => SKSharp.shortGrowthSlot D H W b x.1 x.2) := by
  cases b
  · show Measurable (fun x : Level × ℝ => x.2 / W)
    exact measurable_snd.div_const W
  · show Measurable (fun x : Level × ℝ =>
      (SKUpper.clip H x.2 - SKSharp.UpperFlank.clipMeanAt D H x.1) / H)
    exact (((clip_meas H).comp measurable_snd).sub
      ((SKSharp.UpperFlank.clipMeanAt_measurable D hρ H).comp measurable_fst)).div_const H

private theorem expected_cont (D : Trial) : Continuous (expectedSelfOverlap D) :=
  QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D)

private theorem meas_forall {X : Type*} [MeasurableSpace X] {ι : Type*} [Finite ι]
    {P : ι → X → Prop} (hP : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | ∀ i, P i x} := by
  have e : {x | ∀ i, P i x} = ⋂ i, {x | P i x} := by
    ext x
    simp
  rw [e]
  exact MeasurableSet.iInter hP

private theorem meas_imp {X : Type*} [MeasurableSpace X] (c : Prop) {Q : X → Prop}
    (hQ : MeasurableSet {x | Q x}) : MeasurableSet {x | c → Q x} := by
  by_cases hc : c
  · simpa [hc] using hQ
  · simp [hc]

private theorem jointDomain_meas (D : Trial) (j : ℕ) :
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
  · refine meas_forall fun i => meas_forall fun k => meas_imp _ ?_
    exact measurableSet_le ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply k).comp measurable_fst)
  · refine meas_forall fun i => ?_
    exact measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_snd
  · refine meas_forall fun i => ?_
    exact hA.preimage ((measurable_pi_apply i).comp measurable_fst)
  · exact hA.preimage measurable_snd

private theorem ev_meas {Z : Type*} [MeasurableSpace Z] (D : Trial) (ht : 0 < D.ρ) (j : ℕ)
    (hC : ContinuousOn (fun z : JointTimes j × JointTest j D.N => jointExpect D ht (jointTree z.1) z.2)
      (jointDomain D j (· ≤ ·) ×ˢ univ))
    {Y : Z → JointTimes j} {G : Z → JointTest j D.N} (hY : Measurable Y) (hG : Measurable G) :
    Measurable (fun z => if Y z ∈ jointDomain D j (· ≤ ·) then
      jointExpect D ht (jointTree (Y z)) (G z) else 0) := by
  have hm := ContinuousOn.measurable_piecewise (g := fun _ => (0:ℝ)) hC continuousOn_const
    ((jointDomain_meas D j).prod MeasurableSet.univ)
  have h2 := hm.comp (hY.prodMk hG)
  convert h2 using 1
  funext z
  by_cases hz : Y z ∈ jointDomain D j (· ≤ ·) <;> simp [Set.piecewise, hz]

private def vstep (D : Trial) (ht : 0 < D.ρ) {h : ℕ} (x : JointTimes h) (n seed : ℕ)
    (clipped : Bool) (H W L : ℝ)
    (a : JointTest h D.N × JointTest h n × (Sample D → ℝ)) (i : Fin h) :
    JointTest h D.N × JointTest h n × (Sample D → ℝ) :=
  let c := if i.val < seed then 0 else jointExpect D ht (jointTree x) a.1
  let slot : ℝ → ℝ := shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
  let read (N : ℕ) (w : JointName h → Configuration N) : ℝ :=
    overlap N (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (x.1 i)
  (fun w => (a.1 w - c) * slot (read D.N w),
   fun w => (a.2.1 w - c) * SKUpper.clip L (slot (read n w)),
   fun p => (a.2.2 p - c) * slot (rawPlanted D (x.1 i) p))

private def vfold (D : Trial) (ht : 0 < D.ρ) {h : ℕ} (x : JointTimes h) (n seed : ℕ)
    (clipped : Bool) (H W L : ℝ) (k : ℕ) :
    JointTest h D.N × JointTest h n × (Sample D → ℝ) :=
  ((List.finRange h).take k).foldl (vstep D ht x n seed clipped H W L)
    (fun _ => 1, fun _ => 1, fun _ => 1)

private theorem vfold_succ {D : Trial} {h n : ℕ} (ht : 0 < D.ρ) (x : JointTimes h) (seed : ℕ)
    (cl : Bool) (H W L : ℝ) (k : ℕ) (hk : k < h) :
    vfold D ht x n seed cl H W L (k + 1) =
      vstep D ht x n seed cl H W L (vfold D ht x n seed cl H W L k) ⟨k, hk⟩ := by
  unfold vfold
  rw [take_step _ _ _ _ (by simpa using hk), List.getElem_finRange]
  rfl

private theorem views_fst {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) :
    w.full z = fun t => (vfold R.D w.ht.1 (w.times z) w.n w.seed w.clipped R.H R.W R.L w.h).1 t
      - (if w.centered then jointExpect R.D w.ht.1 (jointTree (w.times z))
          (vfold R.D w.ht.1 (w.times z) w.n w.seed w.clipped R.H R.W R.L w.h).1 else 0) := by
  have e : (List.finRange w.h).take w.h = List.finRange w.h := by simp
  unfold GrowthInput.full GrowthInput.view shortGrowthViews vfold
  rw [e]
  rfl

private theorem views_thd {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) :
    w.planted z = fun q => (vfold R.D w.ht.1 (w.times z) w.n w.seed w.clipped R.H R.W R.L w.h).2.2 q
      - (if w.centered then jointExpect R.D w.ht.1 (jointTree (w.times z))
          (vfold R.D w.ht.1 (w.times z) w.n w.seed w.clipped R.H R.W R.L w.h).1 else 0) := by
  have e : (List.finRange w.h).take w.h = List.finRange w.h := by simp
  unfold GrowthInput.planted GrowthInput.view shortGrowthViews vfold
  rw [e]
  rfl

private theorem pt_succ {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (k : ℕ) (hk : k < w.h) (t : JointName w.h → Configuration R.D.N) :
    w.partialTest z (k + 1) t = (w.partialTest z k t -
      (if k < w.seed then 0 else w.ev z (w.partialTest z k))) * w.oldSlot z ⟨k, hk⟩ t := by
  unfold GrowthInput.partialTest
  rw [take_step _ _ _ _ (by simpa using hk), List.getElem_finRange]
  rfl

private theorem vfold_zero_fst {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (k : ℕ) (hk : k ≤ w.h) :
    (vfold R.D w.ht.1 (w.times z) w.n w.seed w.clipped R.H R.W R.L k).1 =
      w.partialTest z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < w.h := hk
    have ih' := ih (by omega)
    rw [vfold_succ w.ht.1 (w.times z) w.seed w.clipped R.H R.W R.L k hk']
    funext t
    rw [pt_succ w z k hk' t]
    simp only [vstep]
    rw [ih']
    rfl

private theorem third_succ {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (k : ℕ) (hk : k < w.h) (q : Sample R.D) :
    (vfold R.D w.ht.1 (w.times z) w.n w.seed w.clipped R.H R.W R.L (k + 1)).2.2 q =
      ((vfold R.D w.ht.1 (w.times z) w.n w.seed w.clipped R.H R.W R.L k).2.2 q -
        (if k < w.seed then 0 else jointExpect R.D w.ht.1 (jointTree (w.times z))
          (vfold R.D w.ht.1 (w.times z) w.n w.seed w.clipped R.H R.W R.L k).1)) *
      shortGrowthSlot R.D R.H R.W (w.flag ⟨k, hk⟩) ((w.times z).1 ⟨k, hk⟩)
        (rawPlanted R.D ((w.times z).1 ⟨k, hk⟩) q) := by
  rw [vfold_succ w.ht.1 (w.times z) w.seed w.clipped R.H R.W R.L k hk]
  rfl

private theorem times_meas {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (hmk : ∀ a, R.active a → Measurable (R.mark a)) : Measurable w.times :=
  Measurable.prodMk (measurable_pi_iff.mpr fun i => hmk _ (w.active i)) (hmk _ w.current)

private theorem oldSlot_meas {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (hT : Measurable w.times) (i : Fin w.h) (t : JointName w.h → Configuration R.D.N) :
    Measurable (fun z => w.oldSlot z i t) := by
  have hq : Measurable (fun z => (w.times z).1 i) := (measurable_pi_apply i).comp hT.fst
  have hu : Measurable (fun z => overlap R.D.N (t (some i, false)) (t (some i, true)) -
      expectedSelfOverlap R.D ((w.times z).1 i)) :=
    measurable_const.sub ((expected_cont R.D).measurable.comp hq)
  exact (slot_meas R.D w.ht.1 R.H R.W (w.flag i)).comp (hq.prodMk hu)

private theorem partial_meas {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (hT : Measurable w.times)
    (hC : ContinuousOn (fun z : JointTimes w.h × JointTest w.h R.D.N =>
      jointExpect R.D w.ht.1 (jointTree z.1) z.2) (w.weak ×ˢ univ)) :
    ∀ k, k ≤ w.h →
      (∀ t, Measurable (fun z => if w.times z ∈ w.weak then w.partialTest z k t else 0)) ∧
      Measurable (fun z => if w.times z ∈ w.weak then w.ev z (w.partialTest z k) else 0) := by
  have hS : MeasurableSet {z | w.times z ∈ w.weak} := hT (jointDomain_meas R.D w.h)
  have M2 : ∀ k, k ≤ w.h →
      (∀ t, Measurable (fun z => if w.times z ∈ w.weak then w.partialTest z k t else 0)) →
      Measurable (fun z => if w.times z ∈ w.weak then w.ev z (w.partialTest z k) else 0) := by
    intro k _ hM1
    have hG : Measurable (fun z => fun t => if w.times z ∈ w.weak then w.partialTest z k t else 0) :=
      measurable_pi_iff.mpr hM1
    have key := ev_meas R.D w.ht.1 w.h hC hT hG
    convert key using 1
    funext z
    by_cases hz : w.times z ∈ w.weak <;> simp [hz, GrowthInput.ev, GrowthInput.law]
  intro k
  induction k with
  | zero =>
    intro _
    have h1 : ∀ t, Measurable (fun z => if w.times z ∈ w.weak then w.partialTest z 0 t else 0) := by
      intro t
      have e : (fun z => if w.times z ∈ w.weak then w.partialTest z 0 t else 0) =
          fun z => if w.times z ∈ w.weak then (1:ℝ) else 0 := rfl
      rw [e]
      exact Measurable.ite hS measurable_const measurable_const
    exact ⟨h1, M2 0 (Nat.zero_le _) h1⟩
  | succ k ih =>
    intro hk
    have hk' : k < w.h := hk
    obtain ⟨ihM1, ihM2⟩ := ih (by omega)
    have h1 : ∀ t, Measurable (fun z => if w.times z ∈ w.weak then w.partialTest z (k + 1) t else 0) := by
      intro t
      have hc : Measurable (fun z => if w.times z ∈ w.weak then
          (if k < w.seed then (0:ℝ) else w.ev z (w.partialTest z k)) else 0) := by
        by_cases hks : k < w.seed
        · have e : (fun z => if w.times z ∈ w.weak then
              (if k < w.seed then (0:ℝ) else w.ev z (w.partialTest z k)) else 0) =
              fun _ => (0:ℝ) := by
            funext z
            by_cases hz : w.times z ∈ w.weak <;> simp [hz, hks]
          rw [e]
          exact measurable_const
        · have e : (fun z => if w.times z ∈ w.weak then
              (if k < w.seed then (0:ℝ) else w.ev z (w.partialTest z k)) else 0) =
              fun z => if w.times z ∈ w.weak then w.ev z (w.partialTest z k) else 0 := by
            funext z
            by_cases hz : w.times z ∈ w.weak <;> simp [hz, hks]
          rw [e]
          exact ihM2
      have key : (fun z => if w.times z ∈ w.weak then w.partialTest z (k + 1) t else 0) =
          fun z => ((if w.times z ∈ w.weak then w.partialTest z k t else 0) -
            (if w.times z ∈ w.weak then (if k < w.seed then (0:ℝ) else w.ev z (w.partialTest z k))
              else 0)) * w.oldSlot z ⟨k, hk'⟩ t := by
        funext z
        by_cases hz : w.times z ∈ w.weak
        · simp only [hz, ite_true, pt_succ w z k hk' t]
        · simp [hz]
      rw [key]
      exact ((ihM1 t).sub hc).mul (oldSlot_meas w hT ⟨k, hk'⟩ t)
    exact ⟨h1, M2 (k + 1) hk h1⟩

private theorem thd_meas {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (hT : Measurable w.times)
    (hM2 : ∀ k, k ≤ w.h →
      Measurable (fun z => if w.times z ∈ w.weak then w.ev z (w.partialTest z k) else 0)) :
    ∀ k, k ≤ w.h → Measurable (fun x : p.T × Sample R.D =>
      if w.times x.1 ∈ w.weak then
        (vfold R.D w.ht.1 (w.times x.1) w.n w.seed w.clipped R.H R.W R.L k).2.2 x.2 else 0) := by
  have hTz : Measurable (fun x : p.T × Sample R.D => w.times x.1) := hT.comp measurable_fst
  have hS : MeasurableSet {x : p.T × Sample R.D | w.times x.1 ∈ w.weak} :=
    hTz (jointDomain_meas R.D w.h)
  intro k
  induction k with
  | zero =>
    intro _
    have e : ∀ x : p.T × Sample R.D,
        (vfold R.D w.ht.1 (w.times x.1) w.n w.seed w.clipped R.H R.W R.L 0).2.2 x.2 = 1 :=
      fun _ => rfl
    simp only [e]
    exact Measurable.ite hS measurable_const measurable_const
  | succ k ih =>
    intro hk
    have hk' : k < w.h := hk
    have ih' := ih (by omega)
    have hq : Measurable (fun x : p.T × Sample R.D => (w.times x.1).1 ⟨k, hk'⟩) :=
      (measurable_pi_apply (⟨k, hk'⟩ : Fin w.h)).comp hTz.fst
    have hr : Measurable (fun x : p.T × Sample R.D =>
        Function.uncurry (rawPlanted R.D) ((w.times x.1).1 ⟨k, hk'⟩, x.2)) :=
      (rawPlanted_joint R.D).comp (hq.prodMk measurable_snd)
    have hsl : Measurable (fun x : p.T × Sample R.D =>
        shortGrowthSlot R.D R.H R.W (w.flag ⟨k, hk'⟩) ((w.times x.1).1 ⟨k, hk'⟩)
          (rawPlanted R.D ((w.times x.1).1 ⟨k, hk'⟩) x.2)) :=
      (slot_meas R.D w.ht.1 R.H R.W (w.flag ⟨k, hk'⟩)).comp (hq.prodMk hr)
    have hCc : Measurable (fun x : p.T × Sample R.D => if w.times x.1 ∈ w.weak then
        (if k < w.seed then (0:ℝ) else w.ev x.1 (w.partialTest x.1 k)) else 0) := by
      by_cases hks : k < w.seed
      · have e : (fun x : p.T × Sample R.D => if w.times x.1 ∈ w.weak then
            (if k < w.seed then (0:ℝ) else w.ev x.1 (w.partialTest x.1 k)) else 0) =
            fun _ => (0:ℝ) := by
          funext x
          by_cases hx : w.times x.1 ∈ w.weak <;> simp [hx, hks]
        rw [e]
        exact measurable_const
      · have e : (fun x : p.T × Sample R.D => if w.times x.1 ∈ w.weak then
            (if k < w.seed then (0:ℝ) else w.ev x.1 (w.partialTest x.1 k)) else 0) =
            fun x => if w.times x.1 ∈ w.weak then w.ev x.1 (w.partialTest x.1 k) else 0 := by
          funext x
          by_cases hx : w.times x.1 ∈ w.weak <;> simp [hx, hks]
        rw [e]
        exact (hM2 k hk'.le).comp measurable_fst
    have key : (fun x : p.T × Sample R.D =>
        if w.times x.1 ∈ w.weak then
          (vfold R.D w.ht.1 (w.times x.1) w.n w.seed w.clipped R.H R.W R.L (k + 1)).2.2 x.2 else 0) =
        fun x => ((if w.times x.1 ∈ w.weak then
            (vfold R.D w.ht.1 (w.times x.1) w.n w.seed w.clipped R.H R.W R.L k).2.2 x.2 else 0) -
          (if w.times x.1 ∈ w.weak then
            (if k < w.seed then (0:ℝ) else w.ev x.1 (w.partialTest x.1 k)) else 0)) *
          shortGrowthSlot R.D R.H R.W (w.flag ⟨k, hk'⟩) ((w.times x.1).1 ⟨k, hk'⟩)
            (rawPlanted R.D ((w.times x.1).1 ⟨k, hk'⟩) x.2) := by
      funext x
      by_cases hx : w.times x.1 ∈ w.weak
      · simp only [hx, ite_true]
        rw [third_succ w x.1 k hk' x.2, vfold_zero_fst w x.1 k hk'.le]
      · simp [hx]
    rw [key]
    exact (ih'.sub hCc).mul hsl

private theorem cfin_meas {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (hM2 : Measurable (fun z => if w.times z ∈ w.weak then
      w.ev z (w.partialTest z w.h) else 0)) :
    Measurable (fun z => if w.times z ∈ w.weak then
      (if w.centered then w.ev z (w.partialTest z w.h) else 0) else 0) := by
  by_cases hc : w.centered = true
  · have e : (fun z => if w.times z ∈ w.weak then
        (if w.centered then w.ev z (w.partialTest z w.h) else 0) else 0) =
        fun z => if w.times z ∈ w.weak then w.ev z (w.partialTest z w.h) else 0 := by
      funext z
      by_cases hz : w.times z ∈ w.weak <;> simp [hz, hc]
    rw [e]
    exact hM2
  · have e : (fun z => if w.times z ∈ w.weak then
        (if w.centered then w.ev z (w.partialTest z w.h) else 0) else 0) = fun _ => (0:ℝ) := by
      funext z
      by_cases hz : w.times z ∈ w.weak <;> simp [hz, hc]
    rw [e]
    exact measurable_const

private theorem coeff_meas {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (hT : Measurable w.times)
    (hM2 : ∀ k, k ≤ w.h →
      Measurable (fun z => if w.times z ∈ w.weak then w.ev z (w.partialTest z k) else 0))
    (i : Fin (w.h + 1)) :
    Measurable (fun z => if w.times z ∈ w.weak then w.coeff z i else 0) := by
  have hS : MeasurableSet {z | w.times z ∈ w.weak} := hT (jointDomain_meas R.D w.h)
  have hi : i.val ≤ w.h := Nat.lt_succ_iff.mp i.isLt
  by_cases h0 : i.val = 0
  · have e : (fun z => if w.times z ∈ w.weak then w.coeff z i else 0) =
        fun z => if w.times z ∈ w.weak then (1:ℝ) else 0 := by
      funext z
      by_cases hz : w.times z ∈ w.weak <;> simp [hz, GrowthInput.coeff, h0]
    rw [e]
    exact Measurable.ite hS measurable_const measurable_const
  by_cases h1 : (i.val < w.seed ∨ (i.val = w.h ∧ w.centered = false))
  · have e : (fun z => if w.times z ∈ w.weak then w.coeff z i else 0) = fun _ => (0:ℝ) := by
      funext z
      by_cases hz : w.times z ∈ w.weak <;> simp [hz, GrowthInput.coeff, h0, h1]
    rw [e]
    exact measurable_const
  · have e : (fun z => if w.times z ∈ w.weak then w.coeff z i else 0) =
        fun z => -(if w.times z ∈ w.weak then w.ev z (w.partialTest z i.val) else 0) := by
      funext z
      by_cases hz : w.times z ∈ w.weak
      · simp only [hz, ite_true, GrowthInput.coeff, h0, h1, ite_false]
      · simp [hz]
    rw [e]
    exact (hM2 i.val hi).neg

private theorem full_meas {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (hM1 : ∀ k, k ≤ w.h →
      (∀ t, Measurable (fun z => if w.times z ∈ w.weak then w.partialTest z k t else 0)))
    (hM2 : ∀ k, k ≤ w.h →
      Measurable (fun z => if w.times z ∈ w.weak then w.ev z (w.partialTest z k) else 0))
    (t : JointName w.h → Configuration R.D.N) :
    Measurable (fun z => if w.times z ∈ w.weak then w.full z t else 0) := by
  have e : ∀ z, w.full z t = w.partialTest z w.h t -
      (if w.centered then w.ev z (w.partialTest z w.h) else 0) := by
    intro z
    rw [views_fst w z]
    simp only [vfold_zero_fst w z w.h le_rfl]
  have key : (fun z => if w.times z ∈ w.weak then w.full z t else 0) =
      fun z => (if w.times z ∈ w.weak then w.partialTest z w.h t else 0) -
        (if w.times z ∈ w.weak then (if w.centered then w.ev z (w.partialTest z w.h) else 0)
          else 0) := by
    funext z
    by_cases hz : w.times z ∈ w.weak
    · simp only [hz, ite_true, e z]
    · simp [hz]
  rw [key]
  exact (hM1 w.h le_rfl t).sub (cfin_meas w (hM2 w.h le_rfl))

private theorem zero_meas {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (hT : Measurable w.times)
    (hM2 : ∀ k, k ≤ w.h →
      Measurable (fun z => if w.times z ∈ w.weak then w.ev z (w.partialTest z k) else 0)) :
    Measurable (Function.uncurry w.zero) := by
  have hthd := thd_meas w hT hM2 w.h le_rfl
  have hcf : Measurable (fun x : p.T × Sample R.D => if w.times x.1 ∈ w.weak then
      (if w.centered then w.ev x.1 (w.partialTest x.1 w.h) else 0) else 0) :=
    (cfin_meas w (hM2 w.h le_rfl)).comp (measurable_fst (α := p.T) (β := Sample R.D))
  have key : Function.uncurry w.zero = fun x : p.T × Sample R.D =>
      (if w.times x.1 ∈ w.weak then
        (vfold R.D w.ht.1 (w.times x.1) w.n w.seed w.clipped R.H R.W R.L w.h).2.2 x.2 else 0) -
      (if w.times x.1 ∈ w.weak then
        (if w.centered then w.ev x.1 (w.partialTest x.1 w.h) else 0) else 0) := by
    funext x
    by_cases hx : w.times x.1 ∈ w.weak
    · simp only [Function.uncurry, GrowthInput.zero, hx, ite_true]
      rw [views_thd w x.1]
      simp only [vfold_zero_fst w x.1 w.h le_rfl]
    · simp [Function.uncurry, GrowthInput.zero, hx]
  rw [key]
  exact hthd.sub hcf

private theorem chart_main {p : GrowthSetup} {N : ℕ} (R : GrowthRow p N)
    (hOrd : OrderedTraceStatement) (hV : VarianceClockMassTransport R.D)
    (hmk : ∀ a, R.active a → Measurable (R.mark a)) (w : GrowthInput R) :
    Measurable w.times ∧ MeasurableSet w.weak ∧
    Measurable (fun z => if w.times z ∈ w.weak then w.full z else fun _ => (0:ℝ)) ∧
    (∀ i, Measurable (fun z => if w.times z ∈ w.weak then w.coeff z i else 0)) ∧
    Measurable (Function.uncurry w.zero) := by
  have hT : Measurable w.times := times_meas w hmk
  have hC : ContinuousOn (fun z : JointTimes w.h × JointTest w.h R.D.N =>
      jointExpect R.D w.ht.1 (jointTree z.1) z.2) (w.weak ×ˢ univ) := by
    obtain ⟨-, hC, -⟩ := hOrd R.D w.n w.hn w.hN w.ht w.hc hV w.h 3 (Finset.range 4)
      (by norm_num) (by simp)
    exact hC
  have hM := partial_meas w hT hC
  have hM1 : ∀ k, k ≤ w.h →
      (∀ t, Measurable (fun z => if w.times z ∈ w.weak then w.partialTest z k t else 0)) :=
    fun k hk => (hM k hk).1
  have hM2 : ∀ k, k ≤ w.h →
      Measurable (fun z => if w.times z ∈ w.weak then w.ev z (w.partialTest z k) else 0) :=
    fun k hk => (hM k hk).2
  refine ⟨hT, jointDomain_meas R.D w.h, ?_, fun i => coeff_meas w hT hM2 i, zero_meas w hT hM2⟩
  refine measurable_pi_iff.mpr fun t => ?_
  have e : ∀ z, (if w.times z ∈ w.weak then w.full z else fun _ => (0:ℝ)) t =
      if w.times z ∈ w.weak then w.full z t else 0 := fun z => by
    split_ifs <;> rfl
  simp only [e]
  exact full_meas w hM1 hM2 t

public theorem GrowthChart : SKSharp.GrowthChartStatement := by
  intro hOrd p j
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun N R hF => ?_
  obtain ⟨hB, -⟩ := hF
  obtain ⟨⟨hSc, hRk⟩, -⟩ := hB
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hV, -, -, -⟩ := hSc
  obtain ⟨-, -, -, -, -, -, -, -, hmk⟩ := hRk
  show ∀ w : GrowthInput R, _
  intro w
  exact chart_main R hOrd hV (fun a ha => (hmk a ha).1) w

end

end SKSharp.Short.Proofs
