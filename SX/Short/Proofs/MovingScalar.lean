module
public import SX.Short.Statements.MovingKernel
public import UActualClock

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology
open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.MarkedNames
open SKSharp.Heat.Sites SKSharp.Scalar

private theorem shortCaseMass {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    VarianceClockMassTransport x.D := by
  have hρ : hardStart x.O.N ≤ x.O.ρ := by
    rw [x.time.1, x.time.2.2.1]
    exact x.hρ
  have hN : 2 ≤ x.D.N := by
    change 2 ≤ x.O.N
    rw [x.time.1]
    exact x.size
  have hhalf : x.D.ρ ≤ 1/2 := by
    change x.O.ρ ≤ 1/2
    rw [x.time.2.2.1]
    exact x.ht
  exact (trialCenterClock x.O x.D hρ hN hhalf x.penalty).2

private theorem retime_comb {X : Type} (g : ClockLevel → ClockLevel)
    (x y : X) (p : ClockLevel) (b : Placement.Observations X) :
    (Placement.combTree x y p b).retimeClocks g =
      Placement.combTree x y (g p) (b.map fun z => (g z.1, z.2.1, z.2.2)) := by
  induction b with
  | nil => rfl
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    rw [Placement.comb_cons, List.map_cons, Placement.comb_cons]
    simp only [CompactTree.retimeClocks, CompactForest.retimeClocks, ih]
    simp [CompactTree.retimeClocks, CompactTree.twig]

private theorem comb_cut_mem {I : Type} (b : Placement.Observations I) (a : ClockLevel) :
    (Placement.comb b).cut a ∈ a :: b.map Prod.fst := by
  induction b generalizing a with
  | nil => simp [Placement.comb, Spine.cut]
  | cons y b ih =>
    obtain ⟨q, c, d⟩ := y
    have := ih q
    simp only [Placement.comb, Spine.cut, List.map_cons, List.mem_cons] at this ⊢
    tauto

private theorem comb_excludes {I : Type} (b : Placement.Observations I) (q : ClockLevel)
    (hb : ∀ r ∈ b.map Prod.fst, r ≠ q) : (Placement.comb b).excludesClock q := by
  induction b with
  | nil => trivial
  | cons z b ih =>
    obtain ⟨r, c, d⟩ := z
    have hr : r ≠ q := hb r (by simp)
    have htail : ∀ r ∈ b.map Prod.fst, r ≠ q := fun r' hr' => hb r' (by simp [hr'])
    refine ⟨Ne.symm hr, ?_, ih htail, ?_⟩ <;>
      simp [CompactTree.forestForkNodes, CompactTree.forkNodes, CompactTree.twig]

private theorem jointPast_fst {j : ℕ} (u : Fin j → Level) :
    (jointPast u).map Prod.fst = List.ofFn u := by
  unfold jointPast
  rw [List.map_ofFn]
  rfl

private theorem jointPast_retime {j : ℕ} (g : ClockLevel → ClockLevel) (u : Fin j → Level) :
    (jointPast u).map (fun z => (g z.1, z.2.1, z.2.2)) = jointPast (fun i => g (u i)) := by
  unfold jointPast
  rw [List.map_ofFn]
  rfl

private theorem comb_strict {j : ℕ} (u : Fin j → Level) (p : Level)
    (hu : (List.ofFn u).Pairwise (· < ·)) (hpos : ∀ i, 0 < u i) (hp : ∀ i, u i < p)
    (hp0 : 0 < p) :
    StrictAt 0 (Placement.combTree (.inl ((none,false) : JointName j))
      (.inl ((none,true) : JointName j)) p (jointPast u)) := by
  rw [Placement.comb_order, jointPast_fst]
  refine List.pairwise_cons.mpr ⟨?_, ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      exact hpos i
    · rw [List.mem_singleton] at hz
      rw [hz]; exact hp0
  · refine List.pairwise_append.mpr ⟨hu, by simp, ?_⟩
    intro a ha c hc
    rw [List.mem_singleton] at hc
    subst hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hp i

private abbrev Nm (j : ℕ) := Name (JointName j)

private def pastLabels {j : ℕ} (u : Fin j → Level) : List (Nm j) :=
  (jointPast u).flatMap fun z => [z.2.1, z.2.2]

private theorem mem_pastLabels {j : ℕ} (u : Fin j → Level) (a : Nm j) :
    a ∈ pastLabels u ↔
      ∃ i : Fin j, a = Sum.inl (some i, false) ∨ a = Sum.inl (some i, true) := by
  unfold pastLabels jointPast
  simp [List.mem_flatMap, List.mem_ofFn]

private theorem nodup_pastLabels {j : ℕ} (u : Fin j → Level) :
    (pastLabels u).Nodup := by
  unfold pastLabels jointPast
  refine List.nodup_flatMap.mpr ⟨fun z hz => ?_, ?_⟩
  · rw [List.mem_ofFn] at hz
    obtain ⟨i, rfl⟩ := hz
    simp
  · rw [List.pairwise_ofFn]
    intro i k hik a ha hb
    simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with h | h <;> simp at h <;>
      exact absurd h (ne_of_lt hik)

private theorem nodup_labels {j : ℕ} (u : Fin j → Level) :
    (pastLabels u ++ [Sum.inl (none, false), Sum.inl (none, true)]).Nodup := by
  refine List.nodup_append.mpr ⟨nodup_pastLabels u, by simp, ?_⟩
  intro a ha b hb
  obtain ⟨i, hi⟩ := (mem_pastLabels u a).mp ha
  simp at hb
  rintro rfl
  rcases hi with rfl | rfl <;> rcases hb with h | h <;> simp at h

private theorem mem_labels_iff {j : ℕ} (u : Fin j → Level) (a : Nm j) :
    a ∈ pastLabels u ++ [Sum.inl (none, false), Sum.inl (none, true)] ↔
      a ∈ (active ∅ : Finset (Nm j)) := by
  rcases a with o | ⟨k, β⟩
  · refine iff_of_true ?_ (active_original _ _)
    obtain ⟨o1, β⟩ := o
    cases o1 with
    | none => exact List.mem_append.mpr (Or.inr (by simp))
    | some i =>
      exact List.mem_append.mpr (Or.inl ((mem_pastLabels u (Sum.inl (some i, β))).mpr
        ⟨i, by cases β <;> simp⟩))
  · refine iff_of_false ?_ ?_
    · intro h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨i, hi⟩ := (mem_pastLabels u _).mp h
        rcases hi with hi | hi <;> cases hi
      · simp at h
    · intro h
      have h' := (active_mark (O := JointName j) (∅ : Finset ℕ) k β).mp h
      simp at h'

private theorem coe_append_pair {α : Type} (L : List α) (a b : α) :
    (↑L : Multiset α) + (a ::ₘ b ::ₘ 0) = ↑(L ++ [a, b]) := by
  rw [← Multiset.coe_add]
  try rfl

private theorem comb_labels_joint {j : ℕ} (u : Fin j → Level) (p : Level) :
    (Placement.combTree (.inl ((none,false) : JointName j))
      (.inl ((none,true) : JointName j)) p (jointPast u)).labels = (active ∅).val := by
  rw [Placement.comb_labels, coe_append_pair]
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (nodup_labels u))
    (active ∅).nodup).mpr fun a => ?_
  rw [Multiset.mem_coe, Finset.mem_val]
  exact mem_labels_iff u a

private theorem continuous_kernelLevel : Continuous kernelLevel := by
  unfold kernelLevel
  exact continuous_projIcc

section Main

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x} {m : ℕ}

private theorem probe_facts (d : MovingProbe f (m+1)) :
    (∀ i, 0 < d.v i) ∧ (∀ i, d.v i ≤ d.t) ∧
      (∀ i, d.v i ∈ Ioo (0:Level) 1 ∩ freeSupport x.D) := by
  have hc := d.chart
  simp only [jointDomain, mem_ofPred_eq] at hc
  have hsupp : ∀ i, d.v i ∈ Ioo (0:Level) 1 ∩ freeSupport x.D := fun i =>
    hc.2 (d.v i) (List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  refine ⟨fun i => (hsupp i).1.1, fun i => ?_, hsupp⟩
  exact (List.pairwise_append.mp hc.1).2.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _
    (List.mem_singleton_self _)

private theorem cont_strict (d : MovingProbe f (m+1)) (hd : d.strict) {p : Level}
    (hp : d.t ≤ p) (hp1 : p < 1) :
    ((d.v, p) : JointTimes (m+1)) ∈ jointContinuation x.D m (· < ·) := by
  obtain ⟨_, hle, hsupp⟩ := probe_facts d
  refine ⟨hd, ?_, (hle _).trans hp, hp1⟩
  intro z hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  exact hsupp i

private theorem cont_weak (d : MovingProbe f (m+1)) (hd : d.strict) {p : Level}
    (hp : d.t ≤ p) (hp1 : p < 1) :
    ((d.v, p) : JointTimes (m+1)) ∈ jointContinuation x.D m (· ≤ ·) := by
  obtain ⟨h1, h2, h3, h4⟩ := cont_strict d hd hp hp1
  exact ⟨h1.imp le_of_lt, h2, h3, h4⟩

private theorem cut_lt (d : MovingProbe f (m+1)) {p : Level} (hp : d.t < p) :
    d.spine.cut 0 < varianceMap x.D p := by
  obtain ⟨hpos, hle, _⟩ := probe_facts d
  obtain ⟨_, hφ, hφ0, _⟩ := CompactRow.trialVarianceClock_properties x.D f.hc
  have hmem := comb_cut_mem (jointPast fun i => varianceMap x.D (d.v i)) 0
  rw [jointPast_fst] at hmem
  change (Placement.comb (jointPast fun i => varianceMap x.D (d.v i))).cut 0 < _
  rcases List.mem_cons.mp hmem with h | h
  · rw [h, ← hφ0]
    exact hφ (((hpos 0).trans_le (hle 0)).trans hp)
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    rw [← hi]
    exact hφ ((hle i).trans_lt hp)

set_option maxHeartbeats 1000000 in
private theorem off_eq (d : MovingProbe f (m+1)) (hd : d.strict) {p : Level}
    (hp : d.t < p) (hp1 : p < 1) :
    f.T.off (m+1) ((d.v, p), d.G) = incidentVariance x.D / 2 *
      scalarLinearKernelAlong x.D f.hc f.ht.1 d.G (none,false) (none,true) 0
        (imageProfile x.D) d.spine (varianceMap x.D p) := by
  have mass := shortCaseMass x
  obtain ⟨hpos, hle, _⟩ := probe_facts d
  obtain ⟨_, hφ, hφ0, hφ1⟩ := CompactRow.trialVarianceClock_properties x.D f.hc
  have hR := f.ready m
  simp only at hR
  have hready := (hR.2.2.2.2.2.2.1 (d.v, p) (cont_strict d hd hp.le hp1)
    ((hle _).trans_lt hp) d.G d.ignores 0 1 (by decide)).1
  have hab : ((none,false) : JointName (m+1)) ≠ (none,true) := by
    intro h
    have h' : false = true := congrArg Prod.snd h
    cases h'
  have hIg : IgnoresMovingPair (D := x.D) d.G (none,false) (none,true) := d.ignores
  have hp0 : 0 < p := ((hpos 0).trans_le (hle 0)).trans hp
  have hPhys := comb_strict d.v p hd hpos (fun i => (hle i).trans_lt hp) hp0
  have hμ : imageProfile x.D ∈ scalarFloor x.D.s := mass.2.1
  have hν : ∀ r, parisiFreeMeasure (imageProfile x.D) x.D.s {r} = 0 := by
    intro r
    rw [← mass.2.2.1]
    exact mass.2.2.2.2.2.1 r
  have hVpair : (List.ofFn fun i => varianceMap x.D (d.v i)).Pairwise (· < ·) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact hφ ((List.pairwise_ofFn.mp hd) hij)
  have hVstrict := comb_strict (fun i => varianceMap x.D (d.v i)) (varianceMap x.D p) hVpair
    (fun i => by rw [← hφ0]; exact hφ (hpos i)) (fun i => hφ ((hle i).trans_lt hp))
    (by rw [← hφ0]; exact hφ hp0)
  have hp1' : varianceMap x.D p < 1 := by rw [← hφ1]; exact hφ hp1
  have hexcl : d.spine.excludesClock (varianceMap x.D p) := by
    apply comb_excludes
    rw [jointPast_fst]
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact (hφ ((hle i).trans_lt hp)).ne
  have hK := scalarLinearOff_eq_kernelAlong x.D f.hc f.ht.1 d.G _ _ hab hIg 0
    (imageProfile x.D) hμ hν d.spine (varianceMap x.D p) hp1' (cut_lt d hp) hexcl
    hVstrict.2 hVstrict.1
    (Placement.comb_reduced _ _ _ _) (comb_labels_joint _ _)
  rw [hready, jointOff, linearResponseOff_eq_scalarLinearOff x.D f.hm f.size f.ht f.hc mass
    d.G _ _ hab 0 _ hPhys.2 hPhys.1 (comb_labels_joint d.v p) p, retime_comb,
    jointPast_retime, CompactRow.ofTrial_alpha x.D f.hm f.size f.ht f.hc]
  congr 1

set_option maxHeartbeats 1000000 in
private theorem main (d : MovingProbe f (m+1)) (hd : d.strict) {q : Level}
    (hq : q ∈ Ioo d.t (1:Level)) :
    d.slope q = incidentVariance x.D / 2 *
      scalarLinearKernelSlope x.D f.hc f.ht.1 d.G (none,false) (none,true) 0
        (imageProfile x.D) d.spine (varianceMap x.D q) := by
  have mass := shortCaseMass x
  obtain ⟨_, hle, _⟩ := probe_facts d
  obtain ⟨_, hφ, hφ0, hφ1⟩ := CompactRow.trialVarianceClock_properties x.D f.hc
  have hR := f.ready m
  simp only at hR
  let ψ := (trialClockEquiv x.D f.hc).symm
  have hψφ : ∀ r, ψ (varianceMap x.D r) = r := by
    intro r
    rw [← trialClockEquiv_eq x.D f.hc]
    exact Homeomorph.symm_apply_apply _ _
  have hφψ : ∀ r, varianceMap x.D (ψ r) = r := by
    intro r
    rw [← trialClockEquiv_eq x.D f.hc]
    exact Homeomorph.apply_symm_apply _ _
  let tl := d.v (Fin.last m)
  let F : ℝ → ℝ := fun y => f.T.off (m+1) ((d.v, ψ (kernelLevel y)), d.G)
  let g : ℝ → ℝ := fun y => f.T.slope (m+1) ((d.v, ψ (kernelLevel y)), d.G)
  let U : Set ℝ := Ioo (varianceMap x.D d.t : ℝ) 1
  let y₀ : ℝ := varianceMap x.D q
  have hφq1 : varianceMap x.D q < 1 := by rw [← hφ1]; exact hφ hq.2
  have hy₀ : y₀ ∈ U := ⟨hφ hq.1, hφq1⟩
  have hpt : ∀ y ∈ U, d.t < ψ (kernelLevel y) ∧ ψ (kernelLevel y) < 1 ∧
      ((varianceMap x.D (ψ (kernelLevel y)) : ℝ) = y) := by
    intro y hy
    have h0 : (0:ℝ) ≤ y := ((varianceMap x.D d.t).property.1).trans hy.1.le
    have hk : ((kernelLevel y : Level) : ℝ) = y :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨h0, hy.2.le⟩)
    have hc : ((varianceMap x.D (ψ (kernelLevel y)) : Level) : ℝ) = y := by
      rw [hφψ, hk]
    refine ⟨?_, ?_, hc⟩
    · apply hφ.lt_iff_lt.mp
      change ((varianceMap x.D d.t : Level) : ℝ) < ((varianceMap x.D (ψ (kernelLevel y)) : Level) : ℝ)
      rw [hc]
      exact hy.1
    · apply hφ.lt_iff_lt.mp
      rw [hφ1]
      change ((varianceMap x.D (ψ (kernelLevel y)) : Level) : ℝ) < ((1 : Level) : ℝ)
      rw [hc]
      exact hy.2

  have hEq1 : ∀ y ∈ U, F y = incidentVariance x.D / 2 *
      scalarLinearKernelAlong x.D f.hc f.ht.1 d.G (none,false) (none,true) 0
        (imageProfile x.D) d.spine y := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := hpt y hy
    change f.T.off (m+1) ((d.v, ψ (kernelLevel y)), d.G) = _
    rw [off_eq d hd h1 h2, h3]

  have hInt : ∀ y ∈ U, IntervalIntegrable g volume (varianceMap x.D tl : ℝ) y ∧
      F y = f.T.off (m+1) ((d.v, tl), d.G) + ∫ z in (varianceMap x.D tl : ℝ)..y, g z := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := hpt y hy
    have hI := hR.2.2.2.2.2.2.2.1 (d.v, ψ (kernelLevel y)) (cont_weak d hd h1.le h2) d.G d.ignores
    simp only [ShortTieIntegral] at hI
    rw [h3] at hI
    refine ⟨hI.1, ?_⟩
    rw [hI.2]
    change f.T.off (m+1) ((d.v, ψ (kernelLevel y)), d.G) = _
    ring
  have hcont : ContinuousOn g U := by
    have hT := hR.2.2.2.2.1
    refine hT.comp (Continuous.continuousOn ?_) ?_
    · exact (continuous_const.prodMk
        ((trialClockEquiv x.D f.hc).symm.continuous.comp continuous_kernelLevel)).prodMk
        continuous_const
    · intro y hy
      obtain ⟨h1, h2, _⟩ := hpt y hy
      exact ⟨cont_weak d hd h1.le h2, mem_univ _⟩
  have hD1 : HasDerivAt F (g y₀) y₀ := by
    have hderiv := intervalIntegral.integral_hasDerivAt_right (hInt y₀ hy₀).1
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcont y₀ hy₀)
      (hcont.continuousAt (isOpen_Ioo.mem_nhds hy₀))
    refine (hderiv.const_add (f.T.off (m+1) ((d.v, tl), d.G))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hy₀] with y hy
    exact (hInt y hy).2
  have hD2 : HasDerivAt F (incidentVariance x.D / 2 *
      scalarLinearKernelSlope x.D f.hc f.ht.1 d.G (none,false) (none,true) 0
        (imageProfile x.D) d.spine y₀) y₀ := by
    have hμ : imageProfile x.D ∈ scalarFloor x.D.s := mass.2.1
    have hν : ∀ r, parisiFreeMeasure (imageProfile x.D) x.D.s {r} = 0 := by
      intro r
      rw [← mass.2.2.1]
      exact mass.2.2.2.2.2.1 r
    have hK := scalarLinearKernelAlong_hasDerivAt x.D f.hc f.ht.1 d.G (none,false) (none,true) 0
      (imageProfile x.D) hμ hν d.spine (q := y₀) ⟨cut_lt d hq.1, hφq1⟩
    refine (hK.const_mul (incidentVariance x.D / 2)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hy₀] with y hy
    exact hEq1 y hy
  have hg : g y₀ = d.slope q := by
    change f.T.slope (m+1) ((d.v, ψ (kernelLevel (varianceMap x.D q : ℝ))), d.G) =
      f.T.slope (m+1) ((d.v, q), d.G)
    rw [kernelLevel_coe, hψφ]
  rw [← hg]
  exact hD1.unique hD2

end Main

public theorem MovingScalar : SKSharp.MovingScalarStatement := by
  intro s
  refine Eventually.of_forall fun k => Eventually.of_forall fun n => ?_
  intro x f h d
  match h, d with
  | 0, d => exact absurd d.last (by rintro ⟨i, _⟩; exact i.elim0)
  | m+1, d => exact fun hd q hq => main d hd hq

end SKSharp.Short.Proofs
