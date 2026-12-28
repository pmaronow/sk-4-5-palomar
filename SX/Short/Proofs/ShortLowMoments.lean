module
public import SX.Short.Statements.Local
public import SX.Expand.Statements.PhysicalProduct
public import ULongConeMoments
public import EnergyPhysicalWeak
public import UClippedPhysical

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup ProbabilityTheory
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Heat.Spine UpperFlank
open scoped Classical

noncomputable section

private abbrev JName (j : ℕ) := Name (JointName j)

private def combList {j : ℕ} (x : JointTimes j) : List (JName j) :=
  (jointPast x.1).flatMap (fun z => [z.2.1, z.2.2]) ++
    [Sum.inl (none, false), Sum.inl (none, true)]

private theorem past_mem_form {j : ℕ} (x : JointTimes j) (a : JName j)
    (h : a ∈ (jointPast x.1).flatMap (fun z => [z.2.1, z.2.2])) :
    ∃ i c, a = Sum.inl (some i, c) := by
  obtain ⟨z, hz, ha⟩ := List.mem_flatMap.mp h
  unfold jointPast at hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  simp at ha
  rcases ha with rfl | rfl
  · exact ⟨i, false, rfl⟩
  · exact ⟨i, true, rfl⟩

private theorem past_nodup {j : ℕ} (x : JointTimes j) :
    ((jointPast x.1).flatMap (fun z => [z.2.1, z.2.2])).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun z hz => ?_, ?_⟩
  · unfold jointPast at hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    simp
  · unfold jointPast
    rw [List.pairwise_ofFn]
    intro i k hik a ha hb
    have hne : i ≠ k := ne_of_lt hik
    simp at ha hb
    rcases ha with rfl | rfl <;> simp_all

private theorem combList_nodup {j : ℕ} (x : JointTimes j) : (combList x).Nodup := by
  unfold combList
  rw [List.nodup_append']
  refine ⟨past_nodup x, by simp, ?_⟩
  intro a ha hb
  obtain ⟨i, c, rfl⟩ := past_mem_form x a ha
  simp at hb

private theorem combList_mem {j : ℕ} (x : JointTimes j) (a : JName j) :
    a ∈ combList x ↔ ∃ o, a = Sum.inl o := by
  constructor
  · intro h
    unfold combList at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, c, rfl⟩ := past_mem_form x a h
      exact ⟨_, rfl⟩
    · simp at h
      rcases h with rfl | rfl
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  · rintro ⟨o, rfl⟩
    obtain ⟨p, c⟩ := o
    unfold combList
    cases p with
    | none =>
      cases c
      · exact List.mem_append_right _ (by simp)
      · exact List.mem_append_right _ (by simp)
    | some i =>
      have hz : (x.1 i, Sum.inl (some i, false), Sum.inl (some i, true)) ∈
          jointPast x.1 := by
        unfold jointPast
        exact List.mem_ofFn.mpr ⟨i, rfl⟩
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hz, by cases c <;> simp⟩)

private theorem empty_mem_iff {O : Type} [Fintype O] (a : Name O) :
    a ∈ (emptyNames O).val ↔ ∃ o, a = Sum.inl o := by
  rcases a with o | ⟨i, c⟩
  · exact ⟨fun _ => ⟨o, rfl⟩,
      fun _ => Finset.mem_val.mpr (active_original _ o)⟩
  · constructor
    · intro h
      have hm := (active_mark (O := O) ∅ i c).mp (Finset.mem_val.mp h)
      simp at hm
    · rintro ⟨o, h⟩
      cases h

private theorem physLabels : ExpPhysLabelsStatement := by
  unfold ExpPhysLabelsStatement
  intro j x
  have hlab : (jointTree x).labels = ((combList x : List (JName j)) : Multiset (JName j)) := by
    unfold jointTree combList
    rw [comb_labels]
    rfl
  rw [hlab]
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (combList_nodup x))
    (emptyNames (JointName j)).nodup).2 ?_
  intro a
  rw [Multiset.mem_coe, combList_mem, empty_mem_iff]

section Weight
variable {X : Type}

private abbrev pairNames (b : Observations X) : List X := b.flatMap fun e => [e.2.1, e.2.2]

private abbrev headForest (c d : X) : CompactForest X :=
  .cons (CompactTree.twig c) (.cons (CompactTree.twig d) .nil)

private abbrev headSpine (q : Level) (c d : X) (S : Spine X) : Spine X :=
  Spine.fork q (headForest c d) S .nil

private abbrev PairOut (D : Trial) (c d : X) : Type :=
  CompactShape.ForestOutcome (Configuration D.N)
    (.cons (CompactShape.leaf (c ::ₘ 0)) (.cons (CompactShape.leaf (d ::ₘ 0)) .nil))

private theorem count_le_one_of_nodup {L : List X} (h : L.Nodup) (x : X) :
    Multiset.count x (L : Multiset X) ≤ 1 :=
  Multiset.nodup_iff_count_le_one.mp (Multiset.coe_nodup.mpr h) x

private theorem comb_names (b : Observations X) :
    (comb b).labels = ((pairNames b : List X) : Multiset X) := by
  induction b with
  | nil => rfl
  | cons e b ih =>
    obtain ⟨q, c, d⟩ := e
    change (headSpine q c d (comb b)).labels = _
    simp [Spine.labels, CompactTree.forestLabels, CompactTree.labels, CompactTree.twig, ih,
      pairNames, List.flatMap_cons]

private theorem read_head_fst (D : Trial) (q : Level) (c d : X) (S : Spine X)
    (y : SideOutcome D.N (headSpine q c d S))
    (hc : Multiset.count c (CompactShape.forestShapeLabels (headSpine q c d S).sideShape) ≤ 1) :
    readSideName D (headSpine q c d S) y c = y.1.1 :=
  CompactShape.readName_of_occurs (CompactShape.fork (headSpine q c d S).sideShape) y c hc
    (s := y.1.1) (Or.inl (Or.inl ⟨by simp, rfl⟩))

private theorem read_head_snd (D : Trial) (q : Level) (c d : X) (S : Spine X)
    (y : SideOutcome D.N (headSpine q c d S))
    (hd : Multiset.count d (CompactShape.forestShapeLabels (headSpine q c d S).sideShape) ≤ 1) :
    readSideName D (headSpine q c d S) y d = y.1.2.1 :=
  CompactShape.readName_of_occurs (CompactShape.fork (headSpine q c d S).sideShape) y d hd
    (s := y.1.2.1) (Or.inl (Or.inr (Or.inl ⟨by simp, rfl⟩)))

private theorem read_tail (D : Trial) (q : Level) (c d : X) (S : Spine X)
    (y : SideOutcome D.N (headSpine q c d S)) (x : X)
    (hx : x ∈ CompactShape.forestShapeLabels S.sideShape)
    (hc : Multiset.count x (CompactShape.forestShapeLabels (headSpine q c d S).sideShape) ≤ 1)
    (hS : Multiset.count x (CompactShape.forestShapeLabels S.sideShape) ≤ 1) :
    readSideName D (headSpine q c d S) y x = readSideName D S y.2.2 x := by
  obtain ⟨s, hs⟩ := CompactShape.occursForest_exists x S.sideShape y.2.2 hx
  exact (CompactShape.readName_of_occurs (CompactShape.fork (headSpine q c d S).sideShape) y x hc
    (Or.inr (Or.inr hs))).trans
    (CompactShape.readName_of_occurs (CompactShape.fork S.sideShape) y.2.2 x hS hs).symm

private theorem forest2_apply (D : Trial) (ω : Sample D) (q : Level) (a b : X) :
    CompactShape.trialForestKernel D q
        (.cons (CompactShape.leaf (a ::ₘ 0)) (.cons (CompactShape.leaf (b ::ₘ 0)) .nil))
        ((), ((), ())) (Thermal.vectorTrialObservation D q ω.1) =
      (QuantitativeFollowup.cavityVectorEndpointSpinKernel (n := D.N) D.profile.val D.β
          (oldTime D) (oldTimeBound D) q (Thermal.vectorTrialObservation D q ω.1)).prod
        ((QuantitativeFollowup.cavityVectorEndpointSpinKernel (n := D.N) D.profile.val D.β
          (oldTime D) (oldTimeBound D) q (Thermal.vectorTrialObservation D q ω.1)).prod
            (Measure.dirac ())) := by
  have := CompactShape.trialTreeKernel_markov D q (CompactShape.leaf (a ::ₘ 0)) ()
  have := CompactShape.trialTreeKernel_markov D q (CompactShape.leaf (b ::ₘ 0)) ()
  have := CompactShape.trialForestKernel_markov D q (.cons (CompactShape.leaf (b ::ₘ 0)) .nil)
    ((), ())
  have := CompactShape.trialForestKernel_markov D q (CompactForestShape.nil : CompactForestShape X) ()
  rw [CompactShape.trialForestKernel, Kernel.prod_apply, CompactShape.trialForestKernel,
    Kernel.prod_apply, CompactShape.trialForestKernel, Kernel.const_apply,
    CompactShape.trialTreeKernel, CompactShape.trialTreeKernel]

private theorem pair_real (D : Trial) (ω : Sample D) (q : Level) (c d : X)
    (zc zd : Configuration D.N) :
    (CompactShape.trialPathForest D q (CompactShape.forestShapeOf (headForest c d)).1
        (CompactShape.forestShapeOf (headForest c d)).2 ω).real
      {l : CompactShape.ForestOutcome (Configuration D.N)
          (CompactShape.forestShapeOf (headForest c d)).1 |
        l.1 = zc ∧ l.2.1 = zd} =
      jointSpinWeight D q ω zc * jointSpinWeight D q ω zd := by
  have hset : {l : PairOut D c d | l.1 = zc ∧ l.2.1 = zd} =
      ({zc} : Set (Configuration D.N)) ×ˢ
        (({zd} : Set (Configuration D.N)) ×ˢ (univ : Set Unit)) := by
    ext ⟨a, b, u⟩
    simp
  rw [CompactShape.trialPathForest, Kernel.comap_apply]
  change (CompactShape.trialForestKernel D q
      (.cons (CompactShape.leaf (c ::ₘ 0)) (.cons (CompactShape.leaf (d ::ₘ 0)) .nil))
      ((), ((), ())) (Thermal.vectorTrialObservation D q ω.1)).real
    {l : PairOut D c d | l.1 = zc ∧ l.2.1 = zd} = _
  rw [forest2_apply, hset, measureReal_prod_prod, measureReal_prod_prod, probReal_univ, mul_one]
  rfl

private theorem side_fork_real (D : Trial) (ω : Sample D) (q : Level) (L R : CompactForest X)
    (S : Spine X)
    (A : Set (CompactShape.ForestOutcome (Configuration D.N) (CompactShape.forestShapeOf L).1))
    (E : Set (SideOutcome D.N S)) :
    ((Spine.fork q L S R).trialSideKernel D ω).real {v | v.1 ∈ A ∧ v.2.2 ∈ E} =
      (CompactShape.trialPathForest D q (CompactShape.forestShapeOf L).1
          (CompactShape.forestShapeOf L).2 ω).real A *
        (CompactShape.trialPathForest D q (CompactShape.forestShapeOf R).1
          (CompactShape.forestShapeOf R).2 ω).real univ *
        (S.trialSideKernel D ω).real E := by
  have := CompactShape.trialPathForest_markov D q (CompactShape.forestShapeOf L).1
    (CompactShape.forestShapeOf L).2
  have := CompactShape.trialPathForest_markov D q (CompactShape.forestShapeOf R).1
    (CompactShape.forestShapeOf R).2
  have := Spine.trialSideKernel_markov D S
  have hset : {v : SideOutcome D.N (Spine.fork q L S R) | v.1 ∈ A ∧ v.2.2 ∈ E} =
      A ×ˢ (univ ×ˢ E) := by
    ext v
    exact ⟨fun h => ⟨h.1, Set.mem_univ _, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [hset]
  change ((CompactShape.trialPathForest D q (CompactShape.forestShapeOf L).1
          (CompactShape.forestShapeOf L).2 ×ₖ
        (CompactShape.trialPathForest D q (CompactShape.forestShapeOf R).1
          (CompactShape.forestShapeOf R).2 ×ₖ S.trialSideKernel D)) ω).real (A ×ˢ (univ ×ˢ E)) = _
  rw [Kernel.prod_apply, Kernel.prod_apply, measureReal_prod_prod,
    measureReal_prod_prod, mul_assoc]

private theorem side_mass (D : Trial) (ω : Sample D) (z : X → Configuration D.N) :
    ∀ b : Observations X, (pairNames b).Nodup →
      ((comb b).trialSideKernel D ω).real
          {y | ∀ e ∈ b, readSideName D (comb b) y e.2.1 = z e.2.1 ∧
            readSideName D (comb b) y e.2.2 = z e.2.2} =
        (b.map fun e => jointSpinWeight D e.1 ω (z e.2.1) * jointSpinWeight D e.1 ω (z e.2.2)).prod := by
  intro b
  induction b with
  | nil =>
    intro _
    have := Spine.trialSideKernel_markov D (comb ([] : Observations X))
    simp
  | cons e b ih =>
    intro hnd0
    obtain ⟨q, c, d⟩ := e
    have hcomb : comb ((q, c, d) :: b) = headSpine q c d (comb b) := rfl
    rw [hcomb]
    have hpn : pairNames ((q, c, d) :: b) = c :: d :: pairNames b := by
      simp [pairNames]
    have hnd : (c :: d :: pairNames b).Nodup := hpn ▸ hnd0
    have hT : (pairNames b).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
    have hL : (headSpine q c d (comb b)).labels =
        ((c :: d :: pairNames b : List X) : Multiset X) := by
      rw [← hpn]
      exact comb_names ((q, c, d) :: b)
    have hcntHead : ∀ x ∈ c :: d :: pairNames b,
        Multiset.count x (CompactShape.forestShapeLabels (headSpine q c d (comb b)).sideShape)
          ≤ 1 := by
      intro x _
      rw [Spine.sideShape_labels, hL]
      exact count_le_one_of_nodup hnd x
    have hmemT : ∀ x ∈ pairNames b, x ∈ CompactShape.forestShapeLabels (comb b).sideShape := by
      intro x hx
      rw [Spine.sideShape_labels, comb_names]
      exact Multiset.mem_coe.mpr hx
    have hcntT : ∀ x ∈ pairNames b,
        Multiset.count x (CompactShape.forestShapeLabels (comb b).sideShape) ≤ 1 := by
      intro x _
      rw [Spine.sideShape_labels, comb_names]
      exact count_le_one_of_nodup hT x
    have hmemH : ∀ x ∈ pairNames b, x ∈ c :: d :: pairNames b := fun x hx =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    have hF1 : ∀ y : SideOutcome D.N (headSpine q c d (comb b)),
        readSideName D (headSpine q c d (comb b)) y c = y.1.1 := fun y =>
      read_head_fst D q c d (comb b) y (hcntHead c (by simp))
    have hF2 : ∀ y : SideOutcome D.N (headSpine q c d (comb b)),
        readSideName D (headSpine q c d (comb b)) y d = y.1.2.1 := fun y =>
      read_head_snd D q c d (comb b) y (hcntHead d (by simp))
    have hF3 : ∀ y : SideOutcome D.N (headSpine q c d (comb b)), ∀ x ∈ pairNames b,
        readSideName D (headSpine q c d (comb b)) y x = readSideName D (comb b) y.2.2 x :=
      fun y x hx => read_tail D q c d (comb b) y x (hmemT x hx) (hcntHead x (hmemH x hx))
        (hcntT x hx)
    have hset : {y : SideOutcome D.N (headSpine q c d (comb b)) |
        ∀ e ∈ (q, c, d) :: b, readSideName D (headSpine q c d (comb b)) y e.2.1 = z e.2.1 ∧
          readSideName D (headSpine q c d (comb b)) y e.2.2 = z e.2.2} =
        {y : SideOutcome D.N (headSpine q c d (comb b)) |
          y.1 ∈ {l : CompactShape.ForestOutcome (Configuration D.N)
                (CompactShape.forestShapeOf (headForest c d)).1 | l.1 = z c ∧ l.2.1 = z d} ∧
            y.2.2 ∈ {y' : SideOutcome D.N (comb b) | ∀ e ∈ b,
              readSideName D (comb b) y' e.2.1 = z e.2.1 ∧
                readSideName D (comb b) y' e.2.2 = z e.2.2}} := by
      ext y
      constructor
      · intro h
        have h0 := h (q, c, d) (by simp)
        have hA : y.1 ∈ {l : CompactShape.ForestOutcome (Configuration D.N)
            (CompactShape.forestShapeOf (headForest c d)).1 | l.1 = z c ∧ l.2.1 = z d} :=
          ⟨(hF1 y).symm.trans h0.1, (hF2 y).symm.trans h0.2⟩
        have hE : y.2.2 ∈ {y' : SideOutcome D.N (comb b) | ∀ e ∈ b,
            readSideName D (comb b) y' e.2.1 = z e.2.1 ∧
              readSideName D (comb b) y' e.2.2 = z e.2.2} := by
          intro e he
          have he' := h e (List.mem_cons_of_mem _ he)
          have h1 : e.2.1 ∈ pairNames b := List.mem_flatMap.mpr ⟨e, he, by simp⟩
          have h2 : e.2.2 ∈ pairNames b := List.mem_flatMap.mpr ⟨e, he, by simp⟩
          rw [hF3 y _ h1, hF3 y _ h2] at he'
          exact he'
        exact ⟨hA, hE⟩
      · rintro ⟨hA, hE⟩ e he
        have hA' : y.1.1 = z c ∧ y.1.2.1 = z d := hA
        rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨(hF1 y).trans hA'.1, (hF2 y).trans hA'.2⟩
        · have h1 : e.2.1 ∈ pairNames b := List.mem_flatMap.mpr ⟨e, he', by simp⟩
          have h2 : e.2.2 ∈ pairNames b := List.mem_flatMap.mpr ⟨e, he', by simp⟩
          rw [hF3 y _ h1, hF3 y _ h2]
          exact hE e he'
    rw [hset, side_fork_real]
    have := CompactShape.trialPathForest_markov D q
      (CompactShape.forestShapeOf (.nil : CompactForest X)).1
      (CompactShape.forestShapeOf (.nil : CompactForest X)).2
    rw [pair_real, probReal_univ, ih hT]
    simp only [List.map_cons, List.prod_cons]
    ring

end Weight

private def fillName (D : Trial) {j : ℕ} (v : Fin j → Path.PairSpin D) :
    Name (JointName j) → Configuration D.N :=
  Sum.elim (expPhysFill D v) (fun _ => default)

private theorem mem_jointPast {j : ℕ} (u : Fin j → Level)
    (e : Level × Name (JointName j) × Name (JointName j)) :
    e ∈ jointPast u ↔ ∃ i : Fin j, (u i, Sum.inl (some i, false), Sum.inl (some i, true)) = e := by
  unfold jointPast
  simp only [List.mem_ofFn]

private theorem fill_iff (D : Trial) {j : ℕ} (x : JointTimes j) (v : Fin j → Path.PairSpin D)
    (y : SideOutcome D.N (comb (jointPast x.1))) :
    expPhysProject D x y = v ↔
      ∀ e ∈ jointPast x.1, readSideName D (comb (jointPast x.1)) y e.2.1 = fillName D v e.2.1 ∧
        readSideName D (comb (jointPast x.1)) y e.2.2 = fillName D v e.2.2 := by
  constructor
  · intro h e he
    obtain ⟨i, rfl⟩ := (mem_jointPast x.1 e).mp he
    have hi : ((readSideName D (comb (jointPast x.1)) y (Sum.inl (some i, false)),
        readSideName D (comb (jointPast x.1)) y (Sum.inl (some i, true))) : Path.PairSpin D) = v i :=
      congrFun h i
    exact ⟨congrArg Prod.fst hi, congrArg Prod.snd hi⟩
  · intro h
    funext i
    have hi := h _ ((mem_jointPast x.1 _).mpr ⟨i, rfl⟩)
    exact Prod.ext hi.1 hi.2

private theorem physSideWeight : ExpPhysSideWeightStatement := by
  intro D j x hx v ω
  dsimp only
  have hnd : (pairNames (jointPast x.1)).Nodup := by
    have h1 : (jointTree x).labels.Nodup := by
      rw [hx]
      exact (emptyNames (JointName j)).nodup
    have h2 : (combTree (.inl (none, false) : Name (JointName j))
        (.inl (none, true) : Name (JointName j)) x.2 (jointPast x.1)).labels.Nodup := h1
    rw [comb_labels] at h2
    exact Multiset.coe_nodup.mp (Multiset.nodup_add.mp h2).1
  have hset : {y : SideOutcome D.N (comb (jointPast x.1)) | expPhysProject D x y = v} =
      {y : SideOutcome D.N (comb (jointPast x.1)) | ∀ e ∈ jointPast x.1,
        readSideName D (comb (jointPast x.1)) y e.2.1 = fillName D v e.2.1 ∧
          readSideName D (comb (jointPast x.1)) y e.2.2 = fillName D v e.2.2} :=
    Set.ext fun y => fill_iff D x v y
  rw [hset, side_mass D ω (fillName D v) (jointPast x.1) hnd]
  unfold expPhysWeight
  rw [jointPast, List.map_ofFn, List.prod_ofFn]
  exact Finset.prod_congr rfl fun i _ => rfl

private theorem fiber_integral {α β : Type} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [Fintype β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    (π : α → β) (f : β → ℝ) :
    ∫ y, f (π y) ∂μ = ∑ v, μ.real {y | π y = v} * f v := by
  have hπ : Measurable π := measurable_of_finite π
  have hf : Measurable f := measurable_of_finite f
  have h1 : ∫ y, f (π y) ∂μ = ∫ v, f v ∂(μ.map π) :=
    (integral_map hπ.aemeasurable hf.aestronglyMeasurable).symm
  have hint : Integrable f (μ.map π) := Integrable.of_finite
  rw [h1, integral_fintype hint]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hs : π ⁻¹' {v} = {y | π y = v} := rfl
  rw [smul_eq_mul, measureReal_def, measureReal_def,
    Measure.map_apply hπ (measurableSet_singleton v), hs]

private theorem physSideSum : ExpPhysSideSumStatement := by
  intro D j x G hG ω
  dsimp only
  unfold jointSideAverage
  dsimp only
  have hsing := CompactShape.forestOutcomeSingleton (S := Configuration D.N)
    (comb (jointPast x.1)).sideShape
  have hmk : IsMarkovKernel ((comb (jointPast x.1)).trialSideKernel D) :=
    (comb (jointPast x.1)).trialSideKernel_markov D
  have hpt : ∀ y : SideOutcome D.N (comb (jointPast x.1)),
      G (fun o => readSideName D (comb (jointPast x.1)) y (.inl o)) =
        G (expPhysFill D (expPhysProject D x y)) := by
    intro y
    refine hG _ _ fun o ho1 ho2 => ?_
    rcases o with ⟨_ | i, _ | _⟩
    · exact absurd rfl ho1
    · exact absurd rfl ho2
    · rfl
    · rfl
  calc ∫ y, G (fun o => readSideName D (comb (jointPast x.1)) y (.inl o))
        ∂((comb (jointPast x.1)).trialSideKernel D ω)
      = ∫ y, G (expPhysFill D (expPhysProject D x y))
          ∂((comb (jointPast x.1)).trialSideKernel D ω) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = _ := fiber_integral _ (expPhysProject D x) (fun v => G (expPhysFill D v))

set_option maxHeartbeats 480000 in
private theorem physVersion : ExpPhysVersionStatement := by
  intro D ht j
  constructor
  · unfold expPhysVersion expPhysWeight
    refine Finset.measurable_sum _ fun v _ => Measurable.mul ?_
      ((measurable_pi_apply (expPhysFill D v)).comp measurable_fst.snd)
    refine Finset.measurable_prod _ fun i _ => ?_
    have hi : Measurable (fun z : (JointTimes j × JointTest j D.N) × Sample D =>
        (z.1.1.1 i,z.2)) :=
      ((measurable_pi_apply i).comp measurable_fst.fst.fst).prodMk measurable_snd
    have hσ (σ : Configuration D.N) :
        Measurable (fun z : (JointTimes j × JointTest j D.N) × Sample D =>
          jointSpinWeight D (z.1.1.1 i) z.2 σ) := by
      have hh := ((UpperFlank.jointSpinVersion D ht).1 σ).comp hi
      simpa only [Function.comp_def] using hh
    exact (hσ (v i).1).mul (hσ (v i).2)
  · intro x G hG ω
    refine (physSideSum D j x G hG ω).trans ?_
    unfold expPhysVersion
    exact Finset.sum_congr rfl fun v _ =>
      congrArg (· * G (expPhysFill D v)) (physSideWeight D j x (physLabels j x) v ω)

private theorem pt1 (h c W : ℝ) (hW : 0 < W) :
    |h * c| ≤ W / 4 * (2 + h ^ 4 + |c / W| ^ 4) := by
  have hc : c = W * (c / W) := by field_simp
  set t := c / W
  rw [hc, abs_mul, abs_mul, abs_of_pos hW]
  have e1 : h ^ 4 = |h| ^ 4 := (Even.pow_abs ⟨2, rfl⟩ h).symm
  rw [e1]
  have ha := abs_nonneg h
  have hb := abs_nonneg t
  have key : |h| * |t| ≤ (2 + |h| ^ 4 + |t| ^ 4) / 4 := by
    nlinarith [sq_nonneg (|h| - |t|), sq_nonneg (|h| ^ 2 - 1), sq_nonneg (|t| ^ 2 - 1)]
  nlinarith [mul_le_mul_of_nonneg_left key hW.le]

private theorem pt2 (h c W : ℝ) (hW : 0 < W) :
    |h * c ^ 2| ≤ W ^ 2 / 4 * (1 + h ^ 4 + 2 * |c / W| ^ 4) := by
  have hc : c = W * (c / W) := by field_simp
  set t := c / W
  rw [hc, abs_mul, abs_pow, abs_mul, abs_of_pos hW]
  have e1 : h ^ 4 = |h| ^ 4 := (Even.pow_abs ⟨2, rfl⟩ h).symm
  rw [e1]
  have ha := abs_nonneg h
  have hb := abs_nonneg t
  have key : |h| * |t| ^ 2 ≤ (1 + |h| ^ 4 + 2 * |t| ^ 4) / 4 := by
    nlinarith [sq_nonneg (|h| - |t| ^ 2), sq_nonneg (|h| ^ 2 - 1)]
  have hW2 : 0 ≤ W ^ 2 := sq_nonneg W
  nlinarith [mul_le_mul_of_nonneg_left key hW2]

private theorem jensen4 {α : Type*} [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (g : α → ℝ) :
    (∫ y, g y ∂μ) ^ 4 ≤ ∫ y, (g y) ^ 4 ∂μ := by
  have e : ∀ r : ℝ, r ^ 4 = |r| ^ 4 := fun r => (Even.pow_abs ⟨2, rfl⟩ r).symm
  rw [e]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_integral_le_integral_abs (μ := μ) (f := g)) 4
  have h2 : (∫ y, |g y| ∂μ) ^ 4 ≤ ∫ y, |g y| ^ 4 ∂μ :=
    (convexOn_pow (𝕜 := ℝ) 4).map_integral_le (by fun_prop) isClosed_Ici
      (.of_forall fun _ => abs_nonneg _) Integrable.of_finite Integrable.of_finite
  refine h1.trans (h2.trans (le_of_eq ?_))
  exact integral_congr_ae (.of_forall fun y => (e (g y)).symm)

private theorem toPoint {D : Trial} {f : Sample D → ℝ} (hf : Measurable f) :
    Measurable (fun ω : Path.Point D => f ω) :=
  hf.comp (fun _ h => h.nullMeasurableSet)

private theorem center_meas (D : Trial) : Measurable (expectedSelfOverlap D) :=
  (continuous_vectorMeanOverlap (n := D.N) D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D)).measurable

private theorem cs_joint (D : Trial) :
    Measurable (fun z : Level × Sample D => centeredSelf D z.1 z.2) := by
  unfold centeredSelf
  exact (measurable_uncurry_vectorSelfOverlap (n := D.N) D.profile.val D.β (oldTime D)
    (oldTimeBound D)).sub ((center_meas D).comp measurable_fst)

private theorem cs_meas (D : Trial) (q : Level) :
    Measurable (fun ω : Sample D => centeredSelf D q ω) := by
  unfold centeredSelf selfOverlap
  exact (measurable_vectorSelfOverlap _ _ _ _ _).sub_const _

private theorem side_meas (D : Trial) (ht : 0 < D.ρ) {j : ℕ} (x : JointTimes j)
    (G : JointTest j D.N) (hG : IgnoresMovingPair (D := D) G (none,false) (none,true)) :
    Measurable (fun ω : Path.Point D => jointSideAverage D x G ω) := by
  have hv : Measurable (fun ω : Sample D => expPhysVersion D x G ω) :=
    Measurable.comp
      (g := fun z : (JointTimes j × JointTest j D.N) × Sample D => expPhysVersion D z.1.1 z.1.2 z.2)
      (f := fun ω : Sample D => ((x, G), ω)) (physVersion D ht j).1 measurable_prodMk_left
  have he : (fun ω : Path.Point D => jointSideAverage D x G ω) =
      fun ω : Path.Point D => expPhysVersion D x G ω :=
    funext fun ω => (physVersion D ht j).2 x G hG ω
  rw [he]
  exact toPoint hv

private theorem side_bound (D : Trial) {j : ℕ} (x : JointTimes j) (G : JointTest j D.N)
    (ω : Path.Point D) : |jointSideAverage D x G ω| ≤ ∑ y, |G y| := by
  unfold jointSideAverage
  dsimp only
  have hmk : IsMarkovKernel ((comb (jointPast x.1)).trialSideKernel D) :=
    (comb (jointPast x.1)).trialSideKernel_markov D
  have : IsProbabilityMeasure ((comb (jointPast x.1)).trialSideKernel D ω) :=
    hmk.isProbabilityMeasure ω
  have h := norm_integral_le_of_norm_le_const (μ := (comb (jointPast x.1)).trialSideKernel D ω)
    (C := ∑ y, |G y|) (f := fun y => G (fun o => readSideName D (comb (jointPast x.1)) y (.inl o)))
    (.of_forall fun y => by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun y => |G y|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ _))
  simpa using h

private theorem cs4_bound (D : Trial) (ht : 0 < D.ρ) (q : Level) {W : ℝ} (hW : 0 < W) :
    (∫ ω, |centeredSelf D q ω / W| ^ 4 ∂Path.law D) ≤ Path.replicaMoment D q W 4 := by
  have hm : Measurable (fun ω : Sample D => |centeredSelf D q ω / W| ^ 4) :=
    ((cs_meas D q).div_const W).abs.pow_const 4
  rw [Energy.integral_measure_completion _ _ hm]
  exact centeredSelf_moment_le_replica D ht q hW 4

private theorem side_jensen (D : Trial) {j : ℕ} (x : JointTimes j) (G : JointTest j D.N)
    (ω : Path.Point D) :
    (jointSideAverage D x G ω) ^ 4 ≤ jointSideAverage D x (fun y => (G y) ^ 4) ω := by
  unfold jointSideAverage
  dsimp only
  have hmk : IsMarkovKernel ((comb (jointPast x.1)).trialSideKernel D) :=
    (comb (jointPast x.1)).trialSideKernel_markov D
  have : IsProbabilityMeasure ((comb (jointPast x.1)).trialSideKernel D ω) :=
    hmk.isProbabilityMeasure ω
  have hsing := CompactShape.forestOutcomeSingleton (S := Configuration D.N)
    (comb (jointPast x.1)).sideShape
  exact jensen4 _ (fun y => G (fun o => readSideName D (comb (jointPast x.1)) y (.inl o)))

set_option maxHeartbeats 800000 in
private theorem chart (D : Trial) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hN : 2 ≤ D.N) (hc : WeakClock D)
    (hV : VarianceClockMassTransport D) (hS : SpineReadoutStatement) {j : ℕ} (x : JointTimes j)
    (hx : x ∈ jointDomain D j (· ≤ ·)) (G : JointTest j D.N)
    (hG : IgnoresMovingPair (D := D) G (none,false) (none,true))
    (hY : jointExpect D ht.1 (jointTree x) G = 0) {P W : ℝ} (hP : 1 ≤ P) (hW : 0 < W)
    (h4 : jointExpect D ht.1 (jointTree x) (fun y => (G y) ^ 4) ≤ P)
    (hR : Path.replicaMoment D x.2 W 4 ≤ P) :
    jointExpect D ht.1 (jointTree x) (timesOverlap G (none,false) (none,true)) =
        ∫ ω, jointSideAverage D x G ω * centeredSelf D x.2 ω ∂Path.law D ∧
    |∫ ω, jointSideAverage D x G ω * centeredSelf D x.2 ω ∂Path.law D| ≤ P * W ∧
    |∫ ω, jointSideAverage D x G ω * (centeredSelf D x.2 ω) ^ 2 ∂Path.law D| ≤ P * W ^ 2 := by
  have hG4 : IgnoresMovingPair (D := D) (fun y => (G y) ^ 4) (none,false) (none,true) :=
    fun z z' h => by simp only [hG z z' h]
  obtain ⟨-, -, hX1⟩ := hS D ht hN hc hV j x hx G hG
  obtain ⟨hI4, hY4, -⟩ := hS D ht hN hc hV j x hx _ hG4
  rw [hY, mul_zero, sub_zero] at hX1
  refine ⟨hX1, ?_⟩
  have hPL : IsProbabilityMeasure (Path.law D) := Path.lawProbability D
  have hHm : Measurable (fun ω : Path.Point D => jointSideAverage D x G ω) :=
    side_meas D ht.1 x G hG
  have hcm : Measurable (fun ω : Path.Point D => centeredSelf D x.2 ω) := toPoint (cs_meas D x.2)
  have hHb : ∀ ω, |jointSideAverage D x G ω| ≤ ∑ y, |G y| := side_bound D x G
  have hcb : ∀ ω : Path.Point D, |centeredSelf D x.2 ω| ≤ 1 :=
    fun ω => actualCenteredSelf_abs_le D x.2 ω
  have hB0 : 0 ≤ ∑ y, |G y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hH4i : Integrable (fun ω : Path.Point D =>jointSideAverage D x G ω ^ 4) (Path.law D) :=
    Integrable.of_bound (hHm.pow_const 4).aestronglyMeasurable ((∑ y, |G y|) ^ 4)
      (.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hHb ω) 4)
  have hc4i : Integrable (fun ω : Path.Point D =>|centeredSelf D x.2 ω / W| ^ 4) (Path.law D) :=
    Integrable.of_bound ((hcm.div_const W).abs.pow_const 4).aestronglyMeasurable ((1 / W) ^ 4)
      (.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_pow, abs_abs, abs_div, abs_of_pos hW]
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (hcb ω) hW.le) 4)
  have hJ : (∫ ω, jointSideAverage D x G ω ^ 4 ∂Path.law D) ≤ P := by
    refine (integral_mono hH4i hI4 (fun ω => side_jensen D x G ω)).trans ?_
    rw [← hY4]
    exact h4
  have hC : (∫ ω, |centeredSelf D x.2 ω / W| ^ 4 ∂Path.law D) ≤ P :=
    (cs4_bound D ht.1 x.2 hW).trans hR
  have hprod1 : Integrable (fun ω : Path.Point D =>jointSideAverage D x G ω * centeredSelf D x.2 ω)
      (Path.law D) :=
    Integrable.of_bound (hHm.mul hcm).aestronglyMeasurable (∑ y, |G y|)
      (.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [hHb ω, hcb ω, abs_nonneg (jointSideAverage D x G ω),
          abs_nonneg (centeredSelf D x.2 ω)])
  have hprod2 : Integrable (fun ω : Path.Point D =>jointSideAverage D x G ω * centeredSelf D x.2 ω ^ 2)
      (Path.law D) :=
    Integrable.of_bound (hHm.mul (hcm.pow_const 2)).aestronglyMeasurable (∑ y, |G y|)
      (.of_forall fun ω => by
        have h2 : |centeredSelf D x.2 ω ^ 2| ≤ 1 := by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hcb ω)
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [hHb ω, abs_nonneg (jointSideAverage D x G ω),
          abs_nonneg (centeredSelf D x.2 ω ^ 2)])
  have hR1 : Integrable (fun ω : Path.Point D =>W / 4 * (2 + jointSideAverage D x G ω ^ 4 +
      |centeredSelf D x.2 ω / W| ^ 4)) (Path.law D) :=
    (((integrable_const 2).add hH4i).add hc4i).const_mul _
  have hR2 : Integrable (fun ω : Path.Point D =>W ^ 2 / 4 * (1 + jointSideAverage D x G ω ^ 4 +
      2 * |centeredSelf D x.2 ω / W| ^ 4)) (Path.law D) :=
    (((integrable_const 1).add hH4i).add (hc4i.const_mul 2)).const_mul _
  constructor
  · refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono hprod1.abs hR1 (fun ω => pt1 _ _ W hW)).trans ?_
    have i1 : Integrable (fun ω : Path.Point D => (2:ℝ) + jointSideAverage D x G ω ^ 4)
        (Path.law D) := (integrable_const 2).add hH4i
    rw [integral_const_mul, integral_add i1 hc4i,
      integral_add (integrable_const 2) hH4i, integral_const]
    simp only [probReal_univ, one_smul]
    nlinarith
  · refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono hprod2.abs hR2 (fun ω => pt2 _ _ W hW)).trans ?_
    have i1 : Integrable (fun ω : Path.Point D => (1:ℝ) + jointSideAverage D x G ω ^ 4)
        (Path.law D) := (integrable_const 1).add hH4i
    have i2 : Integrable (fun ω : Path.Point D => 2 * |centeredSelf D x.2 ω / W| ^ 4)
        (Path.law D) := hc4i.const_mul 2
    rw [integral_const_mul, integral_add i1 i2, integral_add (integrable_const 1) hH4i,
      integral_const, integral_const_mul]
    simp only [probReal_univ, one_smul]
    have hW2 : 0 < W ^ 2 := by positivity
    nlinarith

private theorem freeMeasure_fin (D : SKUpper.Trial) : IsFiniteMeasure (freeMeasure D) := by
  unfold freeMeasure
  infer_instance

private theorem zeta_mass_le {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (hV : u.Valid) : u.ζ.real univ ≤ 1 := by
  have := hV.finite
  have := freeMeasure_fin x.D
  obtain ⟨b, hcap⟩ := hV.caps
  have hζfree : u.ζ ≤ freeMeasure x.D :=
    hcap.sub.trans (x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self)
  have h1 := ENNReal.toReal_mono (measure_ne_top (freeMeasure x.D) univ)
    ((Measure.le_iff'.mp hζfree) univ)
  have h2 : u.ζ.real univ ≤ (freeMeasure x.D).real univ := h1
  linarith [freeMeasure_real_univ_reserve x.D, x.D.floorRange.1]

private theorem chi_mass_le {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (hV : u.Valid) : u.χ.real univ ≤ 1 := by
  have := hV.finite
  have hm1 := zeta_mass_le u hV
  have hA16 : (16:ℝ) ≤ x.A := x.geometry.1
  have hA : 0 < x.A := by linarith
  have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  have hL : 0 < 2 * upperRankShift x.r x.A x.d := by
    have := upperRankShift_pos hr hA x.d
    linarith
  have h1 := (Measure.le_iff'.mp hV.scheduled) univ
  unfold scheduledRankLaw at h1
  rw [Measure.restrict_apply_univ, Measure.map_apply hV.growth.rankMeas MeasurableSet.univ,
    preimage_univ] at h1
  have hsub : scheduledRanks u.ζ x.r x.A x.d u.j ⊆ Ioo 0 (u.ζ.real univ) := by
    intro t ht
    have ht' : t ∈ Ioo 0 (u.ζ.real univ - 2 * upperRankShift x.r x.A x.d) := ht.1
    exact ⟨ht'.1, by linarith [ht'.2]⟩
  have h2 := measure_mono (μ := volume) hsub
  rw [Real.volume_Ioo, sub_zero] at h2
  have h3 : u.χ univ ≤ ENNReal.ofReal 1 :=
    h1.trans (h2.trans (ENNReal.ofReal_le_ofReal hm1))
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one h3

private theorem version_meas (D : Trial) (ht : 0 < D.ρ) (j k : ℕ) :
    Measurable (fun z : (JointTimes j × JointTest j D.N) × Sample D =>
      expPhysVersion D z.1.1 z.1.2 z.2 * centeredSelf D z.1.1.2 z.2 ^ k) := by
  have h2 : Measurable (fun z : (JointTimes j × JointTest j D.N) × Sample D => (z.1.1.2, z.2)) :=
    measurable_fst.fst.snd.prodMk measurable_snd
  exact (physVersion D ht j).1.mul (((cs_joint D).comp h2).pow_const k)

private theorem run_meas (D : Trial) (ht : 0 < D.ρ) {j : ℕ} (k : ℕ) {Z : Type}
    [MeasurableSpace Z] (χ : Measure Z) (g : Z → JointTimes j × JointTest j D.N)
    (hg : AEMeasurable g χ) :
    ∃ Φ : Z → ℝ, StronglyMeasurable Φ ∧ ∀ᵐ z ∂χ,
      Φ z = ∫ ω : Path.Point D, expPhysVersion D (g z).1 (g z).2 ω *
        centeredSelf D (g z).1.2 ω ^ k ∂Path.law D := by
  have hPL : IsProbabilityMeasure (Path.law D) := Path.lawProbability D
  set g' := hg.mk g
  have hg' : Measurable g' := hg.measurable_mk
  have hid0 : Measurable (fun ω : Path.Point D => (show Sample D from ω)) :=
    fun _ h => h.nullMeasurableSet
  have hid : Measurable (fun p : Z × Path.Point D => (show Sample D from p.2)) :=
    hid0.comp measurable_snd
  have hF : Measurable (fun p : Z × Path.Point D =>
      expPhysVersion D (g' p.1).1 (g' p.1).2 p.2 * centeredSelf D (g' p.1).1.2 p.2 ^ k) :=
    Measurable.comp (g := fun z : (JointTimes j × JointTest j D.N) × Sample D =>
      expPhysVersion D z.1.1 z.1.2 z.2 * centeredSelf D z.1.1.2 z.2 ^ k)
      (f := fun p : Z × Path.Point D => (g' p.1, (show Sample D from p.2)))
      (version_meas D ht j k) ((hg'.comp measurable_fst).prodMk hid)
  refine ⟨fun z => ∫ ω : Path.Point D, expPhysVersion D (g' z).1 (g' z).2 ω *
      centeredSelf D (g' z).1.2 ω ^ k ∂Path.law D,
    StronglyMeasurable.integral_prod_right (f := fun z (ω : Path.Point D) =>
      expPhysVersion D (g' z).1 (g' z).2 ω * centeredSelf D (g' z).1.2 ω ^ k)
      hF.stronglyMeasurable, ?_⟩
  filter_upwards [hg.ae_eq_mk] with z hz
  rw [hz]

private theorem price_mono (m : ℕ) {a k : ℕ} (h : a ≤ k) : Sides.price m a ≤ Sides.price m k := by
  unfold Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private theorem price_one (m a : ℕ) : 1 ≤ Sides.price m a := by
  unfold Sides.price
  exact one_le_pow₀ (by norm_num)

private theorem cost_of_bound {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (hV : u.Valid) {F : Z → ℝ} {C B : ℝ}
    (hF : AEStronglyMeasurable F u.χ) (hb : ∀ᵐ z ∂u.χ, |F z| ≤ C) (hC : 0 ≤ C) (hCB : C ≤ B) :
    u.Cost F B := by
  have := hV.listFinite
  have hI : Integrable F u.χ :=
    Integrable.of_bound hF C (hb.mono fun z hz => by rwa [Real.norm_eq_abs])
  refine ⟨hI, ?_⟩
  unfold listAbs
  refine (integral_mono_ae hI.abs (integrable_const C) hb).trans ?_
  rw [integral_const, smul_eq_mul]
  have h1 := chi_mass_le u hV
  have h0 : 0 ≤ u.χ.real univ := measureReal_nonneg
  nlinarith

set_option maxHeartbeats 1000000 in
private theorem low_main (hS : SpineReadoutStatement) {s : ShortScope} {n : ℕ}
    (x : ShortCase s n) {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z) (hu : u.Valid)
    (f : ShortFrame x) (w : History.Word) {a k : ℕ} (hak : a ≤ k)
    (hloc : u.Local f w a) (b : Bool) :
    u.Cost (u.moment f w b) (Sides.price w.length k * x.W) ∧
      u.Cost (u.prefixSq f w b) (Sides.price w.length k * x.W ^ 2) := by
  obtain ⟨hMarks, hStage, hHist, hMeasG, -, hMom⟩ := hloc
  have ht : x.D.ρ ∈ Ioo (0:ℝ) 1 := f.ht
  have hN : 2 ≤ x.D.N := by have := f.size; have := f.hm; omega
  have hc : WeakClock x.D := f.hc
  have hV : VarianceClockMassTransport x.D := x.geometry.2.2.1
  have hA16 : (16:ℝ) ≤ x.A := x.geometry.1
  have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  have hW : 0 < x.W := by
    show 0 < UpperFlank.width x.r x.A
    unfold UpperFlank.width
    exact mul_pos hr (Real.rpow_pos_of_pos (by linarith) _)
  set P := Sides.price w.length a
  have hP : 1 ≤ P := price_one _ _
  have hPk : P ≤ Sides.price w.length k := price_mono _ hak

  let g : Z → JointTimes (u.len w) × JointTest (u.len w) x.D.N :=
    fun z => (u.upper w b z, u.centered f w z)
  have hup : Measurable (fun z => u.upper w b z) :=
    (Measurable.of_eval fun i => hMarks.2.2.1 i).prodMk (hStage.1 b).1
  have hG : AEMeasurable (fun z => u.centered f w z) u.χ :=
    AEMeasurable.of_eval fun y => (hMeasG y).aemeasurable
  have hg : AEMeasurable g u.χ := hup.aemeasurable.prodMk hG
  obtain ⟨Φ1, hΦ1, hΦ1e⟩ := run_meas x.D ht.1 1 u.χ g hg
  obtain ⟨Φ2, hΦ2, hΦ2e⟩ := run_meas x.D ht.1 2 u.χ g hg

  have hgood : ∀ᵐ z ∂u.χ,
      u.moment f w b z = (∫ ω : Path.Point x.D, expPhysVersion x.D (g z).1 (g z).2 ω *
        centeredSelf x.D (g z).1.2 ω ^ 1 ∂Path.law x.D) ∧
      |u.moment f w b z| ≤ P * x.W ∧
      u.prefixSq f w b z = (∫ ω : Path.Point x.D, expPhysVersion x.D (g z).1 (g z).2 ω *
        centeredSelf x.D (g z).1.2 ω ^ 2 ∂Path.law x.D) ∧
      |u.prefixSq f w b z| ≤ P * x.W ^ 2 := by
    filter_upwards [hStage.2.2, hHist, hMom b] with z hst hh hm
    obtain ⟨hig, hY, -⟩ := hh.2 b
    have hdom := hst.2.2.2.2.2.2.2 b
    obtain ⟨e1, b1, b2⟩ := chart x.D ht hN hc hV hS (u.upper w b z) hdom (u.centered f w z)
      hig hY hP hW hm.1 hm.2
    have hv : ∀ ω : Path.Point x.D,
        jointSideAverage x.D (u.upper w b z) (u.centered f w z) ω =
        expPhysVersion x.D (u.upper w b z) (u.centered f w z) ω :=
      fun ω => (physVersion x.D ht.1 _).2 _ _ hig ω
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold ShortRun.moment
      rw [e1]
      exact integral_congr_ae (.of_forall fun ω => by
        beta_reduce
        rw [pow_one]
        exact congrArg (· * centeredSelf x.D (u.upper w b z).2 ω) (hv ω))
    · unfold ShortRun.moment
      rw [e1]
      exact b1
    · unfold ShortRun.prefixSq
      exact integral_congr_ae (.of_forall fun ω =>
        congrArg (· * centeredSelf x.D (u.upper w b z).2 ω ^ 2) (hv ω))
    · exact b2
  have hW0 : 0 ≤ x.W := hW.le
  have hP0 : 0 ≤ P := by linarith
  constructor
  · refine cost_of_bound u hu (C := P * x.W) ?_ (hgood.mono fun z hz => hz.2.1)
      (mul_nonneg hP0 hW0) (mul_le_mul_of_nonneg_right hPk hW0)
    refine hΦ1.aestronglyMeasurable.congr ?_
    filter_upwards [hΦ1e, hgood] with z h1 h2
    rw [h1, h2.1]
  · refine cost_of_bound u hu (C := P * x.W ^ 2) ?_ (hgood.mono fun z hz => hz.2.2.2)
      (mul_nonneg hP0 (sq_nonneg _)) (mul_le_mul_of_nonneg_right hPk (sq_nonneg _))
    refine hΦ2.aestronglyMeasurable.congr ?_
    filter_upwards [hΦ2e, hgood] with z h1 h2
    rw [h1, h2.2.2.1]

end

public theorem ShortLowMoments : SKSharp.ShortLowMomentsStatement := by
  intro hIn Z _ s a
  filter_upwards [eventually_ge_atTop a] with k hk
  exact Eventually.of_forall fun n x _ u hu f w _ hloc b =>
    low_main hIn.exp.2.2.1 x u hu f w hk hloc b

end SKSharp.Short.Proofs
