module
public import SX.Expand.Statements.PhysicalProduct

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Expand.Proofs
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Heat.Spine UpperFlank
open ProbabilityTheory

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

private def fillName (D : Trial) {j : ℕ} (v : Fin j → Path.PairSpin D) :
    Name (JointName j) → Configuration D.N :=
  Sum.elim (expPhysFill D v) (fun _ => default)

private theorem mem_jointPast {j : ℕ} (u : Fin j → Level) (e : Level × Name (JointName j) × Name (JointName j)) :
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

public theorem PhysicalSideWeight : SKSharp.ExpPhysSideWeightStatement := by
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

end SKSharp.Expand.Proofs
