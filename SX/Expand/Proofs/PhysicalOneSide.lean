module
public import SX.Expand.Statements.PhysicalClip

namespace SKSharp.Expand.Proofs

open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Heat.Spine Heat.CompactShape Thermal

noncomputable section

private abbrev oneSideSpine (q : Level) : Spine (Name (Fin 4)) :=
  Spine.fork q (Spine.two (Sum.inl (0 : Fin 4)) (Sum.inl 1)) .hole .nil

private theorem expPhysOne_eq (q : Level) : expPhysOne q = oneSideSpine q := rfl

private abbrev twoLeftKernel (D : Trial) (q : Level) (a b : Name (Fin 4)) :
    Kernel (Sample D) (ForestOutcome (Configuration D.N) (forestShapeOf (Spine.two a b)).1) :=
  trialPathForest D q (forestShapeOf (Spine.two a b)).1 (forestShapeOf (Spine.two a b)).2

private abbrev nilForestKernel (D : Trial) (q : Level) :
    Kernel (Sample D) (ForestOutcome (Configuration D.N)
      (forestShapeOf (CompactForest.nil : CompactForest (Name (Fin 4)))).1) :=
  trialPathForest D q (forestShapeOf (CompactForest.nil : CompactForest (Name (Fin 4)))).1
    (forestShapeOf (CompactForest.nil : CompactForest (Name (Fin 4)))).2

private theorem nilForest_apply (D : Trial) (q : Level) (w : Sample D) :
    nilForestKernel D q w = Measure.dirac () := rfl

private theorem trialForest_two (D : Trial) (q : Level) (a b : Name (Fin 4)) :
    trialForestKernel D q (forestShapeOf (Spine.two a b)).1 (forestShapeOf (Spine.two a b)).2 =
      stateDraw D q ×ₖ (stateDraw D q ×ₖ Kernel.const _ (Measure.dirac ())) := rfl

private theorem twoLeft_markov (D : Trial) (q : Level) (a b : Name (Fin 4)) :
    IsMarkovKernel (twoLeftKernel D q a b) :=
  trialPathForest_markov D q (forestShapeOf (Spine.two a b)).1 (forestShapeOf (Spine.two a b)).2

private theorem nilForest_markov (D : Trial) (q : Level) :
    IsMarkovKernel (nilForestKernel D q) :=
  trialPathForest_markov D q (forestShapeOf (CompactForest.nil : CompactForest (Name (Fin 4)))).1
    (forestShapeOf (CompactForest.nil : CompactForest (Name (Fin 4)))).2

private theorem sideLeft_x {n : ℕ} (q : Level) {x y : Name (Fin 4)} (hxy : x ≠ y)
    (s : Spine.SideOutcome n (.fork q (Spine.two x y) .hole .nil)) :
    (Spine.fork q (Spine.two x y) .hole .nil).readSide s x = s.1.1 := by
  apply readName_of_occurs
  · simp [Spine.sideShape, shapeLabels, forestShapeLabels, forestShapeOf, shapeOf, Spine.two,
      CompactTree.twig, hxy]
  · exact Or.inl (Or.inl ⟨Multiset.mem_cons_self ..,rfl⟩)

private theorem sideLeft_y {n : ℕ} (q : Level) {x y : Name (Fin 4)} (hxy : x ≠ y)
    (s : Spine.SideOutcome n (.fork q (Spine.two x y) .hole .nil)) :
    (Spine.fork q (Spine.two x y) .hole .nil).readSide s y = s.1.2.1 := by
  apply readName_of_occurs
  · simp [Spine.sideShape, shapeLabels, forestShapeLabels, forestShapeOf, shapeOf, Spine.two,
      CompactTree.twig, hxy.symm]
  · exact Or.inl (Or.inr (Or.inl ⟨Multiset.mem_cons_self ..,rfl⟩))

private theorem pairProd_integral (D : Trial) (ν : Measure (Configuration D.N))
    [IsFiniteMeasure ν] (H : Path.PairSpin D → ℝ) :
    (∫ z : Configuration D.N × (Configuration D.N × Unit), H (z.1, z.2.1)
      ∂(ν.prod (ν.prod (Measure.dirac ())))) = ∫ y, H y ∂(ν.prod ν) := by
  have inner : ∀ c : Configuration D.N,
      (∫ w : Configuration D.N × Unit, H (c, w.1) ∂(ν.prod (Measure.dirac ()))) =
        ∫ d, H (c, d) ∂ν := by
    intro c
    rw [integral_prod _ Integrable.of_finite]
    simp
  refine (integral_prod _ Integrable.of_finite).trans ?_
  refine (integral_congr_ae (Filter.Eventually.of_forall inner)).trans ?_
  exact (integral_prod _ Integrable.of_finite).symm

private theorem sideProd_integral (D : Trial)
    (ν : Measure (Configuration D.N × (Configuration D.N × Unit))) [IsFiniteMeasure ν]
    (F : Path.PairSpin D → ℝ) :
    (∫ z : (Configuration D.N × (Configuration D.N × Unit)) × (Unit × Unit),
        F (z.1.1, z.1.2.1) ∂(ν.prod ((Measure.dirac ()).prod (Measure.dirac ())))) =
      ∫ y, F (y.1, y.2.1) ∂ν := by
  have inner : ∀ x : Configuration D.N × (Configuration D.N × Unit),
      (∫ w : Unit × Unit, F (x.1, x.2.1) ∂((Measure.dirac ()).prod (Measure.dirac ()))) =
        F (x.1, x.2.1) := by
    intro x
    simp
  refine (integral_prod _ Integrable.of_finite).trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall inner)

private theorem twoLeft_finite (D : Trial) (q : Level) (a b : Name (Fin 4)) (w : Sample D) :
    IsFiniteMeasure (twoLeftKernel D q a b w) := by
  have := twoLeft_markov D q a b
  exact inferInstance

private theorem twoLeft_measure (D : Trial) (q : Level) (a b : Name (Fin 4)) (w : Sample D) :
    twoLeftKernel D q a b w =
      (stateDraw D q (vectorTrialObservation D q (Prod.fst w))).prod
        ((stateDraw D q (vectorTrialObservation D q (Prod.fst w))).prod (Measure.dirac ())) := by
  refine (DFunLike.congr_fun (trialForest_two D q a b)
    (vectorTrialObservation D q (Prod.fst w))).trans ?_
  exact (Kernel.prod_apply _ _ _).trans
    (congrArg (fun m => (stateDraw D q (vectorTrialObservation D q (Prod.fst w))).prod m)
      (Kernel.prod_apply _ _ _))

private theorem oneSide_measure (D : Trial) (q : Level) (w : Sample D) :
    (oneSideSpine q).trialSideKernel D w =
      (twoLeftKernel D q (Sum.inl 0) (Sum.inl 1) w).prod
        ((Measure.dirac ()).prod (Measure.dirac ())) := by
  have := twoLeft_markov D q (Sum.inl 0) (Sum.inl 1)
  have := nilForest_markov D q
  have := Spine.trialSideKernel_markov D (Spine.hole : Spine (Name (Fin 4)))
  refine (Kernel.prod_apply _ _ _).trans ?_
  exact congrArg (fun m => (twoLeftKernel D q (Sum.inl 0) (Sum.inl 1) w).prod m)
    ((Kernel.prod_apply _ _ _).trans (congrArg₂ Measure.prod (nilForest_apply D q w) rfl))

private theorem twoForest_path (D : Trial) (q : Level) (a b : Name (Fin 4))
    (H : Path.PairSpin D → ℝ) (ω : Sample D) :
    (∫ z : Configuration D.N × (Configuration D.N × Unit), H (z.1, z.2.1)
      ∂(twoLeftKernel D q a b ω)) = pathPairRead D q H ω := by
  refine (congrArg (fun m => ∫ z : Configuration D.N × (Configuration D.N × Unit),
    H (z.1, z.2.1) ∂m) (twoLeft_measure D q a b ω)).trans ?_
  refine (pairProd_integral D _ H).trans ?_
  exact (congrArg (fun m => ∫ y, H y ∂m) (Kernel.prod_apply _ _ _)).symm.trans
    (pathPairRead_state D q H ω).symm

private theorem oneSide_read (D : Trial) (q : Level) (F : Path.PairSpin D → ℝ) (ω : Sample D) :
    rawPrefixRead D (expPhysOne q) (expPhysFirst D F) ω = pathPairRead D q F ω := by
  have hne : (Sum.inl (0 : Fin 4) : Name (Fin 4)) ≠ Sum.inl 1 := by decide
  have hfirst : ∀ z : Spine.SideOutcome D.N (oneSideSpine q),
      expPhysFirst D F (fun o : Fin 4 => (oneSideSpine q).readSide z (Sum.inl o)) =
        F (z.1.1, z.1.2.1) := by
    intro z
    unfold expPhysFirst
    exact congrArg₂ (fun u v => F (u, v)) (sideLeft_x q hne z) (sideLeft_y q hne z)
  have hA : rawPrefixRead D (expPhysOne q) (expPhysFirst D F) ω =
      ∫ z : Spine.SideOutcome D.N (oneSideSpine q), F (z.1.1, z.1.2.1)
        ∂((oneSideSpine q).trialSideKernel D ω) := by
    unfold rawPrefixRead
    exact integral_congr_ae (Filter.Eventually.of_forall hfirst)
  have hB := @sideProd_integral D (twoLeftKernel D q (Sum.inl 0) (Sum.inl 1) ω)
    (twoLeft_finite D q (Sum.inl 0) (Sum.inl 1) ω) F
  exact hA.trans ((congrArg (fun m => ∫ z : Spine.SideOutcome D.N (oneSideSpine q),
    F (z.1.1, z.1.2.1) ∂m) (oneSide_measure D q ω)).trans
      (hB.trans (twoForest_path D q (Sum.inl 0) (Sum.inl 1) F ω)))

private theorem oneSide_ignores (D : Trial) (F : Path.PairSpin D → ℝ) :
    IgnoresMovingPair (D := D) (expPhysFirst D F) 2 3 := by
  unfold IgnoresMovingPair
  intro z z' h
  unfold expPhysFirst
  rw [h 0 (by decide) (by decide), h 1 (by decide) (by decide)]

private theorem oneSide_chart (q p : Level) (hq0 : (0 : Level) ≤ q) (hqp : q ≤ p) :
    expPhysChart (expPhysOne q) 2 3 p := by
  unfold expPhysChart
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Spine.pairChart
    rw [Spine.clockOrdered_plug, expPhysOne_eq]
    simp [Spine.ordered, Spine.sideOrdered, Spine.cut, Spine.two, CompactTree.twig,
      forestShapeOf, shapeOf, SKSharp.Scalar.scalarPairTree, CompactShape.clockOrdered,
      CompactShape.forestClockOrdered, hq0, hqp]
  · have e : (expPhysOne q).pairChart (Sum.inl (2 : Fin 4)) (Sum.inl 3) p =
        combTree (Sum.inl (2 : Fin 4)) (Sum.inl 3) p [(q, Sum.inl 0, Sum.inl 1)] := rfl
    have hnd : (↑([Sum.inl (0 : Fin 4), Sum.inl 1, Sum.inl 2, Sum.inl 3] :
        List (Name (Fin 4))) : Multiset (Name (Fin 4))).Nodup := by
      rw [Multiset.coe_nodup]
      decide
    rw [e, comb_labels]
    exact hnd
  · rw [expPhysOne_eq]
    simp [Spine.sideOrdered, Spine.two, CompactTree.twig, forestShapeOf, shapeOf,
      CompactShape.forestClockOrdered, CompactShape.clockOrdered]
  · rw [expPhysOne_eq]
    show Multiset.Nodup (↑([Sum.inl (0 : Fin 4), Sum.inl 1] : List (Name (Fin 4))) :
      Multiset (Name (Fin 4)))
    rw [Multiset.coe_nodup]
    decide
  · intro o h2 h3
    rw [expPhysOne_eq]
    fin_cases o
    · show Sum.inl (0 : Fin 4) ∈ (↑([Sum.inl (0 : Fin 4), Sum.inl 1] : List (Name (Fin 4))) :
        Multiset (Name (Fin 4)))
      simp
    · show Sum.inl (1 : Fin 4) ∈ (↑([Sum.inl (0 : Fin 4), Sum.inl 1] : List (Name (Fin 4))) :
        Multiset (Name (Fin 4)))
      simp
    · exact (h2 rfl).elim
    · exact (h3 rfl).elim

end

public theorem PhysicalOneSide : SKSharp.ExpPhysOneSideStatement := by
  unfold SKSharp.ExpPhysOneSideStatement
  intro D q p hqp
  have hq0 : (0 : Level) ≤ q := q.2.1
  exact ⟨oneSide_chart q p hq0 hqp, fun F => ⟨oneSide_ignores D F, fun ω => oneSide_read D q F ω⟩⟩

end SKSharp.Expand.Proofs
