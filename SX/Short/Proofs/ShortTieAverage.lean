module
public import SX.Short.Statements.TiesPair
public import ShortMixedForkMean
public import EnergySpineTrial

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical
open QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.Spine SKSharp.Heat.MarkedNames
open SKSharp.Path SKSharp.UpperFlank

variable {X : Type}

private abbrev N1 (i : Fin 1) (b : Bool) : Name (JointName 1) := Sum.inl (some i, b)

private abbrev N2 (i : Fin 2) (b : Bool) : Name (JointName 2) := Sum.inl (some i, b)

private abbrev pair0 : CompactForest (Name (JointName 2)) :=
  .cons (.twig (N2 0 false)) (.cons (.twig (N2 0 true)) .nil)

private abbrev pair1 : CompactForest (Name (JointName 2)) :=
  .cons (.twig (N2 1 false)) (.cons (.twig (N2 1 true)) .nil)

private abbrev pairOne : CompactForest (Name (JointName 1)) :=
  .cons (.twig (N1 0 false)) (.cons (.twig (N1 0 true)) .nil)

private abbrev S1spine (q : Level) : Spine (Name (JointName 1)) :=
  Spine.fork q pairOne .hole .nil

private abbrev S2u (u : Level) : Spine (Name (JointName 2)) := Spine.fork u pair1 .hole .nil

private abbrev S2spine (q u : Level) : Spine (Name (JointName 2)) := Spine.fork q pair0 (S2u u) .nil

private theorem readTwigLeft (D : Trial) (a : Level) (e0 e1 : X) (S : Spine X) (R : CompactForest X)
    (v : SideOutcome D.N (Spine.fork a (.cons (.twig e0) (.cons (.twig e1) .nil)) S R))
    (hc : (forestShapeLabels (Spine.fork a (.cons (.twig e0) (.cons (.twig e1) .nil)) S R).sideShape).count e0 ≤ 1) :
    readSideName D (Spine.fork a (.cons (.twig e0) (.cons (.twig e1) .nil)) S R) v e0 = v.1.1 := by
  refine readName_of_occurs (.fork (Spine.fork a (.cons (.twig e0) (.cons (.twig e1) .nil)) S R).sideShape)
    v e0 hc ?_
  exact Or.inl (Or.inl (And.intro (Multiset.mem_singleton_self e0) rfl))

private theorem readTwigRight (D : Trial) (a : Level) (e0 e1 : X) (S : Spine X) (R : CompactForest X)
    (v : SideOutcome D.N (Spine.fork a (.cons (.twig e0) (.cons (.twig e1) .nil)) S R))
    (hc : (forestShapeLabels (Spine.fork a (.cons (.twig e0) (.cons (.twig e1) .nil)) S R).sideShape).count e1 ≤ 1) :
    readSideName D (Spine.fork a (.cons (.twig e0) (.cons (.twig e1) .nil)) S R) v e1 = v.1.2.1 := by
  refine readName_of_occurs (.fork (Spine.fork a (.cons (.twig e0) (.cons (.twig e1) .nil)) S R).sideShape)
    v e1 hc ?_
  exact Or.inl (Or.inr (Or.inl (And.intro (Multiset.mem_singleton_self e1) rfl)))

private theorem readNext (D : Trial) (a : Level) (L R : CompactForest X) (S : Spine X)
    (v : SideOutcome D.N (Spine.fork a L S R)) (x : X)
    (hx : x ∈ forestShapeLabels S.sideShape)
    (hc : (forestShapeLabels (Spine.fork a L S R).sideShape).count x ≤ 1) :
    readSideName D (Spine.fork a L S R) v x = readSideName D S v.2.2 x := by
  have hS : (forestShapeLabels S.sideShape).count x ≤ 1 := by
    simp only [Spine.sideShape, forestShapeLabels, shapeLabels, Multiset.count_add] at hc
    omega
  obtain ⟨σ, hσ⟩ := occursForest_exists x S.sideShape v.2.2 hx
  exact (readName_of_occurs (.fork (Spine.fork a L S R).sideShape) v x hc (.inr (.inr hσ))).trans
    (readName_of_occurs (.fork S.sideShape) v.2.2 x hS hσ).symm

private theorem sideFork_int (D : Trial) (a : Level) (L R : CompactForest X) (S : Spine X)
    (ω : Sample D) (F : ForestOutcome (Configuration D.N) (forestShapeOf L).1 → ℝ)
    (G : ForestOutcome (Configuration D.N) (forestShapeOf R).1 → ℝ) (H : SideOutcome D.N S → ℝ) :
    (∫ v : SideOutcome D.N (.fork a L S R), F v.1*(G v.2.1*H v.2.2) ∂(Spine.fork a L S R).trialSideKernel D ω) =
      (∫ l, F l ∂trialPathForest D a (forestShapeOf L).1 (forestShapeOf L).2 ω)*
        ((∫ r, G r ∂trialPathForest D a (forestShapeOf R).1 (forestShapeOf R).2 ω)*
          (∫ s, H s ∂S.trialSideKernel D ω)) := by
  let _ := forestOutcomeSingleton (S:=Configuration D.N) (forestShapeOf L).1
  let _ := forestOutcomeSingleton (S:=Configuration D.N) (forestShapeOf R).1
  let _ := forestOutcomeSingleton (S:=Configuration D.N) S.sideShape
  let _ := trialPathForest_markov D a (forestShapeOf L).1 (forestShapeOf L).2
  let _ := trialPathForest_markov D a (forestShapeOf R).1 (forestShapeOf R).2
  let _ := S.trialSideKernel_markov D
  let KL := trialPathForest D a (forestShapeOf L).1 (forestShapeOf L).2
  let KR := trialPathForest D a (forestShapeOf R).1 (forestShapeOf R).2
  let KS := S.trialSideKernel D
  let J : ForestOutcome (Configuration D.N) (forestShapeOf R).1 × SideOutcome D.N S → ℝ :=
    fun v => G v.1*H v.2
  change (∫ v : ForestOutcome (Configuration D.N) (forestShapeOf L).1 ×
    (ForestOutcome (Configuration D.N) (forestShapeOf R).1 × SideOutcome D.N S),
    F v.1*J v.2 ∂(KL ×ₖ (KR ×ₖ KS)) ω) = _
  rw [Kernel.prod_apply]
  refine (integral_prod_mul F J).trans ?_
  rw [Kernel.prod_apply]
  exact congrArg (fun r => (∫ l, F l ∂KL ω)*r) (integral_prod_mul G H)

private theorem nilOne_int (D : Trial) (a : Level) (z : Sample D) :
    (∫ _r, (1:ℝ) ∂trialPathForest D a (forestShapeOf (.nil : CompactForest X)).1
      (forestShapeOf (.nil : CompactForest X)).2 z) = 1 := by
  let _ := trialPathForest_markov D a (forestShapeOf (.nil : CompactForest X)).1
    (forestShapeOf (.nil : CompactForest X)).2
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]

private theorem oneFork_int (D : Trial) (a : Level) (L : CompactForest X) (ω : Sample D)
    (F : ForestOutcome (Configuration D.N) (forestShapeOf L).1 → ℝ) :
    (∫ v : SideOutcome D.N (Spine.fork a L .hole .nil), F v.1 ∂(Spine.fork a L .hole .nil).trialSideKernel D ω) =
      ∫ l, F l ∂trialPathForest D a (forestShapeOf L).1 (forestShapeOf L).2 ω := by
  let _ := trialPathForest_markov D a (forestShapeOf (.nil : CompactForest X)).1
    (forestShapeOf (.nil : CompactForest X)).2
  let _ := (Spine.hole : Spine X).trialSideKernel_markov D
  have h := sideFork_int D a L .nil .hole ω F (fun _ => 1) (fun _ => 1)
  simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul, one_mul] using h

private theorem fin_prod_integral (N : ℕ) (μ : Measure (Configuration N)) [IsProbabilityMeasure μ]
    (g : Configuration N × Configuration N → ℝ) :
    (∫ y, g y ∂(μ.prod μ)) = ∑ σ, ∑ τ, μ.real {σ} * (μ.real {τ} * g (σ, τ)) := by
  rw [integral_prod _ Integrable.of_finite, integral_fintype]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_eq_mul, integral_fintype]
  simp [smul_eq_mul, Finset.mul_sum]
  all_goals exact Integrable.of_finite

private theorem clip_pathPair (D : Trial) (H : ℝ) (q : Level) (ω : Path.Point D) :
    pathPairRead D q (fun y => centeredPairClipAt D H q y.1 y.2) ω = projectedClipAt D H q ω := by
  unfold pathPairRead
  have hw : ∀ σ, jointSpinWeight D q ω σ = (draw D q ω).real {σ} := fun σ => rfl
  have hint : ∫ y, centeredPairClipAt D H q y.1 y.2 ∂((draw D q ω).prod (draw D q ω)) =
      (∫ y, SKUpper.clip H (overlap D.N y.1 y.2 - expectedSelfOverlap D q)
        ∂((draw D q ω).prod (draw D q ω))) - clipMeanAt D H q := by
    unfold centeredPairClipAt
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ, one_smul]
  rw [hint, fin_prod_integral D.N (draw D q ω) (fun y => SKUpper.clip H (overlap D.N y.1 y.2 - expectedSelfOverlap D q))]
  unfold projectedClipAt pairClipAt
  simp only [hw]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring

private theorem prod_dirac_pair (N : ℕ) (μ : Measure (Configuration N)) [IsFiniteMeasure μ]
    (g : Configuration N × Configuration N → ℝ) :
    (∫ l, g (l.1, l.2.1) ∂(μ.prod (μ.prod (Measure.dirac ())))) = ∫ y, g y ∂(μ.prod μ) := by
  rw [integral_prod _ Integrable.of_finite, integral_prod _ Integrable.of_finite]
  congr 1
  funext a
  rw [integral_prod _ Integrable.of_finite]
  simp

private theorem pairTwig_eq (D : Trial) (a : Level) (e0 e1 : X) (ω : Path.Point D)
    (F : PairSpin D → ℝ) :
    (∫ l, F (l.1, l.2.1) ∂trialPathForest D a
        (forestShapeOf (.cons (.twig e0) (.cons (.twig e1) .nil) : CompactForest X)).1
        (forestShapeOf (.cons (.twig e0) (.cons (.twig e1) .nil) : CompactForest X)).2 ω) =
      pathPairRead D a F ω := by
  have tfk : ∀ (x : VectorState D.N)
      (c : forestClocks (CompactForestShape.cons (CompactShape.leaf (e0 ::ₘ 0))
        (CompactForestShape.cons (CompactShape.leaf (e1 ::ₘ 0)) CompactForestShape.nil))),
      trialForestKernel D a (CompactForestShape.cons (CompactShape.leaf (e0 ::ₘ 0))
        (CompactForestShape.cons (CompactShape.leaf (e1 ::ₘ 0)) CompactForestShape.nil)) c x =
        (stateDraw D a x).prod ((stateDraw D a x).prod (Measure.dirac ())) := by
    intro x c
    simp only [trialForestKernel, trialTreeKernel]
    rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.const_apply]
  have key : ∀ (x : VectorState D.N)
      (c : forestClocks (CompactForestShape.cons (CompactShape.leaf (e0 ::ₘ 0))
        (CompactForestShape.cons (CompactShape.leaf (e1 ::ₘ 0)) CompactForestShape.nil))),
      (∫ l, F (l.1, l.2.1) ∂(trialForestKernel D a (CompactForestShape.cons (CompactShape.leaf (e0 ::ₘ 0))
        (CompactForestShape.cons (CompactShape.leaf (e1 ::ₘ 0)) CompactForestShape.nil)) c x)) =
      ∫ y, F y ∂((stateDraw D a ×ₖ stateDraw D a) x) := by
    intro x c
    rw [tfk x c, Kernel.prod_apply]
    exact prod_dirac_pair D.N (stateDraw D a x) (fun y => F y)
  exact (key (SKSharp.Thermal.vectorTrialObservation D a ω.1)
    (forestShapeOf (.cons (.twig e0) (.cons (.twig e1) .nil) : CompactForest X)).2).trans
    (pathPairRead_state D a F ω).symm

private theorem part1_pt (D : Trial) (H : ℝ) (q u : Level) (ω : Path.Point D) :
    jointSideAverage D (![q],u) (shortTieClip D H q) ω = projectedClipAt D H q ω := by
  have hS1 : Placement.comb (jointPast (![q] : Fin 1 → Level)) = S1spine q := rfl
  have hc0 : (forestShapeLabels (S1spine q).sideShape).count (N1 0 false) ≤ 1 := by
    simp [Spine.sideShape, forestShapeLabels, shapeLabels, CompactTree.twig, forestShapeOf,
      CompactShape.shapeOf, N1]
  have hc1 : (forestShapeLabels (S1spine q).sideShape).count (N1 0 true) ≤ 1 := by
    simp [Spine.sideShape, forestShapeLabels, shapeLabels, CompactTree.twig, forestShapeOf,
      CompactShape.shapeOf, N1]
  show (∫ y, shortTieClip D H q (fun o => readSideName D (Placement.comb (jointPast (![q] : Fin 1 → Level))) y (.inl o))
    ∂(Placement.comb (jointPast (![q] : Fin 1 → Level))).trialSideKernel D ω) = projectedClipAt D H q ω
  rw [hS1]
  have hfun : (fun y : SideOutcome D.N (S1spine q) =>
      shortTieClip D H q (fun o => readSideName D (S1spine q) y (.inl o))) =
      fun y => centeredPairClipAt D H q y.1.1 y.1.2.1 := by
    funext y
    show centeredPairClipAt D H q (readSideName D (S1spine q) y (N1 0 false))
      (readSideName D (S1spine q) y (N1 0 true)) = _
    rw [readTwigLeft D q (N1 0 false) (N1 0 true) .hole .nil y (by convert hc0),
      readTwigRight D q (N1 0 false) (N1 0 true) .hole .nil y (by convert hc1)]
  rw [hfun]
  exact (oneFork_int D q pairOne ω (fun l => centeredPairClipAt D H q l.1 l.2.1)).trans
    ((pairTwig_eq D q (N1 0 false) (N1 0 true) ω (fun y => centeredPairClipAt D H q y.1 y.2)).trans
      (clip_pathPair D H q ω))

private theorem read_u_first (D : Trial) (q u : Level) (y : SideOutcome D.N (S2spine q u))
    (hx : N2 1 false ∈ forestShapeLabels (S2u u).sideShape)
    (hc : (forestShapeLabels (S2spine q u).sideShape).count (N2 1 false) ≤ 1)
    (hcu : (forestShapeLabels (S2u u).sideShape).count (N2 1 false) ≤ 1) :
    readSideName D (S2spine q u) y (N2 1 false) = y.2.2.1.1 := by
  rw [readNext D q pair0 .nil (S2u u) y (N2 1 false) hx (by convert hc)]
  exact readTwigLeft D u (N2 1 false) (N2 1 true) .hole .nil y.2.2 (by convert hcu)

private theorem read_u_second (D : Trial) (q u : Level) (y : SideOutcome D.N (S2spine q u))
    (hx : N2 1 true ∈ forestShapeLabels (S2u u).sideShape)
    (hc : (forestShapeLabels (S2spine q u).sideShape).count (N2 1 true) ≤ 1)
    (hcu : (forestShapeLabels (S2u u).sideShape).count (N2 1 true) ≤ 1) :
    readSideName D (S2spine q u) y (N2 1 true) = y.2.2.1.2.1 := by
  rw [readNext D q pair0 .nil (S2u u) y (N2 1 true) hx (by convert hc)]
  exact readTwigRight D u (N2 1 false) (N2 1 true) .hole .nil y.2.2 (by convert hcu)

private theorem part2_pt (D : Trial) (H W : ℝ) (q u : Level) (ω : Path.Point D) :
    jointSideAverage D (![q,u],u) (shortTieMixed D H W q u) ω =
      projectedClipAt D H q ω * (pathPairRead D u (centeredDrawOverlap D u) ω / (H*W)) := by
  have hS2 : Placement.comb (jointPast (![q,u] : Fin 2 → Level)) = S2spine q u := rfl
  have hc00 : (forestShapeLabels (S2spine q u).sideShape).count (N2 0 false) ≤ 1 := by
    simp [Spine.sideShape, forestShapeLabels, shapeLabels, CompactTree.twig, forestShapeOf,
      CompactShape.shapeOf, N2]
  have hc01 : (forestShapeLabels (S2spine q u).sideShape).count (N2 0 true) ≤ 1 := by
    simp [Spine.sideShape, forestShapeLabels, shapeLabels, CompactTree.twig, forestShapeOf,
      CompactShape.shapeOf, N2]
  have hc10 : (forestShapeLabels (S2spine q u).sideShape).count (N2 1 false) ≤ 1 := by
    simp [Spine.sideShape, forestShapeLabels, shapeLabels, CompactTree.twig, forestShapeOf,
      CompactShape.shapeOf, N2]
  have hc11 : (forestShapeLabels (S2spine q u).sideShape).count (N2 1 true) ≤ 1 := by
    simp [Spine.sideShape, forestShapeLabels, shapeLabels, CompactTree.twig, forestShapeOf,
      CompactShape.shapeOf, N2]
  have hcu0 : (forestShapeLabels (S2u u).sideShape).count (N2 1 false) ≤ 1 := by
    simp [Spine.sideShape, forestShapeLabels, shapeLabels, CompactTree.twig, forestShapeOf,
      CompactShape.shapeOf, N2]
  have hcu1 : (forestShapeLabels (S2u u).sideShape).count (N2 1 true) ≤ 1 := by
    simp [Spine.sideShape, forestShapeLabels, shapeLabels, CompactTree.twig, forestShapeOf,
      CompactShape.shapeOf, N2]
  have hx0 : N2 1 false ∈ forestShapeLabels (S2u u).sideShape := by
    simp [Spine.sideShape, forestShapeLabels, shapeLabels, CompactTree.twig, forestShapeOf,
      CompactShape.shapeOf, N2]
  have hx1 : N2 1 true ∈ forestShapeLabels (S2u u).sideShape := by
    simp [Spine.sideShape, forestShapeLabels, shapeLabels, CompactTree.twig, forestShapeOf,
      CompactShape.shapeOf, N2]
  show (∫ y, shortTieMixed D H W q u (fun o => readSideName D (Placement.comb (jointPast (![q,u] : Fin 2 → Level))) y (.inl o))
    ∂(Placement.comb (jointPast (![q,u] : Fin 2 → Level))).trialSideKernel D ω) = _
  rw [hS2]
  have hfun : (fun y : SideOutcome D.N (S2spine q u) =>
      shortTieMixed D H W q u (fun o => readSideName D (S2spine q u) y (.inl o))) =
      fun y => centeredPairClipAt D H q y.1.1 y.1.2.1 *
        (1 * (centeredDrawOverlap D u (y.2.2.1.1, y.2.2.1.2.1) / (H*W))) := by
    funext y
    show centeredPairClipAt D H q (readSideName D (S2spine q u) y (N2 0 false))
        (readSideName D (S2spine q u) y (N2 0 true)) *
        (overlap D.N (readSideName D (S2spine q u) y (N2 1 false))
          (readSideName D (S2spine q u) y (N2 1 true)) - expectedSelfOverlap D u) / (H*W) = _
    rw [readTwigLeft D q (N2 0 false) (N2 0 true) (S2u u) .nil y (by convert hc00),
      readTwigRight D q (N2 0 false) (N2 0 true) (S2u u) .nil y (by convert hc01),
      read_u_first D q u y hx0 (by convert hc10) (by convert hcu0),
      read_u_second D q u y hx1 (by convert hc11) (by convert hcu1)]
    simp only [centeredDrawOverlap]
    ring
  rw [hfun]
  have hA : (∫ l, centeredPairClipAt D H q l.1 l.2.1 ∂trialPathForest D q
      (forestShapeOf pair0).1 (forestShapeOf pair0).2 ω) = projectedClipAt D H q ω :=
    (pairTwig_eq D q (N2 0 false) (N2 0 true) ω (fun y => centeredPairClipAt D H q y.1 y.2)).trans
      (clip_pathPair D H q ω)
  have hB : (∫ s, centeredDrawOverlap D u (s.1.1, s.1.2.1) / (H*W) ∂(S2u u).trialSideKernel D ω) =
      pathPairRead D u (centeredDrawOverlap D u) ω / (H*W) := by
    refine (oneFork_int D u pair1 ω (fun l => centeredDrawOverlap D u (l.1, l.2.1) / (H*W))).trans ?_
    rw [integral_div, pairTwig_eq D u (N2 1 false) (N2 1 true) ω (centeredDrawOverlap D u)]
  refine (sideFork_int D q pair0 .nil (S2u u) ω (fun l => centeredPairClipAt D H q l.1 l.2.1)
    (fun _ => 1) (fun s => centeredDrawOverlap D u (s.1.1, s.1.2.1) / (H*W))).trans ?_
  rw [hA, hB, nilOne_int (X := Name (JointName 2)) D q ω, one_mul]

public theorem ShortTieAverage : SKSharp.ShortTieAverageStatement := by
  intro d H W _ _ q u _
  unfold SKSharp.ShortTieAverage
  refine ⟨Filter.Eventually.of_forall fun ω => part1_pt d.D H q u ω, ?_⟩
  filter_upwards [pathPairRead_centered d.D d.ht.1 u] with ω hω
  rw [part2_pt d.D H W q u ω, hω]
  ring

end SKSharp.Short.Proofs
