module
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Assemblies.III.TaylorEndpointRankChartsV2
public import SKUpper.Route.Marked.QuadraticRestorationNativeDerivative

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace SKUpper.Route.MarkedHeat.CubicRestoration

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

private theorem active_axis (t x : ℝ) : sourceAxis (sourceFace 0 t) 1 x = sourceFace 0 x := by
  funext i
  fin_cases i <;> simp [sourceAxis, sourceFace, Matrix.cons_val_zero, Matrix.cons_val_one]

def restoredLeafSlope {D : Trial} (A : SourceChoices D) (t : ℝ) (X : SplitRawTreeTest D) : ℝ :=
  let rest : RawTreeTest D := ⟨X.arity, X.history, X.restTest⟩
  originalTestValue D (sourceFace 0 0) X.history.original X.scalarTest *
    sourceJet A (sourceFace 0 t) [1] [rest]

theorem restoredLeafSlope_eq_ranked {D : Trial} (A : SourceChoices D) (t : ℝ)
    (X : SplitRawTreeTest D) :
    restoredLeafSlope A t X = originalTestValue D (sourceFace 0 0) X.history.original X.scalarTest *
      (incidentVariance D / 2 * rankedSourceEvaluation D X.history.skeleton
        (rankedSourceTests D (A X.arity X.history) (sourceFace 0 t) 1 X.restTest)) := by
  let rest : RawTreeTest D := ⟨X.arity, X.history, X.restTest⟩
  let ζ := sourceFace 0 t
  let F := sourcePairTest D 1 (sourceDefect D)
  have insert (B : AddressedAppend X.history) :
      (rest.insert B F).value ζ = graftValue D ζ 1 (addressedGraft B) X.restTest := by
    unfold RawTreeTest.value RawTreeTest.insert originalTestValue insertedTest graftValue
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => (mul_assoc _ _ _).symm
  have independent (H : HistoryTree 2) :
      (rawIndependentTest D H F).value ζ = graftValue D ζ 1 (pairGraft H.original) (fun _ => 1) := by
    unfold RawTreeTest.value originalTestValue rawIndependentTest graftValue
    apply integral_congr_ae
    filter_upwards with y
    dsimp [F, sourcePairTest, sourceRestOverlap, sourceDefect, sourceProbeFeature, pairGraft, probeSite]
    rw [one_mul]
  change _ * sourceJet A ζ [1] [rest] = _
  simp only [sourceJet.eq_2, differentiateSourceProduct, List.append_nil, add_zero]
  congr 2
  change sourceEvaluationFor rest (A X.arity X.history) F
    (fun factors => (factors.map (fun Y => Y.value ζ)).prod) = _
  simp only [sourceEvaluationFor, rankedSourceTests, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, insert, independent]
  rfl

theorem splitValue_hasDerivWithinAt (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (domain : sourceTestDomain D K trial)
    {A : SourceChoices D} (hA : RealizedSourceChoices D A) (X : SplitRawTreeTest D)
    (arity : 0 < X.arity) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt X.value (restoredLeafSlope A t X) (Icc 0 1) t := by
  let rest : RawTreeTest D := ⟨X.arity, X.history, X.restTest⟩
  have hpos : ∀ Y ∈ [rest], 0 < (Y : RawTreeTest D).arity := List.forall_mem_singleton.2 arity
  have valueAt : ((sourceFace 0 t) 1 : ℝ) = t := by
    change (sourceParameter t : ℝ) = t
    simp [sourceParameter, projIcc_of_mem zero_le_one ht]
  have hd := (jets D K trial domain A hA [rest] hpos [] (sourceFace 0 t) 1 (by decide)).2.2
  simp only [active_axis, valueAt, List.nil_append] at hd
  change HasDerivWithinAt (fun x => X.value x) (restoredLeafSlope A t X) (Icc 0 1) t
  simpa only [SplitRawTreeTest.value, restoredLeafSlope, rest, sourceJet.eq_1, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, RawTreeTest.value] using hd.const_mul
      (originalTestValue D (sourceFace 0 0) X.history.original X.scalarTest)

def restoredProductSlope {D : Trial} (A : SourceChoices D) (t : ℝ) :
    List (SplitRawTreeTest D) → ℝ
  | [] => 0
  | X :: xs => restoredLeafSlope A t X * (xs.map (fun Y => Y.value t)).prod +
      X.value t * restoredProductSlope A t xs

theorem splitValues_hasDerivWithinAt (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (domain : sourceTestDomain D K trial)
    {A : SourceChoices D} (hA : RealizedSourceChoices D A) (xs : List (SplitRawTreeTest D))
    (arity : ∀ X ∈ xs, 0 < X.arity) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x => splitSourceJet A x false [] xs) (restoredProductSlope A t xs) (Icc 0 1) t := by
  induction xs with
  | nil => simpa [splitSourceJet, restoredProductSlope] using hasDerivWithinAt_const t (Icc 0 1) (1 : ℝ)
  | cons X xs ih =>
    have hX := splitValue_hasDerivWithinAt jets domain hA X (arity X List.mem_cons_self) ht
    have hxs := ih fun Y hY => arity Y (List.mem_cons_of_mem X hY)
    simpa only [splitSourceJet.eq_1, restoredProductSlope, List.map_cons, List.prod_cons] using hX.fun_mul hxs

theorem restoredLeafSlope_eq_connected_add_independent {D : Trial} (A : SourceChoices D)
    (t : ℝ) (X : SplitRawTreeTest D) :
    let ζ := sourceFace 0 t
    let B := A X.arity X.history
    let c := originalTestValue D (sourceFace 0 0) X.history.original X.scalarTest
    let F := rankedSourceTests D B ζ 1 X.restTest
    restoredLeafSlope A t X = c * (incidentVariance D / 2) *
      (withinMoveIntegral (D := D) X.history (fun u => match u with
        | .oldPair i j _ => F.oldPair i j
        | .oldFresh i a => F.oldFresh i a
        | .separate a b => F.separate a b
        | .same a => F.same a
        | .branch a w => F.branch a w) + D.s * ∫ w, F.independent w ∂freeRanks D.s) := by
  intro ζ B c F
  rw [restoredLeafSlope_eq_ranked]
  have h : rankedSourceEvaluation D X.history.skeleton F =
      withinMoveIntegral (D := D) X.history (fun u => match u with
        | .oldPair i j _ => F.oldPair i j
        | .oldFresh i a => F.oldFresh i a
        | .separate a b => F.separate a b
        | .same a => F.same a
        | .branch a w => F.branch a w) + D.s * ∫ w, F.independent w ∂freeRanks D.s := by
    unfold withinMoveIntegral rankedSourceEvaluation
    dsimp only
    simp only [integral_zero, mul_zero, add_zero]
    congr 1
    congr 1
    congr 1
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j <;> simp [h]
  change c * (incidentVariance D / 2 * rankedSourceEvaluation D X.history.skeleton F) = _
  rw [h, mul_assoc]
  norm_num

end SKUpper.Route.MarkedHeat.CubicRestoration
