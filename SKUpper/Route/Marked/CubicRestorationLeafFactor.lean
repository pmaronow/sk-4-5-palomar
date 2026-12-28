module
public import SKUpper.Route.Marked.CubicRestorationLeaf
import all SKUpper.Route.Marked.QuadraticRestorationNativeDerivative
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory FourPapersCommon
namespace SKUpper.Route.MarkedHeat.CubicRestoration

open private QuadraticRestoration.restJet_derivative from SKUpper.Route.Marked.QuadraticRestorationNativeDerivative

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def restRawFactor {D : Trial} (X : SplitRawTreeTest D) : RawTreeTest D :=
  ⟨X.arity, X.history, X.restTest⟩

def frozenScalarProduct {D : Trial} (xs : List (SplitRawTreeTest D)) : ℝ :=
  (xs.map (fun X => originalTestValue D (sourceFace 0 0) X.history.original X.scalarTest)).prod

private theorem splitNil_eq_frozenScalar_mul {D : Trial} (A : SourceChoices D) (t : ℝ)
    (xs : List (SplitRawTreeTest D)) :
    splitSourceJet A t false [] xs = frozenScalarProduct xs *
      sourceJet A (sourceFace 0 t) [] (xs.map restRawFactor) := by
  induction xs with
  | nil => simp [splitSourceJet, frozenScalarProduct, sourceJet]
  | cons X xs ih =>
    simp only [splitSourceJet.eq_1, List.map_cons, List.prod_cons, SplitRawTreeTest.value,
      frozenScalarProduct, sourceJet.eq_1, RawTreeTest.value, restRawFactor] at ih ⊢
    rw [ih]
    ring

theorem restoredProductSlope_eq_frozenScalar_mul_restJet (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (dom : sourceTestDomain D K trial)
    {A : SourceChoices D} (hA : RealizedSourceChoices D A) (xs : List (SplitRawTreeTest D))
    (positive : ∀ X ∈ xs, 0 < X.arity) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    restoredProductSlope A t xs = frozenScalarProduct xs *
      sourceJet A (sourceFace 0 t) [1] (xs.map restRawFactor) := by
  have hpos : ∀ X ∈ xs.map restRawFactor, 0 < X.arity := by
    intro X hx
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hx
    exact positive Y hY
  have hd := (QuadraticRestoration.restJet_derivative jets dom hA (xs.map restRawFactor)
    hpos [] (by decide) ht).const_mul (frozenScalarProduct xs)
  have he : (fun x => splitSourceJet A x false [] xs) =
      fun x => frozenScalarProduct xs * sourceJet A (sourceFace 0 x) [] (xs.map restRawFactor) :=
    funext fun t => splitNil_eq_frozenScalar_mul A t xs
  rw [← he] at hd
  have hu := uniqueDiffOn_Icc_zero_one t ht
  exact ((splitValues_hasDerivWithinAt jets dom hA xs positive ht).derivWithin hu).symm.trans (hd.derivWithin hu)

theorem abs_frozenScalarProduct_le_one (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (dom : sourceTestDomain D K trial)
    (xs : List (SplitRawTreeTest D)) (hb : ∀ X ∈ xs, ∀ σ, |X.scalarTest σ| ≤ 1) :
    |frozenScalarProduct xs| ≤ 1 := by
  have hScalar (X : SplitRawTreeTest D) (hx : X ∈ xs) :
      |originalTestValue D (sourceFace 0 0) X.history.original X.scalarTest| ≤ 1 := by
    let G := X.history.original
    let μ := rawLaw (twoProbeRow D (sourceFace 0 0)) G.level G.tree
    let : IsProbabilityMeasure μ := (normal D K trial dom.2.1 dom.2.2 (sourceFace 0 0)).2
      G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
    unfold originalTestValue
    rw [← Real.norm_eq_abs]
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := μ) (C := 1) (.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact hb X hx _))
  have hList (ys : List (SplitRawTreeTest D)) (hy : ∀ X ∈ ys, X ∈ xs) :
      |frozenScalarProduct ys| ≤ 1 := by
    induction ys with
    | nil => simp [frozenScalarProduct]
    | cons Y ys ih =>
      have hY := hScalar Y (hy _ (by simp))
      have htail := ih (fun X hx => hy X (List.mem_cons_of_mem _ hx))
      change |originalTestValue D (sourceFace 0 0) Y.history.original Y.scalarTest * frozenScalarProduct ys| ≤ 1
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul hY htail (abs_nonneg _) zero_le_one
  exact hList xs (fun _ h => h)

end SKUpper.Route.MarkedHeat.CubicRestoration
