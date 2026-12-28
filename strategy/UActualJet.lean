module
public import UTrialRows
public import SKUpper.MarkedAdapters.SourceJetAssemblyV2
public import UPhysicalSourceEndpoint
import all SKUpper.MarkedAdapters.SourceJetAssemblyV2
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper SKUpper.Marked
open scoped BigOperators Topology ENNReal Classical

namespace SKSharp
noncomputable section

open private sourceAxis_replace sourceAxis_coe sourceAxis_value_at sourceJet_singleton_one
  sourceJet_one_cons BoundedSourceJetInsertions AxisDerivativeLaw JetRankIntegrability
  sourceRows_nil_integrable axisDerivativeLaw_cons sourceRows_jet_derivative
  boundedSourceJetInsertions_of_normalization from SKUpper.MarkedAdapters.SourceJetAssemblyV2

def ActualSourceAxisDerivativeOn (D : Trial) : Prop :=
    ∀ (A : SourceChoices D), RealizedSourceChoices D A →
    ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∀ ζ color (P : SourceTest D k),
    HasDerivWithinAt (fun x => originalTestValue D (sourceAxis ζ color x) H.original P)
      (incidentVariance D / 2 * rankedSourceEvaluation D H.skeleton
        (rankedSourceTests D (A k H) ζ color P)) (Icc 0 1) (ζ color : ℝ)

def ActualRepeatedSourceJetOn (D : Trial) : Prop :=
  ∀ (A : SourceChoices D), RealizedSourceChoices D A →
  ∀ (factors : List (RawTreeTest D)), (∀ X ∈ factors, 0 < X.arity) →
  ∀ (moves : List (Fin 2)) (ζ : SourceParameters) (color : Fin 2), moves.length < 4 →
    let value := fun x => sourceJet A (sourceAxis ζ color x) moves factors
    let slope := fun x => sourceJet A (sourceAxis ζ color x) (moves ++ [color]) factors
    ContinuousOn slope (Icc 0 1) ∧
    (∀ a b : Level, a ≤ b → value b - value a = ∫ x in (a : ℝ)..(b : ℝ), slope x) ∧
    HasDerivWithinAt value (slope (ζ color : ℝ)) (Icc 0 1) (ζ color : ℝ)

private theorem actualRepeatedJet_of_axes
    {D : Trial} (hderiv : ∀ (A : SourceChoices D), RealizedSourceChoices D A →
      ∀ (factors : List (RawTreeTest D)), (∀ X ∈ factors, 0 < X.arity) →
      ∀ (moves : List (Fin 2)) (ζ : SourceParameters) (color : Fin 2), moves.length ≤ 4 →
        HasDerivWithinAt (fun x => sourceJet A (sourceAxis ζ color x) moves factors)
          (sourceJet A ζ (moves ++ [color]) factors) (Icc 0 1) (ζ color : ℝ)) :
    ActualRepeatedSourceJetOn D := by
  intro A hA factors hpos moves ζ color hmoves
  dsimp only
  have hd (ms : List (Fin 2)) (hm : ms.length ≤ 4) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun y => sourceJet A (sourceAxis ζ color y) ms factors)
        (sourceJet A (sourceAxis ζ color x) (ms ++ [color]) factors) (Icc 0 1) x := by
    simpa only [sourceAxis_replace, sourceAxis_coe ζ color x hx] using
      hderiv A hA factors hpos ms (sourceAxis ζ color x) color hm
  have hslope : ContinuousOn (fun x => sourceJet A (sourceAxis ζ color x)
      (moves ++ [color]) factors) (Icc 0 1) := by
    intro x hx
    exact (hd (moves ++ [color]) (by simp; omega) x hx).continuousWithinAt
  refine ⟨hslope, ?_, hd moves (by omega) _ (ζ color).property⟩
  intro a b hab
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  have hsub : Icc (a : ℝ) (b : ℝ) ⊆ Icc 0 1 := Icc_subset_Icc a.property.1 b.property.2
  have hvalue : ContinuousOn (fun x => sourceJet A (sourceAxis ζ color x) moves factors)
      (Icc 0 1) := fun x hx => (hd moves (by omega) x hx).continuousWithinAt
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab' (hvalue.mono hsub)
  · intro x hx
    have hleft := a.property.1.trans_lt hx.1
    have hright := hx.2.trans_le b.property.2
    exact (hd moves (by omega) x ⟨hleft.le, hright.le⟩).hasDerivAt
      (Icc_mem_nhds hleft hright)
  · exact (hslope.mono hsub).intervalIntegrable_of_Icc hab'

private theorem actualSingletonJet
    {D : Trial} (hraw : ActualSourceAxisDerivativeOn D)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (X : RawTreeTest D)
    (hX : 0 < X.arity) (ζ : SourceParameters) (color : Fin 2) :
    HasDerivWithinAt (fun x => sourceJet A (sourceAxis ζ color x) [] [X])
      (sourceJet A ζ [color] [X]) (Icc 0 1) (ζ color : ℝ) := by
  rw [sourceJet_singleton_one]
  simpa only [sourceJet, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    RawTreeTest.value] using
    hraw A hA X.arity X.history hX ζ color X.test

private theorem actualProductJet
    {D : Trial} (hraw : ActualSourceAxisDerivativeOn D)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (factors : List (RawTreeTest D)) (hpos : ∀ X ∈ factors, 0 < X.arity)
    (ζ : SourceParameters) (color : Fin 2) :
    HasDerivWithinAt (fun x => sourceJet A (sourceAxis ζ color x) [] factors)
      (sourceJet A ζ [color] factors) (Icc 0 1) (ζ color : ℝ) := by
  induction factors with
  | nil =>
    simp only [sourceJet, List.map_nil, List.prod_nil, differentiateSourceProduct, mul_zero]
    exact hasDerivWithinAt_const (ζ color : ℝ) (Icc 0 1) (1 : ℝ)
  | cons X Xs ih =>
    have hX := actualSingletonJet hraw A hA X
      (hpos X List.mem_cons_self) ζ color
    have hXs := ih (fun Y hY => hpos Y (List.mem_cons_of_mem X hY))
    rw [sourceJet_one_cons]
    have h := hX.mul hXs
    simpa only [Pi.mul_def, sourceJet.eq_1, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, sourceAxis_value_at] using h

private theorem actualRepeatedJet_of_bounds
    {D : Trial} (hraw : ActualSourceAxisDerivativeOn D)
    (hBound : ∀ (A : SourceChoices D), RealizedSourceChoices D A →
        BoundedSourceJetInsertions D A) :
    ActualRepeatedSourceJetOn D := by
  apply actualRepeatedJet_of_axes
  intro A hA factors hpos moves ζ color hmoves
  have hb := hBound A hA
  have hall (n : ℕ) (hn : n ≤ 4) :
      ∀ ms : List (Fin 2), ms.length = n → AxisDerivativeLaw A ms ∧ JetRankIntegrability A ms := by
    induction n with
    | zero =>
      intro ms hms
      obtain rfl := List.length_eq_zero_iff.mp hms
      refine ⟨?_, ?_⟩
      · intro η c fs hfs t ht
        simpa only [sourceAxis_replace, sourceAxis_coe η c t ht, List.nil_append] using
          actualProductJet hraw A hA fs hfs
            (sourceAxis η c t) c
      · intro η c X pre post hX _ _
        exact sourceRows_nil_integrable A hA X hX pre post η c
    | succ n ih =>
      intro ms hms
      have hprev := ih (by omega : n ≤ 4)
      refine ⟨?_, ?_⟩
      · cases ms with
        | nil => simp at hms
        | cons c tail =>
          have he : tail.length = n := by simpa using hms
          exact axisDerivativeLaw_cons (by omega) (hprev tail he).1 (hprev tail he).2 hb c
      · have hne : ms ≠ [] := fun h => by simp [h] at hms
        let tail := ms.dropLast
        let c := ms.getLast hne
        have heq : tail ++ [c] = ms := List.dropLast_append_getLast hne
        rw [← heq]
        intro η first X pre post hX hpre hpost
        have hl := congrArg List.length heq
        have he : tail.length = n := by simp only [List.length_append, List.length_cons,
          List.length_nil, Nat.zero_add] at hl; omega
        have hd := sourceRows_jet_derivative (hprev tail he).1 (hprev tail he).2 hb
          (by omega) η c first X pre post hX hpre hpost (x := (η c : ℝ)) (η c).property
        simpa only [sourceAxis_value_at] using hd.1
  have hd := (hall moves.length hmoves moves rfl).1 ζ color factors hpos _ (ζ color).property
  simpa only [sourceAxis_value_at] using hd

theorem actualRepeatedJet (D : Trial) (clock : VarianceClockGeometry D)
    (raw : ActualSourceAxisDerivativeOn D) : ActualRepeatedSourceJetOn D := by
  apply actualRepeatedJet_of_bounds raw
  intro A _
  apply boundedSourceJetInsertions_of_normalization A
  intro ζ k H
  exact (normalizedRowLawsV3.1 _ _ ((rows_of_clockGeometry D clock).1 ζ)).2.2.2.2.2.2.2
    H.original.depth H.original.level H.original.tree H.original.schedule.2.1
    H.original.schedule.1 H.original.schedule.2.2

end
end SKSharp
