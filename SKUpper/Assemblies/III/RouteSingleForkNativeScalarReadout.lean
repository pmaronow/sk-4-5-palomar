module
public import SKUpper.Assemblies.III.RouteSingleForkNativeScalarMean
public import SKUpper.Assemblies.III.RouteSingleForkNativeScalarEntrance
import all SKUpper.Assemblies.III.RouteSingleForkNativeCut
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ProbabilityTheory

namespace SKUpper.Route.NativeCut
open Marked
open private originalTree_eq_cut from SKUpper.Assemblies.III.RouteSingleForkNativeCut

def scalarBlockOccurrences {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H)
    (left right : Fin k) (block : Finset (Fin 3)) : List (Fin X.arity) :=
  block.toList.flatMap fun b => [(X.pair left right b).1,(X.pair left right b).2]

theorem scalarBlockOccurrences_read {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H)
    (left right : Fin k) (block : Finset (Fin 3)) (spin : Fin X.arity → Configuration 1) :
    labeledScalarProduct (scalarBlockOccurrences X left right block) spin =
      ∏ b ∈ block, Paper.spinSign (spin (X.pair left right b).1 0) *
        Paper.spinSign (spin (X.pair left right b).2 0) := by
  unfold labeledScalarProduct scalarBlockOccurrences
  rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  simp only [Function.comp_def,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  exact block.prod_map_toList _

def scalarSideOrSuffix {d c j k : ℕ} (B : NativeCut c j) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (e : Fin k ≃ SpinAddress (B.plug (P.plug U))) :
    Fin k → B.SideLabel ⊕ SpinAddress U :=
  fun i => (B.classify (P.plug U) (e i)).map id (P.labels U).symm

private theorem labeledScalarProduct_map {A B : Type*} (marks : List A) (f : A → B)
    (spin : B → Configuration 1) :
    labeledScalarProduct (marks.map f) spin = labeledScalarProduct marks (spin ∘ f) := by
  simp only [labeledScalarProduct,List.map_map,Function.comp_def]

private theorem scalar_split_payoff {d c j k : ℕ} (B : NativeCut c j) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (e : Fin k ≃ SpinAddress (B.plug (P.plug U)))
    (marks : List (Fin k)) (z : B.State 1 × (SpinAddress U → Configuration 1)) :
    let split := marks.map (scalarSideOrSuffix B P U e)
    labeledScalarProduct marks (B.tailNamedSpins P U e z) =
      labeledScalarProduct (leftMarks split) z.1.1 * labeledScalarProduct (rightMarks split) z.2 := by
  intro split
  have shape : B.tailNamedSpins P U e z = Sum.elim z.1.1 z.2 ∘ scalarSideOrSuffix B P U e := by
    funext i
    unfold scalarSideOrSuffix NativeCut.tailNamedSpins NativeCut.namedSpins
    cases h : B.classify (P.plug U) (e i) <;> simp [Function.comp_def,h]
  rw [shape,← labeledScalarProduct_map]
  exact labeledScalarProduct_fork _ _ _

theorem scalarPairMoment_eq_nativeFactors
    {D : Trial} {k d c : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (left right : Fin k)
    (block : Finset (Fin 3)) (C : NativeCut c X.history.original.depth) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (ht : X.history.original.tree = C.plug (P.plug U))
    (hR : AdmissibleRow (responseScalarRow D))
    (hV : StrictMono (varianceMap D)) (h0 : varianceMap D 0 = 0) (h1 : varianceMap D 1 = 1)
    (anchor : ℕ → Level) (ha : Antitone anchor)
    (same : ∀ i, anchor (i+1) = anchor i ↔ X.history.original.level (i+1) = X.history.original.level i) :
    let G := X.history.original
    let R := responseScalarRow D
    let clock := varianceMap D ∘ G.level
    let marks := (scalarBlockOccurrences X left right block).map
      (scalarSideOrSuffix C P U (observedLabels G C (P.plug U) ht))
    scalarPairMoment D X left right block =
      ∫ state, labeledScalarProduct (leftMarks marks) state.1 *
        ((childBlocks anchor ha U).map (childScalarMean R clock (rightMarks marks) state.2)).prod
        ∂chartEntranceLaw C P U R clock := by
  intro G R clock marks
  let V := P.plug U
  let e := observedLabels G C V ht
  let Q := C.tailRawRead P U R clock
  let μ := chartEntranceLaw C P U R clock
  have hc : Antitone clock := hV.monotone.comp_antitone G.schedule.1
  have hzero : clock G.depth = 0 := (congrArg (varianceMap D) G.schedule.2.2).trans h0
  have hone : clock 0 = 1 := (congrArg (varianceMap D) G.schedule.2.1).trans h1
  let _ := terminalKernel_markov R hR clock hc U
  let _ := clockChildProduct_markov R hR clock hc U
  let _ : IsProbabilityMeasure (rawLaw R clock (C.plug V)) :=
    (normalizedRowLawsV3.1 _ R hR).2.2.2.2.2.2.2 _ _ _ hone hc hzero
  let _ : IsProbabilityMeasure μ := by
    unfold μ chartEntranceLaw
    exact (Measure.isProbabilityMeasure_map_iff (C.tailRawRead_measurable P U R clock).fst.aemeasurable).2 inferInstance
  have hLaw : (rawLaw R clock (C.plug V)).map Q =
      μ ⊗ₘ Kernel.prodMkLeft (C.SideSpins 1) (terminalKernel R clock U) := by
    unfold μ chartEntranceLaw
    rw [C.stemLaw_eq_unaryAdvance P U R hR clock hc hone hzero]
    exact C.rawLaw_eq_unaryAdvance_childProduct P U R hR clock hc hone hzero
  let g (z : C.State 1 × (SpinAddress U → Configuration 1)) :=
    labeledScalarProduct (scalarBlockOccurrences X left right block) (C.tailNamedSpins P U e z)
  have hg : Measurable g := (labeledScalarProduct_measurable _).comp (C.tailNamedSpins_measurable P U e)
  have hBound (z) : |g z| ≤ 1 := labeledScalarProduct_abs_le _ _
  have hgi : Integrable g (μ ⊗ₘ Kernel.prodMkLeft (C.SideSpins 1) (terminalKernel R clock U)) :=
    (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable (.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using hBound z)
  have orig : scalarPairMoment D X left right block = ∫ z, g z ∂(rawLaw R clock (C.plug V)).map Q := by
    rw [integral_map (C.tailRawRead_measurable P U R clock).aemeasurable hg.aestronglyMeasurable]
    let val (N : OriginalTree X.arity) := ∫ z, labeledScalarProduct
      (scalarBlockOccurrences X left right block) (fun i => spinAt (N.labels i) z.2)
      ∂rawLaw R (varianceMap D ∘ N.level) N.tree
    calc
      _ = val G := integral_congr_ae (.of_forall fun z =>
        (scalarBlockOccurrences_read X left right block (fun i => spinAt (G.labels i) z.2)).symm)
      _ = val (⟨G.depth,C.plug V,G.level,G.schedule,e⟩ : OriginalTree X.arity) :=
        congrArg val (originalTree_eq_cut G C V ht)
      _ = _ := by
        apply integral_congr_ae
        exact .of_forall fun z => congrArg (labeledScalarProduct (scalarBlockOccurrences X left right block))
          (C.tailNamedSpins_tailRawRead P U R clock e z).symm
  rw [orig,hLaw,Measure.integral_compProd hgi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro state
  change (∫ z, g (state,z) ∂terminalKernel R clock U state.2) = _
  simp_rw [show ∀ z, g (state,z) = labeledScalarProduct (leftMarks marks) state.1 *
    labeledScalarProduct (rightMarks marks) z from fun z => scalar_split_payoff C P U e _ _]
  rw [integral_const_mul,
    terminalKernel_eq_rowSpinKernel R hR clock hc,← clockChildProduct_eq R hR clock hc,
    Kernel.map_apply _ (labelTerminalSamples_measurable U),
    integral_map (labelTerminalSamples_measurable U).aemeasurable
      (labeledScalarProduct_measurable (rightMarks marks)).aestronglyMeasurable]
  exact congrArg (_ * ·) (labeledScalarProduct_integral_eq_factors U R hR anchor clock ha hc
    (fun i => (same i).trans hV.injective.eq_iff.symm) _ _)

end SKUpper.Route.NativeCut
