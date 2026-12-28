module
public import SKUpper.Route.Marked.NativeFiveObservations
import all SKUpper.Marked.GenealogyRanks
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical BigOperators
open SKUpper.Marked SKUpper.Marked.FiveScore
open private measurable_legalChoice from SKUpper.Marked.GenealogyRanks

namespace SKUpper.Route.MarkedHeat

@[expose] public def rankedContactTable (E : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (C : FiveContactValues v k) : RankedSourceTests v k where
  oldPair := C.oldPair
  oldFresh i a := C.oldFresh i (choiceAddress E T a)
  separate a b := C.separate (choiceAddress E T a) (choiceAddress E T b)
  same a := C.same (choiceAddress E T a)
  branch a w := C.future (choiceAddress E T a) (freeQuantile E w)
  independent _ := 0

private theorem integrable_finite_image {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ] (g : α → β)
    (hg : Measurable g) (hfinite : (Set.range g).Finite) (F : β → ℝ) :
    Integrable (fun x => F (g x)) μ := by
  let _ : Finite (Set.range g) := hfinite.to_subtype
  let _ : Fintype (Set.range g) := Fintype.ofFinite _
  let atImage (x : α) : Set.range g := ⟨g x,⟨x,rfl⟩⟩
  let test (y : Set.range g) := F y.val
  have hin : Measurable atImage := hg.subtype_mk
  refine Integrable.of_bound ((measurable_of_finite test).comp hin).aestronglyMeasurable
    (∑ y : Set.range g, |test y|) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun y _ => abs_nonneg (test y)) (Finset.mem_univ (atImage x))

public theorem fivePhysicalContacts_eq_ranked (D : Trial) {k : ℕ} (H : HistoryTree k)
    (hk : 0 < k) (j : ℕ) (C : FiveContactValues H.vertices k) :
    fivePhysicalContacts (roundedTrialV5 D (sourceMesh H.original) j) H.skeleton C =
      rankedSourceEvaluation (roundedTrialV5 D (sourceMesh H.original) j) H.skeleton
        (rankedContactTable (roundedTrialV5 D (sourceMesh H.original) j) H.skeleton C) := by
  let M := sourceMesh H.original
  let E := roundedTrialV5 D M j
  let T := H.skeleton
  let μ := addressRankMeasure D T
  let ν := freeRanks D.s
  let g := retainedAddress H j ∘ choiceAddress D T
  let Q := M.round j ∘ freeQuantile D
  let a := choiceAddress E T
  let q := freeQuantile E
  let _ : IsFiniteMeasure μ := Marked.finite_addressRankMeasure D T
  let _ : IsFiniteMeasure ν := Marked.freeRanks_finite D
  have hg : Measurable g := (measurable_choiceAddress D T).fst.prodMk
    ((M.measurable j).comp (measurable_choiceAddress D T).snd)
  have hQ : Measurable Q := (M.measurable j).comp (QuantitativeFollowup.parisiFreeQuantile_measurable _ _)
  have hq : Measurable q := QuantitativeFollowup.parisiFreeQuantile_measurable _ _
  have fg : (Set.range g).Finite := (Set.finite_univ.prod (M.finite j)).subset (by
    rintro _ ⟨b,rfl⟩
    exact ⟨mem_univ _,⟨_,rfl⟩⟩)
  have fQ : (Set.range Q).Finite := (M.finite j).subset (by
    rintro _ ⟨w,rfl⟩
    exact ⟨_,rfl⟩)
  let L : Set (AddressChoice H.vertices) := {b | legalChoice D T b}
  let W : Set ℝ := Ioo 0 (1-D.s)
  have hL : MeasurableSet L := measurable_legalChoice D T
  have hW : MeasurableSet W := measurableSet_Ioo
  have aL : ∀ᵐ b ∂μ, b ∈ L := (addressRankMeasureLaw D _ _ T hk).2.1
  have aW : ∀ᵐ w ∂ν, w ∈ W := ae_restrict_mem hW
  have aLL : ∀ᵐ z ∂μ.prod μ, z ∈ L ×ˢ L := (Measure.ae_prod_mem_iff_ae_ae_mem (hL.prod hL)).mpr
    (aL.mono fun _ hb => aL.mono fun _ hc => ⟨hb,hc⟩)
  have aLW : ∀ᵐ z ∂μ.prod ν, z ∈ L ×ˢ W := (Measure.ae_prod_mem_iff_ae_ae_mem (hL.prod hW)).mpr
    (aL.mono fun _ hb => aW.mono fun _ hw => ⟨hb,hw⟩)
  have address (b) (hb : b ∈ L) : g b = a b := addressChoice_retained D H j b hb
  have rank (w) (hw : w ∈ W) : Q w = q w := (freeQuantile_retained_original D H j w ⟨hw.1,hw.2.le⟩).symm
  have fresh (i : Fin k) : (∫ b, C.oldFresh i (g b) ∂μ) = ∫ b, C.oldFresh i (a b) ∂μ :=
    integral_congr_ae (aL.mono fun b hb => congrArg (C.oldFresh i) (address b hb))
  have same : (∫ b, cdf E (g b).2 * C.same (g b) ∂μ) = ∫ b, cdf E (a b).2 * C.same (a b) ∂μ :=
    integral_congr_ae (aL.mono fun b hb => congrArg (fun p => cdf E p.2 * C.same p) (address b hb))
  let sep (p : TreeAddress H.vertices × TreeAddress H.vertices) := C.separate p.1 p.2
  have heSep : (fun z => sep (Prod.map g g z)) =ᵐ[μ.prod μ] (fun z => sep (Prod.map a a z)) :=
    aLL.mono fun z hz => congrArg sep (Prod.ext (address z.1 hz.1) (address z.2 hz.2))
  have hiSep : Integrable (fun z => sep (Prod.map a a z)) (μ.prod μ) := by
    apply (integrable_finite_image (μ.prod μ) (Prod.map g g) (hg.prodMap hg) ?_ sep).congr heSep
    rw [range_prodMap]
    exact fg.prod fg
  have separate : (∫ z, C.separate (g z.1) (g z.2) ∂μ.prod μ) =
      ∫ b, ∫ c, C.separate (a b) (a c) ∂μ ∂μ := by
    change (∫ z, sep (Prod.map g g z) ∂μ.prod μ) = _
    rw [integral_congr_ae heSep]
    exact integral_prod _ hiSep
  let future (p : TreeAddress H.vertices × Level) := if p.1.2 < p.2 then C.future p.1 p.2 else 0
  have heFuture : (fun z => future (Prod.map g Q z)) =ᵐ[μ.prod ν]
      (fun z => future (Prod.map a q z)) :=
    aLW.mono fun z hz => congrArg future (Prod.ext (address z.1 hz.1) (rank z.2 hz.2))
  have hiFuture : Integrable (fun z => future (Prod.map a q z)) (μ.prod ν) := by
    apply (integrable_finite_image (μ.prod ν) (Prod.map g Q) (hg.prodMap hQ) ?_ future).congr heFuture
    rw [range_prodMap]
    exact fg.prod fQ
  have oneFuture (b : AddressChoice H.vertices) :
      (∫ w, future (a b,q w) ∂ν) = ∫ w in {w | (a b).2 < q w}, C.future (a b) (q w) ∂ν := by
    have hm : MeasurableSet {w | (a b).2 < q w} := measurableSet_lt measurable_const hq
    rw [← integral_indicator hm]
    apply integral_congr_ae
    exact .of_forall fun w => rfl
  have branch : (∫ z, future (Prod.map g Q z) ∂μ.prod ν) =
      ∫ b, (∫ w in {w | (a b).2 < q w}, C.future (a b) (q w) ∂ν) ∂μ := by
    rw [integral_congr_ae heFuture, integral_prod _ hiFuture]
    exact integral_congr_ae (.of_forall oneFuture)
  rw [← fiveOriginalRankContacts_eq_physical D H j C]
  unfold rankedSourceEvaluation rankedContactTable
  dsimp only
  rw [retained_addressRankMeasure_eq D H j]
  change (∑ i, ∑ l, if i = l then 0 else C.oldPair i l) -
    2 * (∑ i, ∫ b, C.oldFresh i (g b) ∂μ) + (∫ z, C.separate (g z.1) (g z.2) ∂μ.prod μ) +
    (∫ b, cdf E (g b).2 * C.same (g b) ∂μ) + (∫ z, future (Prod.map g Q z) ∂μ.prod ν) = _
  simp only [fresh, separate, same, branch, integral_zero, mul_zero, add_zero]
  rfl

end SKUpper.Route.MarkedHeat
