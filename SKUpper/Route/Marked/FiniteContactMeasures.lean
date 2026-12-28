module
public import SKUpper.MarkedAdapters.FiniteAddressRankTransportV5
public import SKUpper.MarkedAdapters.FiniteRootRankMassV4
import all SKUpper.MarkedAdapters.FiniteAddressRankTransportV5
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set SKUpper.Marked SKUpper.Marked.FiveScore
open scoped BigOperators
open private freeMeasure_round from SKUpper.MarkedAdapters.FiniteAddressRankTransportV5

namespace SKUpper.Route.MarkedHeat

private theorem integral_on_finite_image {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) (f : α → β) (hm : Measurable f)
    (hf : (range f).Finite) (g : β → ℝ) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂μ.map f := by
  classical
  let g' := (range f).indicator g
  have hmeas : Measurable g' := (measurable_const (a := (0 : ℝ))).measurable_of_countable_ne
    (hf.countable.mono (fun x hx => by
      by_contra h
      exact hx (by simp [g',Set.indicator_of_notMem h])))
  have hg : AEStronglyMeasurable g (μ.map f) := by
    apply hmeas.aestronglyMeasurable.congr
    filter_upwards [ae_map_mem_range hf.measurableSet hm.aemeasurable] with x hx
    exact Set.indicator_of_mem hx g
  exact (integral_map hm.aemeasurable hg).symm

public structure FiveContactValues (v k : ℕ) where
  oldPair : Fin k → Fin k → ℝ
  oldFresh : Fin k → TreeAddress v → ℝ
  separate : TreeAddress v → TreeAddress v → ℝ
  same : TreeAddress v → ℝ
  future : TreeAddress v → Level → ℝ

@[expose] public def fivePhysicalContacts (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (C : FiveContactValues v k) : ℝ :=
  let μ := addressMeasure D T
  (∑ i, ∑ l, if i = l then 0 else C.oldPair i l) -
    2 * (∑ i, ∫ a, C.oldFresh i a ∂μ) +
    (∫ z, C.separate z.1 z.2 ∂μ.prod μ) +
    (∫ a, cdf D a.2 * C.same a ∂μ) +
    (∫ z, if z.1.2 < z.2 then C.future z.1 z.2 else 0 ∂μ.prod (freeMeasure D))

@[expose] public def fiveOriginalRankContacts (D : Trial) {k : ℕ} (H : HistoryTree k)
    (j : ℕ) (C : FiveContactValues H.vertices k) : ℝ :=
  let M := sourceMesh H.original
  let μ := addressRankMeasure D H.skeleton
  let g := fun b => ((choiceAddress D H.skeleton b).1, M.round j (choiceAddress D H.skeleton b).2)
  let Q := M.round j ∘ freeQuantile D
  (∑ i, ∑ l, if i = l then 0 else C.oldPair i l) -
    2 * (∑ i, ∫ b, C.oldFresh i (g b) ∂μ) +
    (∫ z, C.separate (g z.1) (g z.2) ∂μ.prod μ) +
    (∫ b, Paper.parisiCDF (D.profile.val.map (M.round j)) (g b).2 * C.same (g b) ∂μ) +
    (∫ z, if (g z.1).2 < Q z.2 then C.future (g z.1) (Q z.2) else 0 ∂μ.prod (freeRanks D.s))

public theorem fiveOriginalRankContacts_eq_physical (D : Trial) {k : ℕ} (H : HistoryTree k)
    (j : ℕ) (C : FiveContactValues H.vertices k) :
    fiveOriginalRankContacts D H j C = fivePhysicalContacts
      (roundedTrialV5 D (sourceMesh H.original) j) H.skeleton C := by
  let M := sourceMesh H.original
  let D' := roundedTrialV5 D M j
  let μ := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  let g := fun b => ((choiceAddress D H.skeleton b).1, M.round j (choiceAddress D H.skeleton b).2)
  let Q := M.round j ∘ freeQuantile D
  let _ : IsFiniteMeasure μ := finite_addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure ν := SKUpper.Marked.freeRanks_finite D
  have mg : Measurable g := (measurable_choiceAddress D H.skeleton).fst.prodMk
    ((M.measurable j).comp (measurable_choiceAddress D H.skeleton).snd)
  have mq : Measurable Q := (M.measurable j).comp (QuantitativeFollowup.parisiFreeQuantile_measurable _ _)
  have fg : (range g).Finite :=
    (Set.finite_univ.prod (M.finite j)).subset (by rintro _ ⟨b,rfl⟩; exact ⟨mem_univ _,⟨_,rfl⟩⟩)
  have fq : (range Q).Finite := (M.finite j).subset (by rintro _ ⟨w,rfl⟩; exact ⟨_,rfl⟩)
  have pg : μ.map g = addressMeasure D' H.skeleton := roundedAddressMeasure_mapV5 D H j
  have pq : ν.map Q = freeMeasure D' := by
    have hq : Measurable (freeQuantile D) := QuantitativeFollowup.parisiFreeQuantile_measurable _ _
    change (freeRanks D.s).map (M.round j ∘ freeQuantile D) = _
    rw [← Measure.map_map (M.measurable j) hq,comparison_freeRanks_map,freeMeasure_round]
  have one (F : TreeAddress H.vertices → ℝ) :
      (∫ b, F (g b) ∂μ) = ∫ a, F a ∂addressMeasure D' H.skeleton := by
    rw [← pg]; exact integral_on_finite_image μ g mg fg F
  have pair (F : TreeAddress H.vertices × TreeAddress H.vertices → ℝ) :
      (∫ z, F (Prod.map g g z) ∂μ.prod μ) =
        ∫ a, F a ∂(addressMeasure D' H.skeleton).prod (addressMeasure D' H.skeleton) := by
    rw [← pg,Measure.map_prod_map μ μ mg mg]
    apply integral_on_finite_image _ _ (mg.prodMap mg)
    rw [range_prodMap]; exact fg.prod fg
  have future (F : TreeAddress H.vertices × Level → ℝ) :
      (∫ z, F (Prod.map g Q z) ∂μ.prod ν) =
        ∫ a, F a ∂(addressMeasure D' H.skeleton).prod (freeMeasure D') := by
    rw [← pg,← pq,Measure.map_prod_map μ ν mg mq]
    apply integral_on_finite_image _ _ (mg.prodMap mq)
    rw [range_prodMap]; exact fg.prod fq
  have fresh := fun i : Fin k => one (C.oldFresh i)
  have sep := pair fun z => C.separate z.1 z.2
  have same := one fun a => cdf D' a.2 * C.same a
  have br := future fun z => if z.1.2 < z.2 then C.future z.1 z.2 else 0
  unfold fiveOriginalRankContacts fivePhysicalContacts
  dsimp only
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg (fun a => _ - 2*a) (Finset.sum_congr rfl fun i _ => fresh i)) sep) same) br

end SKUpper.Route.MarkedHeat
