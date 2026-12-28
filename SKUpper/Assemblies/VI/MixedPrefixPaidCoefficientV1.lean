module
public import SKUpper.Assemblies.VI.MixedPrefixNativeMasksV1
public import SKUpper.Assemblies.VI.MixedPrefixScheduledRowsV1
public import SKUpper.Assemblies.VI.ReservedCanonicalScalarCoefficientV1
public import SKUpper.Assemblies.VI.ReservedNativeRankSectionGeometryV1
import all SKUpper.Assemblies.VI.ReservedScheduledRankVariationV1
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set QuantitativePaper FourPapersCommon
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace SKUpper.Route

open Marked.NativeSchedule
open private eVariation_monomial_bound from SKUpper.Assemblies.VI.ReservedScheduledRankVariationV1
open private reservedMoveWeightBound reservedScalarMoment_le_one
  from SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4

def mixedPrefixScheduledCoefficient {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : RowIndex choices singleForkFamily) (q : SingleForkExterior)
    (w : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ) : ℝ :=
  let z := shapePoint q J.shapeKey.1 J.shapeKey.2 w
  let X := nativeRowActualSummand J g z
  if z ∈ J.occupied then
    if singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q.val X then 0 else
      (J.row g).coefficient z * scalarSourceCumulant D X 0 1
  else 0

theorem scheduledPrefixRow_eq_coefficient_mul {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : RowIndex choices singleForkFamily) (q : SingleForkExterior)
    (w : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ) :
    scheduledPrefixRow g J q.val w =
      mixedPrefixScheduledCoefficient g J q w *
        singleForkPartMomentV4 D
          (nativeRowActualSummand J g (shapePoint q J.shapeKey.1 J.shapeKey.2 w)) .bothPrefixes := by
  let z := shapePoint q J.shapeKey.1 J.shapeKey.2 w
  let X := nativeRowActualSummand J g z
  rw [scheduledPrefixRow_eq_signedMoment g J q.property w]
  by_cases hz : z ∈ J.occupied
  · change (if z ∈ J.occupied then
      if singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q.val X then 0 else
        ((J.row g).coefficient z * scalarSourceCumulant D X 0 1) *
          singleForkPartMomentV4 D X .bothPrefixes else 0) = _
    unfold mixedPrefixScheduledCoefficient
    change _ = (if z ∈ J.occupied then
      if singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q.val X then 0 else
        (J.row g).coefficient z * scalarSourceCumulant D X 0 1 else 0) * _
    rw [ite_eq_left hz,ite_eq_left hz]
    by_cases h : singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q.val X
    · rw [ite_eq_left h,ite_eq_left h,zero_mul]
    · rw [ite_eq_right h,ite_eq_right h]
  · change (if z ∈ J.occupied then _ else 0) = _
    unfold mixedPrefixScheduledCoefficient
    change _ = (if z ∈ J.occupied then _ else 0) * _
    rw [ite_eq_right hz,ite_eq_right hz,zero_mul]

private theorem singleForkNativeRow_weight_abs_le {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : RowIndex choices singleForkFamily)
    (z : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) :
    |(J.row g).coefficient z| ≤ 64 := by
  let M := scheduledRowMovesV1 (J.row g) z
  change |M.firstMove.coefficient D M.base.skeleton *
    M.secondMove.coefficient D M.first.after.skeleton| ≤ 64
  have hu : |M.firstMove.coefficient D M.base.skeleton| ≤ 4 := by
    have h := reservedMoveWeightBound D M.base.skeleton M.firstMove (L := 2) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hArity : (M.first.arity : ℝ) ≤ 4 := by
    exact_mod_cast (Marked.addressedAppend_arity_bounds M.first).2
  have hv : |M.secondMove.coefficient D M.first.after.skeleton| ≤ 16 := by
    have h := reservedMoveWeightBound D M.first.after.skeleton M.secondMove (L := 4) (by norm_num) hArity
    norm_num at h
    exact h
  rw [abs_mul]
  exact (mul_le_mul hu hv (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem mixedPrefixScheduledCoefficient_section_bounds
    {D : Trial} {choices : SourceChoices D} (rows : RowKernelStatement)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : AllGeometry choices) (J : RowIndex choices singleForkFamily) (q : SingleForkExterior)
    (S : Set ℝ) (ordered : S.OrdConnected)
    (w : ℝ → Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ)
    (hw : ∀ j, FixedRankCoordinateOn S (fun r => w r j)) :
    let f := S.indicator (fun r => mixedPrefixScheduledCoefficient g J q (w r))
    (∀ r, |f r| ≤ 384) ∧ eVariationOn f univ ≤ 31104 := by
  intro f
  let z (r : ℝ) := shapePoint q J.shapeKey.1 J.shapeKey.2 (w r)
  let T := nativeRowTemplateScalarSummand J q
  let core := {r ∈ S | z r ∈ J.occupied}
  let C := fun r => (J.row g).coefficient (z r)
  let X := fun r => nativeRowActualSummand J g (z r)
  let κ := fun r => scalarSourceCumulant D (X r) 0 1
  let exclude := singleForkDrawnV4 T = true ∨
    singleForkTaggedV4 (pairMeet T.history.original (T.original 0,T.original 1)) T
  have hm (r : ℝ) (hr : z r ∈ J.occupied) :
      (singleForkDrawnV4 (X r) = true ∨ singleForkTaggedV4 q.val (X r)) ↔ exclude := by
    obtain ⟨h₁,h₂⟩ := mixedPrefixNative_masks_eq_template g J ⟨z r,hr⟩
    change singleForkDrawnV4 (X r) = singleForkDrawnV4 T at h₁
    change singleForkTaggedV4 q.val (X r) ↔
      singleForkTaggedV4 (pairMeet T.history.original (T.original 0,T.original 1)) T at h₂
    exact or_congr (by rw [h₁]) h₂
  have hf (r : ℝ) : f r =
      if r ∈ core then if exclude then 0 else C r * κ r else 0 := by
    by_cases hs : r ∈ S
    · rw [show f r = mixedPrefixScheduledCoefficient g J q (w r) from indicator_of_mem hs _]
      change (if z r ∈ J.occupied then
        if singleForkDrawnV4 (X r) = true ∨ singleForkTaggedV4 q.val (X r) then 0
        else C r * κ r else 0) = _
      by_cases h : z r ∈ J.occupied
      · rw [ite_eq_left h,ite_eq_left (show r ∈ core from ⟨hs,h⟩)]
        exact if_congr (hm r h) rfl rfl
      · rw [ite_eq_right h,ite_eq_right (show r ∉ core from fun hr => h hr.2)]
    · rw [show f r = 0 from indicator_of_notMem hs _]
      rw [ite_eq_right (show r ∉ core from fun hr => hs hr.1)]
  by_cases ex : exclude
  · have zero : f = 0 := funext fun r => by rw [hf]; simp [ex]
    rw [zero]
    simp [eVariationOn]
  have fCore : f = core.indicator (fun r => C r * κ r) := by
    funext r
    rw [hf]
    simp [ex,Set.indicator]
  rw [fCore]
  have hwCore (j : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)) :
      FixedRankCoordinateOn core (fun r => w r j) := by
    rcases hw j with h | ⟨a,h⟩
    · exact Or.inl (fun _ hr => h hr.1)
    · exact Or.inr ⟨a,fun _ hr => h hr.1⟩
  have coreOrd : core.OrdConnected := by
    obtain ⟨u₁,u₂,v₁,v₂⟩ := canonicalShapePoint_rankCoordinates_on q J.shapeKey.1 J.shapeKey.2 S w hw
    exact canonicalScheduledRow_occupied_ordConnected g J q
      (fun r => (z r).1.2) (fun r => (z r).2) S ordered u₁ u₂ v₁ v₂
  obtain ⟨u₁,u₂,v₁,_⟩ := canonicalShapePoint_rankCoordinates_on q J.shapeKey.1 J.shapeKey.2 core w hwCore
  have mono := canonicalScheduledRow_weight_monomial_on g J q (fun r => (z r).1.2)
    (fun r => (z r).2) core (fun _ hr => hr.2) u₁ u₂ v₁
  have hC (r : ℝ) (_ : r ∈ core) : |C r| ≤ 64 := singleForkNativeRow_weight_abs_le g J (z r)
  have hCV : eVariationOn C core ≤ 64 := by
    simpa using eVariation_monomial_bound (f := C) (D := D) mono hC
  let m (B : Finset (Fin 3)) (r : ℝ) := scalarPairMoment D (X r) 0 1 B
  have hprob (r : ℝ) : IsProbabilityMeasure (rawLaw (responseScalarRow D)
      (varianceMap D ∘ (X r).history.original.level) (X r).history.original.tree) := by
    let G := (X r).history.original
    have zero := clock.2.2.2.2.2.1
    have one := clock.2.2.2.2.2.2.1
    exact (rows 1 _ (responseScalarRow_admissibleV5 D clock mass)).2.2.2.2.2.2.2
      G.depth _ G.tree (by change varianceMap D (G.level 0) = 1; rw [G.schedule.2.1,one])
      (clock.2.2.2.2.1.monotone.comp_antitone G.schedule.1)
      (by change varianceMap D (G.level G.depth) = 0; rw [G.schedule.2.2,zero])
  have bm (B : Finset (Fin 3)) (r : ℝ) (_ : r ∈ core) : |m B r| ≤ 1 :=
    reservedScalarMoment_le_one (X r) 0 1 B (hprob r)
  have vm (B : Finset (Fin 3)) : eVariationOn (m B) core ≤ 36 := by
    have h := nativeShapePoint_scalarPairMoment_variation rows clock mass 1 le_rfl
      (scalarConnectedBlockVariationV1 D (responseScalarRow_admissibleV5 D clock mass) 0)
      J g q J.shapeKey.1 J.shapeKey.2 core w hwCore (fun _ hr => hr.2) 0 1 B
      (m B) (fun _ _ => rfl)
    simpa using h
  obtain ⟨bκ,vκ⟩ : (∀ r ∈ core, |κ r| ≤ 6) ∧ eVariationOn κ core ≤ 468 :=
    scalarCumulant_variation_of_blocks36 core m bm vm
  have hAmp (r : ℝ) (hr : r ∈ core) : |C r * κ r| ≤ 384 := by
    rw [abs_mul]
    exact (mul_le_mul (hC r hr) (bκ r hr) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hProd : eVariationOn (fun r => C r * κ r) core ≤ ENNReal.ofReal 30336 := by
    have hn₁ (r : ℝ) (hr : r ∈ core) : ‖C r‖ₑ ≤ 64 := by
      rw [Real.enorm_eq_ofReal_abs, ← (show ENNReal.ofReal (64:ℝ) = 64 by norm_num)]
      exact ENNReal.ofReal_le_ofReal (hC r hr)
    have hn₂ (r : ℝ) (hr : r ∈ core) : ‖κ r‖ₑ ≤ 6 := by
      rw [Real.enorm_eq_ofReal_abs, ← (show ENNReal.ofReal (6:ℝ) = 6 by norm_num)]
      exact ENNReal.ofReal_le_ofReal (bκ r hr)
    refine (eVariationOn_fun_mul_le hn₁ hn₂).trans ?_
    calc
      _ ≤ (64:ℝ≥0∞) * 468 + 6 * 64 := by gcongr
      _ = _ := by norm_num
  have h := singleForkOrderedCell_indicator_variation coreOrd _ (by norm_num : 0 ≤ (384:ℝ))
    (by norm_num : 0 ≤ (30336:ℝ)) hAmp hProd
  exact ⟨h.1,h.2.trans_eq (by norm_num)⟩

theorem mixedPrefixScheduledCoefficient_paid_bounds
    {D : Trial} {choices : SourceChoices D} (rows : RowKernelStatement)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : AllGeometry choices) (J : RowIndex choices singleForkFamily) (q : SingleForkExterior)
    (S : Set ℝ) (ordered : S.OrdConnected)
    (slot : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount))
    (other : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ) :
    let f := S.indicator (fun r => mixedPrefixScheduledCoefficient g J q (Function.update other slot r))
    (∀ r, |f r| ≤ 384) ∧ eVariationOn f univ ≤ 31104 := by
  apply mixedPrefixScheduledCoefficient_section_bounds rows clock mass g J q S ordered
  intro j
  by_cases h : j = slot
  · subst j
    exact Or.inl (fun _ _ => Function.update_self ..)
  · exact Or.inr ⟨other j,fun _ _ => Function.update_of_ne h _ _⟩

end SKUpper.Route
