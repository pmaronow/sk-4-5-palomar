module
public import SKUpper.Statements.VI.ReservedClassSevenPartsV2

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace SKUpper

def reservedClassSevenFreshV2 {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H)
    (originalFirst : Bool) (fresh : OverlapPart) (y : ObservedTreeSample D.N X.arity 3) : ℝ :=
  physicalPairPart D X.history.original (if originalFirst then X.second else X.first)
    y.1 y.2.1 (y.2.2 (if originalFirst then 2 else 1)) fresh

structure ReservedClassSevenMomentOnV2 {D : Trial} {H : HistoryTree 4} (q : Level) (a : ℝ)
    (X : ConnectedSummand H) (originalFirst : Bool) (fresh : OverlapPart) : Prop where
  freshIntegrable : Integrable (reservedClassSevenFreshV2 (D := D) X originalFirst fresh)
    (physicalSummandLaw D X 2 3)
  meanZero : (∫ y, reservedClassSevenFreshV2 (D := D) X originalFirst fresh y
    ∂physicalSummandLaw D X 2 3) = 0
  replacementIntegrable : ∀ rawError : Bool, Integrable (fun y =>
    let t := reservedReplacementPair (D := D) q a X originalFirst fresh rawError y
    t.1 * t.2) (physicalSummandLaw D X 2 3)

theorem reservedClassSevenMomentSplitV2 {D : Trial} {H : HistoryTree 4} (q : Level) (a : ℝ)
    (X : ConnectedSummand H) (originalFirst : Bool) (fresh : OverlapPart)
    (h : ReservedClassSevenMomentOnV2 (D := D) q a X originalFirst fresh) :
    reservedReplacementMoment (D := D) q a X originalFirst fresh false +
      reservedReplacementMoment (D := D) q a X originalFirst fresh true =
    if originalFirst then physicalComponentMoment (D := D) q X .prefix fresh .whole
    else physicalComponentMoment (D := D) q X fresh .prefix .whole := by
  let P := physicalSummandLaw D X 2 3
  let m := ∫ y, reservedWholeSlot (D := D) a q X originalFirst y ∂P
  let F := reservedClassSevenFreshV2 (D := D) X originalFirst fresh
  let T := fun (rawError : Bool) y =>
    let s := reservedReplacementPair (D := D) q a X originalFirst fresh rawError y
    s.1 * s.2
  let J := fun y : ObservedTreeSample D.N X.arity 3 => if originalFirst then
    physicalProtectedPart q X y .whole *
      physicalPairPart D X.history.original X.first y.1 y.2.1 (y.2.2 1) .prefix *
      physicalPairPart D X.history.original X.second y.1 y.2.1 (y.2.2 2) fresh
    else physicalProtectedPart q X y .whole *
      physicalPairPart D X.history.original X.first y.1 y.2.1 (y.2.2 1) fresh *
      physicalPairPart D X.history.original X.second y.1 y.2.1 (y.2.2 2) .prefix
  have hEq : J = fun y => T false y + T true y + m * F y := by
    funext y
    cases originalFirst <;>
      simp only [J, F, T, m, P, reservedReplacementPair, reservedClassSevenFreshV2,
        Bool.false_eq_true, ite_false, ite_true] <;> ring
  have hSum := (h.replacementIntegrable false).add (h.replacementIntegrable true)
  have hCenter := h.freshIntegrable.const_mul m
  have hInt := integral_add hSum hCenter
  have hInt' := integral_add (h.replacementIntegrable false) (h.replacementIntegrable true)
  have hZero : (∫ y, m * F y ∂P) = 0 := by
    rw [integral_const_mul]
    change m * (∫ y, reservedClassSevenFreshV2 (D := D) X originalFirst fresh y ∂P) = 0
    rw [h.meanZero, mul_zero]
  have hJ : (∫ y, J y ∂P) =
      reservedReplacementMoment (D := D) q a X originalFirst fresh false +
      reservedReplacementMoment (D := D) q a X originalFirst fresh true := by
    rw [hEq]
    change (∫ y, (T false + T true) y + m * F y ∂P) = _
    rw [hInt]
    simp only [Pi.add_apply]
    rw [hInt', hZero, add_zero]
    rfl
  rw [← hJ]
  cases originalFirst <;> rfl

private theorem reservedClassSeven_parts (strict : Bool) (O Q : TestedOrigin)
    (f : OverlapPart → OverlapPart → ProtectedPart → ℝ) :
    ([OverlapPart.prefix, .thermal].map (fun α =>
      ([OverlapPart.prefix, .thermal].map (fun b =>
        ([ProtectedPart.whole, .projected, .privateResidual].map (fun P =>
          if componentClass strict O Q α b P = some 6 then f α b P else 0)).sum)).sum)).sum =
    if componentClass true O Q .prefix .prefix .whole = some 6 ∧ !isDrawn O then
      f .prefix .prefix .whole + f .prefix .thermal .whole
    else if componentClass true O Q .prefix .prefix .whole = some 6 ∧ !isDrawn Q then
      f .prefix .prefix .whole + f .thermal .prefix .whole
    else 0 := by
  classical
  cases strict <;> cases O <;> cases Q <;>
    simp [componentClass, isDrawn, List.map_cons, List.sum_cons, List.sum_nil]

theorem reservedClassSevenPhysicalParts_splitV2 {D : Trial} {H : HistoryTree 4}
    (q : Level) (a : ℝ) (strict : Bool) (X : ConnectedSummand H)
    (fresh : ∀ originalFirst : Bool,
      let O := X.history.testedOrigin X.first
      let Q := X.history.testedOrigin X.second
      componentClass true O Q .prefix .prefix .whole = some 6 →
      (if originalFirst then !isDrawn O else !isDrawn Q) →
      ∀ part, ReservedClassSevenMomentOnV2 (D := D) q a X originalFirst part) :
    let O := X.history.testedOrigin X.first
    let Q := X.history.testedOrigin X.second
    let partTest := fun rawError =>
      if componentClass true O Q .prefix .prefix .whole = some 6 ∧ !isDrawn O then
        reservedReplacementMoment (D := D) q a X true .prefix rawError +
          reservedReplacementMoment (D := D) q a X true .thermal rawError
      else if componentClass true O Q .prefix .prefix .whole = some 6 ∧ !isDrawn Q then
        reservedReplacementMoment (D := D) q a X false .prefix rawError +
          reservedReplacementMoment (D := D) q a X false .thermal rawError
      else 0
    ([OverlapPart.prefix, .thermal].map (fun α =>
      ([OverlapPart.prefix, .thermal].map (fun b =>
        ([ProtectedPart.whole, .projected, .privateResidual].map (fun P =>
          if componentClass strict O Q α b P = some 6 then
            physicalComponentMoment (D := D) q X α b P else 0)).sum)).sum)).sum =
    partTest false + partTest true := by
  dsimp only
  rw [reservedClassSeven_parts]
  split
  · rename_i h
    have h₁ := reservedClassSevenMomentSplitV2 q a X true .prefix (fresh true h.1 h.2 .prefix)
    have h₂ := reservedClassSevenMomentSplitV2 q a X true .thermal (fresh true h.1 h.2 .thermal)
    simp only [ite_true] at h₁ h₂
    rw [← h₁, ← h₂]
    ring
  · split
    · rename_i h
      have h₁ := reservedClassSevenMomentSplitV2 q a X false .prefix (fresh false h.1 h.2 .prefix)
      have h₂ := reservedClassSevenMomentSplitV2 q a X false .thermal (fresh false h.1 h.2 .thermal)
      simp only [Bool.false_eq_true, ite_false] at h₁ h₂
      rw [← h₁, ← h₂]
      ring
    · exact (zero_add _).symm

end SKUpper
