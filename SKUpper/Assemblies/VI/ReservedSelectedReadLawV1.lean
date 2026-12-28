module
public import SKUpper.Assemblies.VI.ReservedSelectedNativePieceV1
public import SKUpper.Assemblies.VI.ReservedSelectedScheduledTestLawV2
public import SKUpper.Assemblies.VI.ReservedClassScheduleChartsV6

public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper

namespace SKUpper.Route

private def castPair {k l : ℕ} (e : k = l) (p : Fin k × Fin k) : Fin l × Fin l :=
  (Fin.cast e p.1, Fin.cast e p.2)

private theorem nativeTestLaw_eq_scheduled {D : Trial} {H : HistoryTree 4}
    (X : ConnectedSummand H) {k : ℕ} (e : X.arity = k) (G : OriginalTree k)
    (original : Fin 4 → Fin k) (first second : Fin k × Fin k)
    (hG : cast (congrArg OriginalTree e) X.history.original = G)
    (hOriginal : Fin.cast e ∘ X.original = original)
    (hFirst : castPair e X.first = first) (hSecond : castPair e X.second = second)
    (q : Level) (a : ℝ) (originalFirst : Bool) (fresh : OverlapPart) (raw : Bool) :
    (physicalSummandLaw D X 2 3).map
      (fun y => (PUnit.unit, reservedReplacementPair (D := D) q a X originalFirst fresh raw y)) =
      (observedTreeLaw (physicalRow D) G (reservedClassSchedulePathV6 original first second)
        (reservedClassScheduleMarksV6 G original first second)).map (fun y =>
        (PUnit.unit, reservedReplacementPairOnScheduleV2 D G original first second
          q a originalFirst fresh raw y)) := by
  subst k
  have hG' : G = X.history.original := hG.symm
  have hO : original = X.original := hOriginal.symm
  have hF : first = X.first := by simpa only [castPair, Fin.cast_refl, id_eq, Prod.mk.eta] using hFirst.symm
  have hS : second = X.second := by simpa only [castPair, Fin.cast_refl, id_eq, Prod.mk.eta] using hSecond.symm
  rw [hG', hO, hF, hS]
  simp_rw [reservedReplacementPair_eq_scheduledV2]
  rfl

theorem measurable_selectedReadLawV1 {D : Trial} (hρ : 0 < D.ρ) (rows : RowKernelStatement)
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (R : ReservedPairedSelectedRowV1 paired key)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (labels : Fin R.arity ≃ SpinAddress T)
    (schedule : R.occupied → ℕ → Level)
    (measured : ∀ j, Measurable (fun i => schedule i j))
    (valid : ∀ i, Antitone (schedule i) ∧ schedule i 0 = 1 ∧ schedule i d = 0)
    (original : Fin 4 → Fin R.arity) (first second : Fin R.arity × Fin R.arity)
    (hNative : ∀ i : R.occupied, let X := (R.moves i).reservedSummand
      let e := (R.arityEq i).symm
      cast (congrArg OriginalTree e) X.history.original =
        (⟨d,T,schedule i,valid i,labels⟩ : OriginalTree R.arity) ∧
      Fin.cast e ∘ X.original = original ∧
      (Fin.cast e X.first.1, Fin.cast e X.first.2) = first ∧
      (Fin.cast e X.second.1, Fin.cast e X.second.2) = second)
    (a : ℝ) (raw : Bool) : Measurable (R.readLaw a raw) := by
  let q (i : R.occupied) := i.val.1.2
  have hq : Measurable q := measurable_snd.comp (measurable_fst.comp measurable_subtype_coe)
  have hMeas := measurable_reservedReplacementTestLawOnScheduleV2 D hρ rows T labels
    schedule measured valid original first second q hq a key.originalFirst key.freshPart raw
  have hEq : R.readLaw a raw = fun i =>
      let G : OriginalTree R.arity := ⟨d,T,schedule i,valid i,labels⟩
      (observedTreeLaw (physicalRow D) G (reservedClassSchedulePathV6 original first second)
        (reservedClassScheduleMarksV6 G original first second)).map (fun y =>
        ((PUnit.unit : PUnit.{1}), reservedReplacementPairOnScheduleV2 D G original first second
          (q i) a key.originalFirst key.freshPart raw y)) := by
    funext i
    obtain ⟨hG,hO,hF,hS⟩ := hNative i
    exact nativeTestLaw_eq_scheduled (R.moves i).reservedSummand (R.arityEq i).symm _
      original first second hG hO hF hS (q i) a key.originalFirst key.freshPart raw
  rw [hEq]
  exact hMeas

end SKUpper.Route
