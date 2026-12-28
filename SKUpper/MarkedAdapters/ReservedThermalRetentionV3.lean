module
public import SKUpper.Definitions.Local.VI.ReservedThermalV3
public import SKUpper.MarkedAdapters.NativeThermalPrefixV3
public import SKUpper.MarkedAdapters.NativeThermalDepartureV3

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.ReservedPairedNativePieceV3
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper Marked

variable {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
  {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
  {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a false paired key)
  (y : P.native.occupied)

def thermalRetainedSampleV3 (z : P.ThermalSample y) : P.ThermalSample y :=
  let G := P.native.rawTree y
  let F := P.thermalPair y
  (z.1, retainedThermalRecordV3 G.level (P.thermalLevel y) G.tree
    (fun b => b = G.labels F.1 ∨ b = G.labels F.2) z.2)

theorem measurable_thermalRetainedSampleV3 : Measurable (P.thermalRetainedSampleV3 y) :=
  measurable_fst.prodMk ((measurable_retainedThermalRecordV3 _ _ _ _).comp measurable_snd)

private theorem thermalSeparated_meet {i : Fin (P.native.source y).second.arity}
    (h : ReservedThermalLeavesSeparateV3 (P.native.rawTree y) (P.thermalPair y) i) :
    let G := P.native.rawTree y
    let F := P.thermalPair y
    ∀ b : SpinAddress G.tree, (b = G.labels F.1 ∨ b = G.labels F.2) →
      b ≠ G.labels i ∧ meetLevel G.level b (G.labels i) ≤ P.thermalLevel y := by
  intro G F b hb
  obtain ⟨_,hne₁,hne₂,d,hd,_,hpath⟩ := h
  rcases hb with rfl | rfl
  · exact ⟨fun h => hne₁ (G.labels.injective h).symm,
      meetLevel_le_of_native_departureV3 G F i F.1 hd (hpath F.1 (by simp [F]))⟩
  · exact ⟨fun h => hne₂ (G.labels.injective h).symm,
      meetLevel_le_of_native_departureV3 G F i F.2 hd (hpath F.2 (by simp [F]))⟩

private theorem thermalSpin_retained_sample (i : Fin (P.native.source y).second.arity)
    (h : ReservedThermalLeavesSeparateV3 (P.native.rawTree y) (P.thermalPair y) i)
    (z : P.ThermalSample y) : P.thermalSpin y i (P.thermalRetainedSampleV3 y z) = P.thermalSpin y i z :=
  spinAt_retainedThermalRecordV3 _ (P.native.rawTree y).schedule.1 _ _ _ _ (P.thermalSeparated_meet y h) _

private theorem thermalField_retained_sample (i : Fin (P.native.source y).second.arity) (r : Level)
    (h : r ≤ P.thermalLevel y ∨ ReservedThermalLeavesSeparateV3 (P.native.rawTree y) (P.thermalPair y) i)
    (z : P.ThermalSample y) : P.thermalField y i r (P.thermalRetainedSampleV3 y z) = P.thermalField y i r z :=
  fieldAlong_retainedThermalRecordV3 _ _ (P.native.rawTree y).schedule.1 _ _ _ _ _ _ _
    (h.imp id fun h b hb => (P.thermalSeparated_meet y h b hb).2)

private theorem thermalTest_retained_sample (retainStemSpin : Bool) (h : P.thermalDeparture y retainStemSpin)
    (z : P.ThermalSample y) : P.thermalTest y (P.thermalRetainedSampleV3 y z) = P.thermalTest y z := by
  let w : Fin 3 := if key.originalFirst then 1 else 2
  let M := P.native.source y
  let rz := P.thermalRetainedSampleV3 y z
  have same (j : Fin 3) (hj : j = 0 ∨ j = w) :
      (P.native.nativeRead y rz).2.2 j = (P.native.nativeRead y z).2.2 j :=
    P.thermalField_retained_sample y _ _ (h.2.2 j hj) z
  have ht (s : P.ThermalSample y) : (P.native.test y (P.native.finiteRead y s)).2 =
      reservedReplacementPair (D := D) y.val.1.2 a M.reservedSummand key.originalFirst
        key.freshPart false (P.native.nativeRead y s) :=
    P.tests y y.property (P.native.nativeRead y s)
  have hs₀ := same 0 (Or.inl rfl)
  have hsw := same w (Or.inr rfl)
  have hg : (P.native.nativeRead y rz).1 = (P.native.nativeRead y z).1 := rfl
  change (P.native.test y (P.native.finiteRead y rz)).2.1 =
    (P.native.test y (P.native.finiteRead y z)).2.1
  rw [ht, ht]
  cases hside : key.originalFirst <;>
    simp only [w,hside,Bool.false_eq_true,ite_false,ite_true] at hsw <;>
    simp only [reservedReplacementPair, reservedWholeSlot, Bool.false_eq_true, ite_false, ite_true,
      physicalPairPart] <;>
    rw [hg,hs₀,hsw]

private theorem measurable_thermalSpinV3 (i : Fin (P.native.source y).second.arity) :
    Measurable (P.thermalSpin y i) :=
  (measurable_observationLeafSpin _ _).comp measurable_snd

private theorem measurable_thermalFieldV3 (i : Fin (P.native.source y).second.arity) (r : Level) :
    Measurable (P.thermalField y i r) :=
  (measurable_fieldAlong _ _ _ _ _).comp (measurable_const.prodMk measurable_snd)

private theorem measurable_thermalTestV3 : Measurable (P.thermalTest y) := by
  have read : Measurable (P.native.finiteRead y) := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
      (Measurable.of_eval fun i => ?_))
    · exact P.measurable_thermalSpinV3 y (P.native.draw y i)
    · exact P.measurable_thermalFieldV3 y (P.native.draw y (P.native.path i)) (P.native.mark y i)
  have hVal : Measurable (fun x : PUnit × ℝ × ℝ => x.2.1) := measurable_fst.comp measurable_snd
  exact hVal.comp ((P.native.testMeasurable y y.property).comp read)

theorem thermalSubfields_kept_le_retainedV3 (retainStemSpin : Bool) (h : P.thermalDeparture y retainStemSpin) :
    (P.thermalSubfields y retainStemSpin).kept ≤
      MeasurableSpace.comap (P.thermalRetainedSampleV3 y) inferInstance := by
  let full : MeasurableSpace (P.ThermalSample y) := inferInstance
  let kept := MeasurableSpace.comap (P.thermalRetainedSampleV3 y) full
  have entails {X : Type} [MeasurableSpace X] (f : P.ThermalSample y → X) (hf : Measurable[full] f)
      (hs : ∀ z, f (P.thermalRetainedSampleV3 y z) = f z) : MeasurableSpace.comap f inferInstance ≤ kept :=
    MeasurableSpace.comap_le_comap_of_eq_comp f hf (funext hs).symm
  have hg : MeasurableSpace.comap (Prod.fst : P.ThermalSample y → Couplings D.N) inferInstance ≤ kept :=
    entails _ measurable_fst (fun _ => rfl)
  have hEarly : (P.thermalSubfields y retainStemSpin).early ≤ kept := by
    change _ ⊔ _ ⊔ _ ≤ kept
    refine sup_le (sup_le hg (iSup_le fun v => ?_)) (iSup_le fun i => ?_)
    · exact entails _ (P.measurable_thermalFieldV3 y _ _) (P.thermalField_retained_sample y _ _ (.inl v.property))
    · exact entails _ (P.measurable_thermalSpinV3 y _)
        (P.thermalSpin_retained_sample y _ (h.2.1 i.val i.property))
  have hEntry : (P.thermalSubfields y retainStemSpin).entering ≤ kept := by
    refine sup_le hEarly (entails _ (measurable_fst.prodMk (P.measurable_thermalFieldV3 y _ _)) ?_)
    exact fun z => Prod.ext rfl (P.thermalField_retained_sample y _ _ (.inl le_rfl) z)
  change (_ ⊔ (if retainStemSpin then _ else _)) ⊔ _ ≤ kept
  refine sup_le (sup_le hEntry ?_) (entails _ (P.measurable_thermalTestV3 y) (P.thermalTest_retained_sample y retainStemSpin h))
  by_cases hStem : retainStemSpin = true
  · simp only [hStem, ite_true]
    exact entails _ (P.measurable_thermalSpinV3 y _) (P.thermalSpin_retained_sample y _ (h.1 hStem))
  · simp only [hStem, Bool.false_eq_true, ite_false, bot_le]

end SKUpper.ReservedPairedNativePieceV3
