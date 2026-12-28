module
public import SKUpper.Marked.ProtectedHeat
public import SKUpper.Marked.ScheduledRecords

public section
noncomputable section
open MeasureTheory
namespace SKUpper.Marked
open FourPapersCommon QuantitativePaper

private def chartSchedule (tie : Bool) (z : ProtectedIndex) : ℕ → Level :=
  protectedSchedule (if tie = true then z.val.2 else z.val.1) z.val.2

private theorem measurable_chartSchedule (tie : Bool) (j : ℕ) :
    Measurable (fun z => chartSchedule tie z j) := by
  have hp : Measurable (fun z : ProtectedIndex => z.val.1) :=
    measurable_fst.comp measurable_subtype_coe
  have hq : Measurable (fun z : ProtectedIndex => z.val.2) :=
    measurable_snd.comp measurable_subtype_coe
  match j with
  | 0 => exact measurable_const
  | 1 =>
    cases tie with
    | false => exact hp
    | true => exact hq
  | 2 => exact hq
  | j+3 => exact measurable_const

private def protectedTerminal (D : Trial) (Z : SourceTest D 4)
    (x : RawSample ((D.N-1)+2) protectedTree) : ℝ :=
  Z (fun i => spinAt (ProtectedGenealogy.labels i) x.2)

private theorem measurable_protectedTerminal (D : Trial) (Z : SourceTest D 4) :
    Measurable (protectedTerminal D Z) :=
  (measurable_of_countable Z).comp (Measurable.of_eval fun i =>
    (measurable_observationLeafSpin protectedTree (ProtectedGenealogy.labels i)).comp measurable_snd)

private theorem protectedValue_eq_scheduled (D : Trial) (Z : SourceTest D 4)
    (ζ : SourceParameters) (tie : Bool) (z : ProtectedIndex) :
    (protectedFactor D Z z tie).value ζ =
      ∫ x, protectedTerminal D Z x ∂rawLaw (twoProbeRow D ζ) (chartSchedule tie z) protectedTree := by
  have ht := ProtectedGenealogy.tiedHistory_original ProtectedGenealogy.labels z.property.1
    (z.property.2.1.trans_lt z.property.2.2)
    ((protectedSchedule_antitone_iff z.val.2 z.val.2).2 le_rfl)
  cases tie with
  | true =>
    simp only [protectedFactor, true_or, dite_true, RawTreeTest.value, ht]
    rfl
  | false =>
    by_cases hz : z.val.1 = z.val.2
    · rw [← protectedFactor_at_tie D Z z hz]
      simp only [protectedFactor, true_or, dite_true, RawTreeTest.value, ht, chartSchedule,
        Bool.false_eq_true, ite_false, hz]
      rfl
    · have hp : z.val.2 < z.val.1 := lt_of_le_of_ne z.property.2.1 (Ne.symm hz)
      have hs := ProtectedGenealogy.strictHistory_original ProtectedGenealogy.labels z.property.1
        hp z.property.2.2 ((protectedSchedule_antitone_iff z.val.1 z.val.2).2 z.property.2.1)
      simp only [protectedFactor, Bool.false_eq_true, hz, or_false, dite_false, RawTreeTest.value, hs]
      rfl

theorem measurable_protectedFactor_value (D : Trial) (Z : SourceTest D 4)
    (ζ : SourceParameters) (hr : AdmissibleRow (twoProbeRow D ζ)) (tie : Bool) :
    Measurable (fun z => (protectedFactor D Z z tie).value ζ) := by
  simp_rw [protectedValue_eq_scheduled]
  exact scheduledRecordIntegral _ hr (chartSchedule tie) (measurable_chartSchedule tie) protectedTree
    (measurable_protectedTerminal D Z)

theorem measurable_protectedJet_nil {D : Trial} (A : SourceChoices D) (Z : SourceTest D 4)
    (ζ : SourceParameters) (hr : AdmissibleRow (twoProbeRow D ζ)) :
    Measurable (protectedJet A Z (fun _ => 1) ζ []) := by
  have he : protectedJet A Z (fun _ => 1) ζ [] = fun z =>
      (protectedFactor D Z z true).value ζ - (protectedFactor D Z z false).value ζ := by
    funext z
    simp only [protectedJet, sourceJet, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, one_mul]
  rw [he]
  change Measurable ((fun z => (protectedFactor D Z z true).value ζ) -
    (fun z => (protectedFactor D Z z false).value ζ))
  exact (measurable_protectedFactor_value D Z ζ hr true).sub (measurable_protectedFactor_value D Z ζ hr false)

end SKUpper.Marked
