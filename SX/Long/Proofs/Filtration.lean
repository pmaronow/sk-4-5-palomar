module
public import SX.Long.Statements.Projection

namespace SKSharp.Long.Proofs

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped Classical

noncomputable section

private abbrev fRaw (D : SKUpper.Trial) : MeasurableSpace (SKUpper.Sample D) := inferInstance

private abbrev fComplete (D : SKUpper.Trial) : MeasurableSpace (SKUpper.Sample D) :=
  @NullMeasurableSpace.instMeasurableSpace (SKUpper.Sample D) (fRaw D) (SKUpper.physicalLaw D)

private def FSample (D : SKUpper.Trial) := SKUpper.Sample D

private instance fInst (D : SKUpper.Trial) : MeasurableSpace (FSample D) := fComplete D

private abbrev FP (D : SKUpper.Trial) : Measure (FSample D) :=
  (SKUpper.physicalLaw D).completion

private theorem fRaw_le (D : SKUpper.Trial) : fRaw D ≤ fComplete D :=
  fun _ hs => hs.nullMeasurableSet

private abbrev fNull (D : SKUpper.Trial) : MeasurableSpace (SKUpper.Sample D) :=
  MeasurableSpace.generateFrom {s | SKUpper.physicalLaw D s = 0}

private def obsFiltration (D : SKUpper.Trial) :
    @MeasureTheory.Filtration (FSample D) Level _ (fComplete D) where
  seq t := SKUpper.observedPast D t ⊔ fNull D
  mono' := by
    intro q p hqp
    unfold SKUpper.observedPast
    refine sup_le_sup (sup_le_sup le_rfl (iSup_le fun r => ?_)) le_rfl
    exact le_iSup (fun t : {r : Level // r ≤ p} =>
      MeasurableSpace.comap (fun x : SKUpper.Sample D =>
        QuantitativePaper.vectorMeasureState D.profile.val D.β (SKUpper.oldTime D)
          (SKUpper.oldTimeBound D) (t.1 : ℝ).toNNReal x.1) inferInstance)
      ⟨r.val, r.property.trans hqp⟩
  le' := by
    intro t
    apply sup_le _ (MeasurableSpace.generateFrom_le fun _ hs => NullMeasurableSet.of_null hs)
    apply le_trans _ (fRaw_le D)
    unfold SKUpper.observedPast
    refine sup_le measurable_fst.fst.comap_le (iSup_le fun r => ?_)
    exact ((QuantitativePaper.measurable_uncurry_vectorMeasureState (n := D.N) D.profile.val D.β
      (SKUpper.oldTime D) (SKUpper.oldTimeBound D)).comp
        (measurable_const.prodMk measurable_fst)).comap_le

private abbrev fPhys (D : SKUpper.Trial) :
    @MeasureTheory.Filtration (FSample D) Level _ (fComplete D) :=
  (obsFiltration D).rightCont

private theorem fEq (D : SKUpper.Trial) (z : Level) :
    (fPhys D).seq z = SKUpper.augmentedPast (SKUpper.physicalLaw D) (SKUpper.observedPast D) z := by
  change (obsFiltration D).rightCont.seq z = _
  by_cases h : z = 1
  · subst z
    have htop : IsMax (1 : Level) := fun _ _ => by exact le_top
    have e : (obsFiltration D).rightCont.seq (1 : Level) = (obsFiltration D).seq 1 :=
      MeasureTheory.Filtration.rightCont_eq_of_isMax (obsFiltration D) htop
    rw [e, SKUpper.augmentedPast, ite_eq_left rfl]
    rfl
  · have htop : ¬ IsMax z := not_isMax_iff_ne_top.mpr h
    have e : (obsFiltration D).rightCont.seq z =
        ⨅ r > z, (obsFiltration D).seq r :=
      MeasureTheory.Filtration.rightCont_eq_of_not_isMax (obsFiltration D) htop
    rw [e, SKUpper.augmentedPast, ite_eq_right h]
    simp only [iInf_subtype, obsFiltration]
    rfl

private theorem fUsual (D : SKUpper.Trial) :
    SKUpper.UsualProjectionFiltration (FP D) (fPhys D) := by
  refine ⟨Measure.completion.isComplete _, ?_, fun z s hs => ?_⟩
  · refine ⟨?_⟩
    intro i s hs
    have he := congrArg
      (fun F : @MeasureTheory.Filtration (FSample D) Level _ (fComplete D) => F.seq i)
      (MeasureTheory.Filtration.rightCont_self (obsFiltration D))
    exact he ▸ hs
  · have hn : MeasurableSet[fNull D] s :=
      MeasurableSpace.measurableSet_generateFrom (show SKUpper.physicalLaw D s = 0 from hs)
    exact MeasureTheory.Filtration.le_rightCont (obsFiltration D) z s
      ((le_sup_right : fNull D ≤ SKUpper.observedPast D z ⊔ fNull D) s hn)

public theorem Filtration : SKSharp.Long.FiltrationStatement := by
  unfold SKSharp.Long.FiltrationStatement
  intro D _
  refine ⟨fPhys D, ?_⟩
  unfold SKSharp.Long.Usual
  exact ⟨fUsual D, fun q => fEq D q⟩

end
end SKSharp.Long.Proofs
