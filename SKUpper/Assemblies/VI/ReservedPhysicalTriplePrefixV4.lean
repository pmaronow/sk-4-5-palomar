module
public import SKUpper.Assemblies.VI.ReservedClassSevenOverrunStateV4
import all SKUpper.Assemblies.VI.ReservedClassSevenOverrunStateV4
import all SKUpper.W.K_5_3c_marginals_bd8a030d69d3.Main

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup

namespace SKUpper

abbrev ReservedTriplePrefixRecordV4 (D : Trial) := ReservedPrefixRecordV4 D × (Fin D.N → ℝ)

def reservedTriplePrefixReadPhysicalV4 (D : Trial) (q o f : Level) (y : Sample D) :
    ReservedTriplePrefixRecordV4 D :=
  (reservedPrefixReadPhysicalV4 D q o y, (physicalLawForkEntrance D f y).2)

theorem reservedTriplePrefixReadPhysical_measurableV4 (D : Trial) (q o f : Level) :
    Measurable (reservedTriplePrefixReadPhysicalV4 D q o f) :=
  (reservedPrefixReadPhysical_measurableV4 D q o).prodMk
    (measurable_physicalLawForkEntrance D f).snd

def reservedTriplePrefixRowLawV4 (D : Trial) (q o f : Level) :
    Measure (ReservedTriplePrefixRecordV4 D) :=
  (reservedPrefixRowLawV4 D q o).bind fun z =>
    (edgeEndpoint (physicalRow D) z.1.1 o f z.2).map (Prod.mk z)

theorem reservedTriplePrefixReadPhysical_map_eqV4 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {q o f : Level} (hqo : q ≤ o) (hof : o ≤ f) :
    (physicalLaw D).map (reservedTriplePrefixReadPhysicalV4 D q o f) =
      reservedTriplePrefixRowLawV4 D q o f := by
  let P := disorderLaw D
  let Y := fun w => (jointState D q w, jointState D o w)
  let v := jointState D f
  let F : Kernel (VectorState D.N × VectorState D.N) (VectorState D.N) :=
    (transition D o f).comap Prod.snd measurable_snd
  let readEarlier : VectorState D.N × VectorState D.N → ReservedPrefixRecordV4 D :=
    fun z => ((z.2.1.1, WithLp.ofLp z.1.2), WithLp.ofLp z.2.2)
  let readField : VectorState D.N → (Fin D.N → ℝ) := fun z => WithLp.ofLp z.2
  let E : ReservedPrefixRecordV4 D → Measure (Fin D.N → ℝ) :=
    fun z => edgeEndpoint (physicalRow D) z.1.1 o f z.2
  have hfield : Measurable readField := (WithLp.measurable_ofLp 2 _).comp measurable_snd
  have hread : Measurable readEarlier :=
    (measurable_snd.fst.fst.prodMk (hfield.comp measurable_fst)).prodMk
      (hfield.comp measurable_snd)
  have hYm : Measurable Y := (measurable_jointState D q).prodMk (measurable_jointState D o)
  have hY : Measurable[vectorBrownianFiltration D.N (o : ℝ).toNNReal] Y :=
    ((adapted_jointState D q).mono
      ((vectorBrownianFiltration D.N).mono (Real.toNNReal_le_toNNReal hqo)) le_rfl).prodMk
      (adapted_jointState D o)
  have hF : IsMarkovKernel F := by
    have : IsMarkovKernel (transition D o f) :=
      isMarkovKernel_independentNoiseKernel _ _ (measurable_advance D o f)
    dsimp only [F]
    infer_instance
  have hE : Measurable E :=
    (Marked.measurable_edgeEndpoint (physicalRow D)
      (fun i => ((physicalSourceRow_admissible D).2.2.2 i).2.1.measurable)).comp
      (measurable_fst.fst.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))
  have hEP (z) : IsProbabilityMeasure (E z) :=
    ((Marked.normalizedRowLawsV3.2.2 _ (physicalRow D) (physicalSourceRow_admissible D)).2
      z.1.1 o f z.2 hof).1
  have hfiber (z) : (F z).map readField = E (readEarlier z) := by
    have ha : Measurable (fun w : VectorWienerPath D.N => advance D o f (z.2, w)) :=
      (measurable_advance D o f).comp measurable_prodMk_left
    change (independentNoiseKernel (vectorWienerMeasure D.N) (advance D o f) z.2).map readField = _
    rw [independentNoiseKernel_apply _ _ (measurable_advance D o f), Measure.map_map hfield ha]
    rw [show readField ∘ (fun W => advance D o f (z.2,W)) =
      physicalNativeEdgeField D z.2.1.1 o f (WithLp.ofLp z.2.2) from
      funext (restart_diagonalV4 D hof z.2)]
    exact (physicalSourceNativeEdgeV3 D K tag domain z.2.1.1 o f (WithLp.ofLp z.2.2) hof).symm
  have hfst : (physicalLaw D).map (Prod.fst : Sample D → _) = P :=
    (measurePreserving_vectorMeasureSpinPathLaw_fst (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)).map_eq
  have hJoint : P.map (fun w => (Y w, v w)) = (P.map Y) ⊗ₘ F :=
    restart_joint D o f hof Y hY Prod.snd measurable_snd (fun _ => rfl)
  have hQ : (P.map Y).map readEarlier = reservedPrefixRowLawV4 D q o := by
    rw [Measure.map_map hread hYm, ← hfst, Measure.map_map (hread.comp hYm) measurable_fst]
    exact reservedPrefixReadPhysical_map_eqV4 domain hqo
  have hPY : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).mpr inferInstance
  change (physicalLaw D).map (((Prod.map readEarlier readField) ∘ (fun w => (Y w,v w))) ∘ Prod.fst) = _
  rw [← Measure.map_map ((hread.prodMap hfield).comp (hYm.prodMk (measurable_jointState D f)))
      measurable_fst, hfst,
    ← Measure.map_map (hread.prodMap hfield) (hYm.prodMk (measurable_jointState D f)),
    hJoint, measure_compProd_eq_bind_record, map_bind_record _ F E readEarlier readField hread hfield
      F.measurable hE (fun _ => inferInstance) hEP hfiber, hQ]
  rfl

end SKUpper
