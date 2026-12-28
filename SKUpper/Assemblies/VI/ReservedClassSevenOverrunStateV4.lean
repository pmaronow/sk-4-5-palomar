module
public import SKUpper.Assemblies.III.PhysicalSourceNativeForkV3
public import SKUpper.Native.PhysicalSourceNativeAction
public import SKUpper.Native.PhysicalSummandForkMarginals
public import SKUpper.MarkedAdapters.RowLawsV3
import all SKUpper.W.K_5_3c_marginals_bd8a030d69d3.Main
import QuantitativePaper.VectorNoiseStateDriftCongruence

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
namespace SKUpper

abbrev ReservedPrefixRecordV4 (D : Trial) := (Couplings D.N × (Fin D.N → ℝ)) × (Fin D.N → ℝ)

def reservedPrefixReadPhysicalV4 (D : Trial) (q p : Level) (y : Sample D) :
    ReservedPrefixRecordV4 D :=
  (physicalLawForkEntrance D q y, (physicalLawForkEntrance D p y).2)

theorem reservedPrefixReadPhysical_measurableV4 (D : Trial) (q p : Level) :
    Measurable (reservedPrefixReadPhysicalV4 D q p) :=
  (measurable_physicalLawForkEntrance D q).prodMk (measurable_physicalLawForkEntrance D p).snd

def reservedPrefixRowLawV4 (D : Trial) (q p : Level) : Measure (ReservedPrefixRecordV4 D) :=
  let R := physicalRow D
  (physicalSourceForkState D q).bind (fun z => (edgeEndpoint R z.1 q p z.2).map (Prod.mk z))

private theorem restart_diagonalV4 (D : Trial) {q p : Level} (hqp : q ≤ p)
    (z : VectorState D.N) (W : VectorWienerPath D.N) :
    WithLp.ofLp (advance D q p (z,W)).2 =
      physicalNativeEdgeField D z.1.1 q p (WithLp.ofLp z.2) W := by
  unfold advance physicalNativeEdgeField
  rw [WithLp.toLp_ofLp]
  congr 1
  apply vectorNoiseStatePath_drift_congr
  · intro u hu y
    change _ • vectorMeasureGradient D.profile.val D.β (oldTime D) _ z.1 y =
      _ • vectorMeasureGradient D.profile.val D.β (oldTime D) _ (z.1.1,0) y
    rw [vectorMeasureGradient_diagonal_shift D.profile.val D.β (oldTime D) (oldTimeBound D)]
  · rw [vectorRestartHorizon, Real.coe_toNNReal _ (sub_nonneg.mpr q.property.2)]
    exact ⟨sub_nonneg.mpr hqp, sub_le_sub_right p.property.2 _⟩

theorem reservedPrefixReadPhysical_map_eqV4 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {q p : Level} (hqp : q ≤ p) :
    (physicalLaw D).map (reservedPrefixReadPhysicalV4 D q p) = reservedPrefixRowLawV4 D q p := by
  let R := physicalRow D
  let P := disorderLaw D
  let u := jointState D q
  let v := jointState D p
  let F := transition D q p
  let E : Couplings D.N × (Fin D.N → ℝ) → Measure (Fin D.N → ℝ) := fun z => edgeEndpoint R z.1 q p z.2
  let f : VectorState D.N → Couplings D.N × (Fin D.N → ℝ) := fun z => (z.1.1, WithLp.ofLp z.2)
  let g : VectorState D.N → (Fin D.N → ℝ) := fun z => WithLp.ofLp z.2
  have hg : Measurable g := (WithLp.measurable_ofLp 2 _).comp measurable_snd
  have hf : Measurable f := measurable_fst.fst.prodMk hg
  have hFP : IsMarkovKernel F := isMarkovKernel_independentNoiseKernel _ _ (measurable_advance D q p)
  have hE : Measurable E :=
    (Marked.measurable_edgeEndpoint R (fun i => ((physicalSourceRow_admissible D).2.2.2 i).2.1.measurable)).comp
      (measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))
  have hEP (z) : IsProbabilityMeasure (E z) :=
    ((Marked.normalizedRowLawsV3.2.2 _ R (physicalSourceRow_admissible D)).2 z.1 q p z.2 hqp).1
  have hfiber (z) : (F z).map g = E (f z) := by
    have ha : Measurable (fun W => advance D q p (z,W)) :=
      (measurable_advance D q p).comp measurable_prodMk_left
    change (independentNoiseKernel (vectorWienerMeasure D.N) (advance D q p) z).map g = _
    rw [independentNoiseKernel_apply _ _ (measurable_advance D q p),
      Measure.map_map hg ha]
    rw [show g ∘ (fun W => advance D q p (z,W)) =
      physicalNativeEdgeField D z.1.1 q p (WithLp.ofLp z.2) from
      funext (restart_diagonalV4 D hqp z)]
    exact (physicalSourceNativeEdgeV3 D K tag domain z.1.1 q p (WithLp.ofLp z.2) hqp).symm
  have hfst : (physicalLaw D).map (Prod.fst : Sample D → _) = P :=
    (measurePreserving_vectorMeasureSpinPathLaw_fst (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)).map_eq
  have hJoint :
      P.map (fun y => (u y, v y)) = (P.map u) ⊗ₘ F := by
    simpa only [Kernel.comap_id] using
      (restart_joint D q p hqp u (adapted_jointState D q) id measurable_id (fun _ => rfl))
  have hQ : (P.map u).map f = physicalSourceForkState D q := by
    rw [Measure.map_map hf (measurable_jointState D q), ← hfst,
      Measure.map_map (hf.comp (measurable_jointState D q)) measurable_fst]
    change (physicalLaw D).map (physicalLawForkEntrance D q) = _
    rw [physicalNativeForkState_eq_physicalLaw_map,
      physicalSourceForkState_eq_native_of_edge physicalSourceNativeEdgeV3 D K tag domain q]
  have hPu : IsProbabilityMeasure (P.map u) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_jointState D q).aemeasurable).mpr inferInstance
  change (physicalLaw D).map (((Prod.map f g) ∘ (fun y => (u y,v y))) ∘ Prod.fst) = _
  rw [← Measure.map_map ((hf.prodMap hg).comp ((measurable_jointState D q).prodMk
    (measurable_jointState D p))) measurable_fst, hfst,
    ← Measure.map_map (hf.prodMap hg) ((measurable_jointState D q).prodMk (measurable_jointState D p)),
    hJoint, measure_compProd_eq_bind_record, map_bind_record _ F E f g hf hg
      F.measurable hE (fun _ => inferInstance) hEP hfiber, hQ]
  rfl

end SKUpper
