module
public import SKUpper.Definitions.Local.III.PhysicalSourceEndpointV3
public import SKUpper.Assemblies.I.FixedTrialRowAlignment
public import FourPapersCommon.CompProdComapMap

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory FourPapersCommon
namespace SKUpper
open QuantitativePaper QuantitativeFollowup

set_option maxHeartbeats 500000

theorem physicalSourceRoot_eq_offDiagonal (D : Trial) :
    rowRoot (physicalRow D) =
      vectorOffDiagonalOuterLaw D.profile.val D.β (oldTime D) D.s := by
  rw [rowRoot, physicalRow_rootNormalizer_eq_offDiagonal, vectorOffDiagonalOuterLaw,
    Measure.tilted]
  congr 1
  funext g
  rw [rowPotentialAgreement D g]
  rfl

private def fullForkEntrance (D : Trial) (q : Level)
    (y : VectorDisorderBrownianSample D.N) : Couplings D.N × (Fin D.N → ℝ) :=
  (y.1.1, WithLp.ofLp (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
    (q : ℝ).toNNReal y))

private theorem measurable_fullForkEntrance (D : Trial) (q : Level) :
    Measurable (fullForkEntrance D q) := by
  let p : VectorState D.N → Couplings D.N × (Fin D.N → ℝ) :=
    fun z => (z.1.1, WithLp.ofLp z.2)
  let F := vectorMeasureJointState (n := D.N) D.profile.val D.β (oldTime D)
    (oldTimeBound D) (q : ℝ).toNNReal
  change Measurable (p ∘ F)
  have h₁ : Measurable (fun z : VectorState D.N => z.1.1) := measurable_fst.fst
  have h₂ : Measurable (fun z : VectorState D.N => WithLp.ofLp z.2) :=
    (WithLp.measurable_ofLp 2 (Fin D.N → ℝ)).comp measurable_snd
  have hp : Measurable p := h₁.prodMk h₂
  exact hp.comp (measurable_vectorMeasureJointState D.profile.val D.β
    (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal)

private theorem q_toNNReal_le_one (q : Level) : (q : ℝ).toNNReal ≤ 1 := by
  have h : (q : ℝ).toNNReal ≤ (1 : ℝ).toNNReal := Real.toNNReal_mono q.property.2
  simpa only [Real.toNNReal_one] using h

private theorem physicalNativeForkState_eq_map (D : Trial) (q : Level) :
    (physicalLaw D).map (fullForkEntrance D q ∘ Prod.fst) = physicalNativeForkState D q := by
  let e := fullForkEntrance D q
  have he : Measurable e := measurable_fullForkEntrance D q
  have hdiag : e ∘ vectorRemoveDiagonalSample = e := by
    funext y
    simp only [Function.comp_apply, e, fullForkEntrance, vectorMeasureState_diagonal_shift
      D.profile.val D.β (oldTime D) (oldTimeBound D) _ (q_toNNReal_le_one q) y]
    rfl
  change (physicalLaw D).map (e ∘ Prod.fst) = _
  rw [← Measure.map_map he measurable_fst]
  have hfst : (physicalLaw D).map Prod.fst =
      vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s :=
    (measurePreserving_vectorMeasureSpinPathLaw_fst (n := D.N)
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).map_eq
  rw [hfst]
  rw [← hdiag, ← Measure.map_map he measurable_vectorRemoveDiagonalSample,
    vectorMeasureDisorderTilt_removeDiagonal _ _ _ _ (oldTimeBound D)]
  have : IsProbabilityMeasure (vectorOffDiagonalOuterLaw (n := D.N)
      D.profile.val D.β (oldTime D) D.s) :=
    vectorOffDiagonalOuterLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  rw [← (Measure.map_id (μ := vectorBrownianMeasure D.N)),
    Measure.map_prod_map _ _ measurable_vectorOffDiagonalCompletion measurable_id,
    Measure.map_map he (measurable_vectorOffDiagonalCompletion.prodMap measurable_id)]
  rw [physicalNativeForkState, physicalSourceRoot_eq_offDiagonal]
  rfl

private theorem nativeFork_terminalKernel (D : Trial) (q : Level) :
    terminalKernel D q =ᵐ[physicalLaw D]
      fun p => physicalNativeForkArm D q (fullForkEntrance D q p.1) := by
  have h := vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  filter_upwards [h] with p hp
  rw [show terminalKernel D q p = vectorConditionalTerminalSpinKernel
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q p from rfl,
    hp, cavityVectorEndpointSpinKernel_removeDiagonal, physicalNativeForkArm, Kernel.comap_apply]
  rfl

theorem replicaLaw_pair_eq_nativeFork (D : Trial) (q : Level) :
    (replicaLaw D q).map Prod.snd = (physicalNativeForkState D q).bind (fun z =>
      (physicalNativeForkArm D q z).prod (physicalNativeForkArm D q z)) := by
  let enter := fullForkEntrance D q ∘ (Prod.fst : Sample D → VectorDisorderBrownianSample D.N)
  let A := physicalNativeForkArm D q
  let B := A ×ₖ A
  have hm : Measurable enter := (measurable_fullForkEntrance D q).comp measurable_fst
  have : IsMarkovKernel (terminalKernel D q) :=
    vectorConditionalTerminalSpinKernel_markov D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have hpair : ⇑(terminalKernel D q ×ₖ terminalKernel D q) =ᵐ[physicalLaw D]
      ⇑(B.comap enter hm) := by
    filter_upwards [nativeFork_terminalKernel D q] with p hp
    rw [Kernel.comap_apply, Kernel.prod_apply, show B = A ×ₖ A from rfl,
      Kernel.prod_apply, hp]
    rfl
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  change ((physicalLaw D) ⊗ₘ (terminalKernel D q ×ₖ terminalKernel D q)).map Prod.snd = _
  rw [Measure.compProd_congr hpair]
  have he := compProd_comap_map_history (physicalLaw D) enter hm B
  have H := congrArg (fun P : Measure ((Couplings D.N × (Fin D.N → ℝ)) ×
    (Configuration D.N × Configuration D.N)) => P.map Prod.snd) he
  have hH : Measurable (fun p : Sample D × (Configuration D.N × Configuration D.N) =>
      (enter p.1, p.2)) := (hm.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_map measurable_snd hH] at H
  change ((physicalLaw D) ⊗ₘ (B.comap enter hm)).map Prod.snd =
    ((physicalLaw D).map enter ⊗ₘ B).snd at H
  have : IsProbabilityMeasure (physicalNativeForkState D q) := by
    rw [← physicalNativeForkState_eq_map]
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  rw [H, physicalNativeForkState_eq_map, Measure.snd_compProd]
  congr 1
  funext z
  exact Kernel.prod_apply A A z

end SKUpper
