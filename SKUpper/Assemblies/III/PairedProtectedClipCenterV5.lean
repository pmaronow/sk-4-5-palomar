module
public import SKUpper.Assemblies.III.PairedProtectedRestTransportV5
import all SKUpper.Assemblies.III.PositiveTreeComparisonV2

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup

namespace SKUpper

theorem clipMean_eq_replicaLawV5 (D : Trial) (q : Level) :
    clipMean D q =
      ∫ z : Configuration D.N × Configuration D.N,
        clip (endpointWidth D.N) (overlap D.N z.1 z.2 - expectedSelfOverlap D q)
        ∂(replicaLaw D q).map Prod.snd := by
  let μ := physicalLaw D
  let κ := terminalKernel D q
  let _ : IsProbabilityMeasure μ :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsMarkovKernel κ := vectorConditionalTerminalSpinKernel_markov
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  let f := fun z : Configuration D.N × Configuration D.N =>
    clip (endpointWidth D.N) (overlap D.N z.1 z.2 - expectedSelfOverlap D q)
  have hf : Measurable f := measurable_of_finite f
  have hi : Integrable (f ∘ Prod.snd) (μ ⊗ₘ (κ ×ₖ κ)) :=
    (Integrable.of_finite : Integrable f ((μ ⊗ₘ (κ ×ₖ κ)).map Prod.snd)).comp_measurable
      measurable_snd
  change (∫ p, pairClip D q p ∂μ) = ∫ z, f z ∂(μ ⊗ₘ (κ ×ₖ κ)).map Prod.snd
  rw [integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  change (∫ p, pairClip D q p ∂μ) = ∫ z, (f ∘ Prod.snd) z ∂(μ ⊗ₘ (κ ×ₖ κ))
  rw [Measure.integral_compProd hi]
  apply integral_congr_ae
  filter_upwards [vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q] with p hp
  change pairClip D q p = ∫ z, f z ∂(κ ×ₖ κ) p
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, pairClip]
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl fun τ _ => ?_)
  rw [Kernel.prod_apply, ← singleton_prod_singleton, measureReal_prod_prod]
  change (jointSpinWeight D q p σ * jointSpinWeight D q p τ) * f (σ,τ) =
    (κ p).real {σ} * (κ p).real {τ} * f (σ,τ)
  rw [show κ p = _ from hp]
  rfl

theorem fullProtectedMean_zeroV5 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {k : ℕ} (G : OriginalTree k) (i j : Fin k)
    (distinct : i ≠ j) (q : Level) (meet : pairMeet G (i,j) = q) :
    originalTestValue D (sourceFace 0 1) G (fun σ => rawProtectedTest D q true (σ i) (σ j)) =
      0 := by
  let ζ := sourceAxis (fun _ => 0) 1 1
  have hζ : sourceFace 0 1 = ζ := by
    ext t
    fin_cases t <;> simp [ζ, sourceAxis, sourceFace, sourceParameter, projIcc, Fin.isValue]
  let read : Couplings ((D.N-1)+2) × FiniteTerminalGenealogy.Records
      (VectorBrownianSample ((D.N-1)+2)) (SourceSpin D) G.tree →
      Fin k → Configuration D.N := fun y a =>
    sourcePhysicalSpin D 1 (spinAt (G.labels a) y.2)
  have hRead : Measurable read := Measurable.of_eval fun a =>
    (measurable_of_finite (sourcePhysicalSpin D 1)).comp
      ((measurable_observationLeafSpin G.tree (G.labels a)).comp measurable_snd)
  let pair := fun σ : Fin k → Configuration D.N => (σ i, σ j)
  have hPair : Measurable pair := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  let C := fun z : Configuration D.N × Configuration D.N => centeredPairClip D q z.1 z.2
  have hC : Measurable C := measurable_of_finite C
  obtain ⟨overlaps, _, marginals⟩ := physicalSourceEndpointClosedV3 D K tag domain k G
    (Nat.zero_lt_of_lt i.isLt) 1
  have law := marginals i j distinct
  change (sourcePhysicalSpinsLaw D G 1).map pair = (replicaLaw D (pairMeet G (i,j))).map Prod.snd at law
  rw [meet] at law
  have : IsProbabilityMeasure (replicaLaw D q) :=
    vectorConditionalReplicaLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have : IsProbabilityMeasure ((replicaLaw D q).map (Prod.snd : Sample D ×
      (Configuration D.N × Configuration D.N) → _)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  calc
    _ = ∫ y, C (pair (read y)) ∂rawLaw (twoProbeRow D ζ) G.level G.tree := by
      rw [hζ]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        simp only [rawProtectedTest, ite_true, overlaps, C, pair, read, centeredPairClip]
    _ = ∫ σ, C (pair σ) ∂sourcePhysicalSpinsLaw D G 1 :=
      (integral_map hRead.aemeasurable (hC.comp hPair).aestronglyMeasurable).symm
    _ = ∫ z, C z ∂(sourcePhysicalSpinsLaw D G 1).map pair :=
      (integral_map hPair.aemeasurable hC.aestronglyMeasurable).symm
    _ = ∫ z, C z ∂(replicaLaw D q).map Prod.snd := by rw [law]
    _ = 0 := by
      unfold C centeredPairClip
      rw [integral_sub Integrable.of_finite (integrable_const _), integral_const,
        probReal_univ, one_smul, ← clipMean_eq_replicaLawV5, sub_self]

theorem protectedPacketFullCovariance_eq_physicalV5 {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {H : HistoryTree 4} (X : ConnectedSummand H) (q : Level)
    (distinct : X.original 2 ≠ X.original 3)
    (meet : pairMeet X.history.original (X.original 2, X.original 3) = q) :
    restCovarianceAt X.history
      (fun σ => rawProtectedTest D q true (σ (X.original 2)) (σ (X.original 3)))
      (appendRestMoment X true) 1 =
      physicalSourceMoment D X 2 3 (protectedValue q X) := by
  unfold restCovarianceAt
  rw [fullProtectedMean_zeroV5 domain X.history.original _ _ distinct q meet, zero_mul, sub_zero]
  exact protectedPacketFullMomentV5_eq_physical domain X q

theorem protectedPacketFullQuadratic_eq_physicalV5 {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (meets : SameOriginalTerminalStatement) {p q : Level} (packet : protectedAppendsChoice D p q) :
    connectedQuadraticWith D true packet.val 0 1 (fun X => restCovarianceAt X.history
      (fun σ => rawProtectedTest D q true (σ (X.original 2)) (σ (X.original 3)))
      (appendRestMoment X true) 1) =
      protectedQuadraticWith D q packet.val := by
  let A := packet.val
  have hbase : pairMeet A.base.original (2, 3) = q := by
    have he : IsProtectedOriginal p q A.base.original := packet.property.1
    obtain ⟨_, he⟩ := he
    rw [he]
    rfl
  have hkeep {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (i j : Fin k) :
      pairMeet H.original (i,j) = pairMeet B.after.original (B.keep.spin i, B.keep.spin j) :=
    addressedGraft_meets B meets i j
  unfold protectedQuadraticWith connectedQuadraticWith
  congr 1
  apply congrArg A.integral
  funext u v
  let U := u.apply A.first
  let V := v.apply (A.second u)
  let X := A.summand u v
  have distinct : X.original 2 ≠ X.original 3 := fun h => by
    have he : (2 : Fin 4) = 3 := U.keep.spin_injective (V.keep.spin_injective h)
    exact (by decide : (2 : Fin 4) ≠ 3) he
  have meet : pairMeet X.history.original (X.original 2, X.original 3) = q :=
    ((hkeep U 2 3).trans (hkeep V (U.keep.spin 2) (U.keep.spin 3))).symm.trans hbase
  change scalarSourceCumulant D X 0 1 * _ = scalarSourceCumulant D X 0 1 * _
  exact congrArg (scalarSourceCumulant D X 0 1 * ·)
    (protectedPacketFullCovariance_eq_physicalV5 domain X q distinct meet)

end SKUpper
