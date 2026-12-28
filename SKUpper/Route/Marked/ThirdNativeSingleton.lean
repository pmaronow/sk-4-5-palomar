module
public import SKUpper.Route.SplitIndependentRankKernel
public import SKUpper.Assemblies.III.PairedProtectedClipCenterV5
public import QuantitativePaper.VectorConditionalReplicaMoments
public import QuantitativePaper.VectorMeanOverlapNorm
import all SKUpper.Assemblies.III.PositiveTreeComparisonV2
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped BigOperators
namespace SKUpper.Route.MarkedHeat.ThirdNative

private theorem sourceDomain_time_pos {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (domain : sourceTestDomain D K trial) : 0 < D.ρ := by
  have htrial := domain.2.2.2.2
  have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  cases trial with
  | ordinary => exact htrial.2.1
  | hard =>
    exact (show 0 < hardStart D.N from pow_pos (Real.rpow_pos_of_pos hN _) _).trans_le htrial.2.1.1
  | middle =>
    exact (show 0 < middleStart D.N K.cutoff from
      mul_pos K.positive.2.1 (Real.rpow_pos_of_pos hN _)).trans_le htrial.2.1.1

theorem replica_overlap_mean (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    (∫ z, overlap D.N z.1 z.2 ∂(replicaLaw D q).map Prod.snd) = expectedSelfOverlap D q := by
  let μ := physicalLaw D
  let κ := vectorConditionalTerminalSpinKernel (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  let _ : IsProbabilityMeasure μ := vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsMarkovKernel κ := vectorConditionalTerminalSpinKernel_markov D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  let f := fun z : Configuration D.N × Configuration D.N => overlap D.N z.1 z.2
  have hi : Integrable (f ∘ Prod.snd) (μ ⊗ₘ (κ ×ₖ κ)) :=
    (Integrable.of_finite : Integrable f ((μ ⊗ₘ (κ ×ₖ κ)).map Prod.snd)).comp_measurable measurable_snd
  let ht : oldTime D < 1 := sub_lt_self _ hρ
  have moments := ae_all_iff.2 (fun i : Fin D.N => vectorConditionalTerminalSpinKernel_first_moment
    D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' ht q i)
  let normSq := fun ω => ‖vectorMeasureSpinMean (n := D.N) D.profile.val D.β (oldTime D)
    (oldTimeBound D) q ω‖^2
  let P := vectorMeasureDisorderTilt (n := D.N) D.profile.val D.β (oldTime D) D.s
  have hSq : Integrable normSq P := integrable_vectorMeasureSpinMean_norm_sq _ _ _ _ _ _
  change (∫ z, f z ∂(μ ⊗ₘ (κ ×ₖ κ)).map Prod.snd) = _
  rw [integral_map measurable_snd.aemeasurable (measurable_of_finite f).aestronglyMeasurable]
  change (∫ z, (f ∘ Prod.snd) z ∂(μ ⊗ₘ (κ ×ₖ κ))) = _
  rw [Measure.integral_compProd hi]
  calc
    _ = ∫ z : Sample D, (1/(D.N:ℝ))*normSq z.1 ∂μ := by
      apply integral_congr_ae
      filter_upwards [moments] with z hz
      change (∫ y, overlap D.N y.1 y.2 ∂(κ ×ₖ κ) z) = _
      rw [Kernel.prod_apply,integral_overlap_spin_product]
      simp only [normSq,EuclideanSpace.real_norm_sq_eq]
      congr 1
      exact Finset.sum_congr rfl fun i _ => congrArg (fun x : ℝ => x^2) (hz i)
    _ = (1/(D.N:ℝ)) * ∫ ω, normSq ω ∂P := by
      rw [integral_const_mul]
      congr 1
      have hm := measurePreserving_vectorMeasureSpinPathLaw_fst (n := D.N) D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D)
      change (∫ z : Sample D, normSq z.1 ∂μ) = ∫ ω, normSq ω ∂P
      have map : μ.map Prod.fst = P := hm.map_eq
      rw [← map]
      exact (integral_map measurable_fst.aemeasurable (map.symm ▸ hSq.aestronglyMeasurable)).symm
    _ = _ := by
      have h := integral_vectorMeasureSpinMean_norm_sq_eq_overlap D.positiveSize D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D) q
      change (∫ ω, normSq ω ∂P) = (D.N:ℝ)*expectedSelfOverlap D q at h
      rw [h]
      field_simp [Nat.cast_ne_zero.mpr D.positiveSize.ne']

theorem fullDefect_singleton_zero {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {k : ℕ} (G : OriginalTree k) (i j : Fin k)
    (distinct : i ≠ j) (q : Level) (meet : pairMeet G (i,j) = q) :
    originalTestValue D (sourceFace 0 1) G (fun σ => restoredDefect D true q (σ i) (σ j)) =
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
  let C := fun z : Configuration D.N × Configuration D.N => overlap D.N z.1 z.2 - expectedSelfOverlap D q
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
        simp only [restoredDefect, ite_true, overlaps, C, pair, read]
    _ = ∫ σ, C (pair σ) ∂sourcePhysicalSpinsLaw D G 1 :=
      (integral_map hRead.aemeasurable (hC.comp hPair).aestronglyMeasurable).symm
    _ = ∫ z, C z ∂(sourcePhysicalSpinsLaw D G 1).map pair :=
      (integral_map hPair.aemeasurable hC.aestronglyMeasurable).symm
    _ = ∫ z, C z ∂(replicaLaw D q).map Prod.snd := by rw [law]
    _ = 0 := by
      unfold C
      rw [integral_sub Integrable.of_finite (integrable_const _), integral_const,
        probReal_univ, one_smul, ← replica_overlap_mean D (sourceDomain_time_pos domain) q, sub_self]

theorem splitIndependent_endpoint_zero {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (H : HistoryTree 2) (color : Fin 2) :
    (splitIndependentRawTest D H color true).value 1 = 0 := by
  have h := fullDefect_singleton_zero dom H.original (0 : Fin 2) 1 (by decide) _ rfl
  change _ * originalTestValue D (sourceFace 0 1) H.original _ = 0
  exact mul_eq_zero_of_right _ h

end SKUpper.Route.MarkedHeat.ThirdNative
