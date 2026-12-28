module
public import ShortThermalForkOverlap
public import ShortThermalForestProduct

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open SKSharp.Heat.CompactShape

namespace SKSharp.Thermal
noncomputable section

abbrev StarName := Fin 5 × Bool

def pairedArmShape (k : Fin 5) : Option Level → CompactShape StarName
  | none => .leaf ({(k,false),(k,true)} : Multiset StarName)
  | some _ => .fork (.cons (.leaf ({(k,false)} : Multiset StarName))
      (.cons (.leaf ({(k,true)} : Multiset StarName)) .nil))

def pairedArmClocks (k : Fin 5) : (U : Option Level) → clocks (pairedArmShape k U)
  | none => ()
  | some u => (u,((),((),())))

def pairedArmRead {n : ℕ} (k : Fin 5) : (U : Option Level) →
    Outcome (Configuration n) (pairedArmShape k U) → Configuration n × Configuration n
  | none, σ => (σ,σ)
  | some _, σ => (σ.1,σ.2.1)

theorem pairedArmRead_measurable {n : ℕ} (k : Fin 5) (U : Option Level) :
    Measurable (pairedArmRead (n := n) k U) := by
  cases U
  · exact measurable_id.prodMk measurable_id
  · exact measurable_fst.prodMk measurable_snd.fst

set_option backward.isDefEq.respectTransparency false in
theorem pairedArmKernel_map (D : Trial) (ht : 0 < D.ρ) (q : Level) (k : Fin 5) (U : Option Level) :
    (kernel (trialCompleted D ht) D.profile.val q
      (pairedArmShape k U) (pairedArmClocks k U)).map (pairedArmRead k U) = nativeArm D ht q U := by
  cases U with
  | none => rfl
  | some u =>
    let K := nativeTerminal D ht u
    let T := nativeAdvance D ht q u
    let E := Kernel.const (AnisotropicObservationState D.N) (Measure.dirac ())
    change (((K ×ₖ (K ×ₖ E)) ∘ₖ T).map (Prod.map id Prod.fst)) = (K ×ₖ K) ∘ₖ T
    rw [Kernel.map_comp, ← Kernel.map_prod_map _ _ measurable_id measurable_fst, Kernel.map_id,
      ← Kernel.fst_eq, Kernel.fst_prod]

def starShape (U : Fin 5 → Option Level) : CompactShape StarName :=
  .fork (indexedForestShape (fun k => pairedArmShape k (U k)))

def starClocks (q : Level) (U : Fin 5 → Option Level) : clocks (starShape U) :=
  (q,indexedForestClocks (fun k => pairedArmShape k (U k)) (fun k => pairedArmClocks k (U k)))

def starRead {n : ℕ} (U : Fin 5 → Option Level) (σ : Outcome (Configuration n) (starShape U)) :
    Fin 5 → Configuration n × Configuration n :=
  readForestIndices (fun k => pairedArmShape k (U k)) (fun k => pairedArmRead k (U k)) σ

theorem starRead_measurable {n : ℕ} (U : Fin 5 → Option Level) :
    Measurable (starRead (n := n) U) :=
  readForestIndices_measurable _ _ (fun k => pairedArmRead_measurable k (U k))

abbrev starKernel (D : Trial) (ht : 0 < D.ρ) (q : Level) (U : Fin 5 → Option Level) :=
  let _ : ∀ k : Fin 5, IsMarkovKernel (nativeArm D ht q (U k)) := fun k => nativeArm_markov D ht q (U k)
  finitePiKernel (fun k => nativeArm D ht q (U k))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem starSpinLaw_map (D : Trial) (ht : 0 < D.ρ) (q : Level) (U : Fin 5 → Option Level) :
    (spinLaw (trialCompleted D ht) D.profile.val D.s (starShape U) (starClocks q U)).map (starRead U) =
      starKernel D ht q U ∘ₘ (anisotropicObservationTransition (trialCompleted D ht) D.profile.val 0 q ∘ₘ
        anisotropicObservationInitialLaw (trialCompleted D ht) D.profile.val D.s) := by
  let S := trialCompleted D ht
  let μ := D.profile.val
  let F := indexedForestShape (fun k => pairedArmShape k (U k))
  let v := indexedForestClocks (fun k => pairedArmShape k (U k)) (fun k => pairedArmClocks k (U k))
  let K := forestKernel S μ q F v
  let T := anisotropicObservationTransition S μ 0 q
  let P := anisotropicObservationInitialLaw S μ D.s
  let H : ForestOutcome (Configuration D.N) F → _ := readForestIndices
    (fun k => pairedArmShape k (U k)) (fun k => pairedArmRead k (U k))
  have hH : Measurable H := readForestIndices_measurable _ _ (fun k => pairedArmRead_measurable k (U k))
  change (((K ∘ₖ T) ∘ₘ P).map H) = starKernel D ht q U ∘ₘ T ∘ₘ P
  rw [← Measure.comp_assoc, Measure.map_comp _ _ hH]
  congr 1
  ext1 z
  rw [Kernel.map_apply _ hH, finitePiKernel_apply]
  have h := indexedForest_map S μ q (fun k => pairedArmShape k (U k)) (fun k => pairedArmClocks k (U k))
    (fun k => pairedArmRead k (U k)) (fun k => pairedArmRead_measurable k (U k)) z
  change (K z).map H = _ at h
  refine h.trans (congrArg Measure.pi (funext fun k => ?_))
  rw [← Kernel.map_apply _ (pairedArmRead_measurable k (U k)), pairedArmKernel_map]

theorem armCovariance_aestronglyMeasurable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (q : Level) (U : Option Level) (hU : ∀ u ∈ U, q ≤ u) (i j : Fin D.N) :
    AEStronglyMeasurable (fun z : Sample D => armCovariance D q U z i j) (physicalLaw D) := by
  have hCov : AEStronglyMeasurable (fun z : Sample D => spinCovariance D q z.1 i j) (physicalLaw D) :=
    (((measurable_vectorMeasureSpinCovariance_entry D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q i j).comp measurable_fst).aestronglyMeasurable).congr
        ((covariance_ae_eq_native D hN ht q).mono fun z hz => congrFun (congrFun hz.symm i) j)
  cases U with
  | none => exact hCov.sub aestronglyMeasurable_const
  | some u =>
    exact hCov.sub (((stronglyMeasurable_condExp (m := brownianPast D q) (μ := physicalLaw D)
      (f := fun z => spinCovariance D u z.1 i j)).mono (vectorSpinPast_le _ _)).aestronglyMeasurable.congr
      (futureCovariance_condExp D hN ht (hU u rfl) i j))

def starPhysicalResponse (D : Trial) (q : Level) (U : Fin 5 → Option Level) (a b : Fin 5) :
    (Sample D → ℝ) :=
  fun z => forkMatrixResponse a b (fun i => meanComponent D q i z)
    (fun k => Matrix.of (armCovariance D q (U k) z))

theorem starPhysicalResponse_aestronglyMeasurable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (q : Level) (U : Fin 5 → Option Level) (hU : ∀ k, ∀ u ∈ U k, q ≤ u) (a b : Fin 5) :
    AEStronglyMeasurable (starPhysicalResponse D q U a b) (physicalLaw D) := by
  have hEntry (k : Fin 5) (i j : Fin D.N) :
      AEStronglyMeasurable (fun z : Sample D => chosenEntry a b k
        (fun u => Matrix.of (armCovariance D q (U u) z)) i j) (physicalLaw D) := by
    by_cases h : k=a ∨ k=b
    · simpa only [chosenEntry,h,ite_true,Matrix.of_apply] using
        armCovariance_aestronglyMeasurable D hN ht q (U k) (hU k) i j
    · simp only [chosenEntry,h,ite_false]
      exact aestronglyMeasurable_const
  unfold starPhysicalResponse forkMatrixResponse
  apply AEStronglyMeasurable.const_mul
  apply Finset.aestronglyMeasurable_fun_sum
  intro i _
  apply Finset.aestronglyMeasurable_fun_sum
  intro j _
  exact ((((meanComponent_measurable D q i).mul (meanComponent_measurable D q j)).aestronglyMeasurable).add
    (hEntry 2 i j)).mul ((hEntry 0 i j).sub (hEntry 3 i j))

set_option maxHeartbeats 900000 in
theorem star_sharedLeaf_payoff (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (q : Level) (U : Fin 5 → Option Level) (hU : ∀ k, ∀ u ∈ U k, q ≤ u) (a b : Fin 5) (hab : a ≠ b) :
    (∫ σ, forkOverlapTest a b (expectedSelfOverlap D q) (starRead U σ) ∂
      spinLaw (trialCompleted D ht) D.profile.val D.s (starShape U) (starClocks q U)) =
      ∫ z, starPhysicalResponse D q U a b z ∂physicalLaw D := by
  let S := trialCompleted D ht
  let μ := D.profile.val
  let K := starKernel D ht q U
  let T := anisotropicObservationTransition S μ 0 q
  let P := anisotropicObservationInitialLaw S μ D.s
  let f := forkOverlapTest (n := D.N) a b (expectedSelfOverlap D q)
  have hf : Measurable f := measurable_of_finite f
  rw [← integral_map (starRead_measurable U).aemeasurable hf.aestronglyMeasurable, starSpinLaw_map]
  change (∫ σ, f σ ∂K ∘ₘ T ∘ₘ P) = _
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp Integrable.of_finite, Kernel.const_apply,
    ← anisotropicNativeObservation_law, ← trialState_map D ht q]
  have hm : Measurable (fun z => ∫ σ, f σ ∂K z) := (hf.stronglyMeasurable.integral_kernel).measurable
  rw [integral_map (trialState_measurable D ht q).aemeasurable hm.aestronglyMeasurable]
  calc
    _ = ∫ z, starPhysicalResponse D q U a b (standardSKMarkedCompression z) ∂trialNativeLaw D ht := by
      apply integral_congr_ae
      filter_upwards [forkNative_overlapResponse_ae D hN ht q U hU a b hab] with z hz
      exact hz
    _ = _ := by
      have hM : AEStronglyMeasurable (starPhysicalResponse D q U a b)
          ((trialNativeLaw D ht).map standardSKMarkedCompression) := by
        rw [trialNativeLaw_compression D ht]
        exact starPhysicalResponse_aestronglyMeasurable D hN ht q U hU a b
      rw [← integral_map measurable_standardSKMarkedCompression.aemeasurable
        hM, trialNativeLaw_compression D ht]

end
end SKSharp.Thermal
