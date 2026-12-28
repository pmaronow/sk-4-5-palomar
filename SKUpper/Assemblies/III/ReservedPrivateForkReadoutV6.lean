module
public import SKUpper.Assemblies.III.OriginalThermalSquaresV6
public import SKUpper.Assemblies.III.ReservedPrivateForkPrice
public import SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.Assemblies.III.OriginalThermalSquaresV6
import all SKUpper.Native.PhysicalSummandForkMarginals

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped BigOperators

namespace SKUpper
private theorem pairWeights_sum {S : Type} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (ν : Measure S) [IsProbabilityMeasure ν] :
    (∑ st : S × S, ν.real {st.1} * ν.real {st.2}) = 1 := by
  have h : (∑ s, ν.real {s}) = 1 := by
    rw [sum_measureReal_singleton]
    simp
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, h, mul_one]
  exact h

private def nativeEntrance (D : Trial) (q : Level) (z : Sample D) :
    Couplings D.N × (Fin D.N → ℝ) :=
  (z.1.1.1, WithLp.ofLp (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
    (q : ℝ).toNNReal z.1))

private theorem enteringSelf_native (D : Trial) (q : Level) (z : Sample D) :
    enteringSelf D q (nativeEntrance D q z).1 (nativeEntrance D q z).2 = selfOverlap D q z := by
  unfold enteringSelf selfOverlap vectorSelfOverlap vectorMeasureSpinMean nativeEntrance
  rw [EuclideanSpace.real_norm_sq_eq, vectorMeasureGradient_diagonal_shift D.profile.val D.β
    (oldTime D) (oldTimeBound D) q z.1.1]

private theorem enteringClip_native (D : Trial) (q : Level) (z : Sample D) :
    enteringClip D q (nativeEntrance D q z).1 (nativeEntrance D q z).2 = projectedClip D q z := by
  let ν := cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q
    (z.1.1, vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal z.1)
  have hν :
      cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q
        (((nativeEntrance D q z).1, 0), WithLp.toLp 2 (nativeEntrance D q z).2) = ν :=
    (cavityVectorEndpointSpinKernel_removeDiagonal D.profile.val D.β (oldTime D)
      (oldTimeBound D) q z.1.1 _).symm
  let w := fun v : Configuration D.N × Configuration D.N => ν.real {v.1} * ν.real {v.2}
  let f := fun v : Configuration D.N × Configuration D.N =>
    clip (endpointWidth D.N) (overlap D.N v.1 v.2 - expectedSelfOverlap D q)
  unfold enteringClip projectedClip
  dsimp only
  rw [hν]
  change (∑ s, ∑ t, w (s,t) * (f (s,t) - clipMean D q)) =
    (∑ s, ∑ t, w (s,t) * f (s,t)) - clipMean D q
  rw [← Fintype.sum_prod_type (fun v => w v * (f v - clipMean D q)),
    ← Fintype.sum_prod_type (fun v => w v * f v)]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change (∑ v, w v * f v) - (∑ v, w v) * clipMean D q = _
  rw [pairWeights_sum ν, one_mul]

private theorem measurable_enteringClip (D : Trial) (q : Level) :
    Measurable (fun z : Couplings D.N × (Fin D.N → ℝ) => enteringClip D q z.1 z.2) := by
  let κ := cavityVectorEndpointSpinKernel (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q
  let d := fun z : Couplings D.N × (Fin D.N → ℝ) => ((z.1,(0 : ℝ)),WithLp.toLp 2 z.2)
  have hd : Measurable d := (measurable_fst.prodMk measurable_const).prodMk
    ((WithLp.measurable_toLp 2 _).comp measurable_snd)
  have hw (σ : Configuration D.N) : Measurable (fun z => (κ (d z)).real {σ}) :=
    ((κ.measurable_coe (measurableSet_singleton σ)).comp hd).ennreal_toReal
  change Measurable (fun z => ∑ σ, ∑ τ, (κ (d z)).real {σ} * (κ (d z)).real {τ} *
    centeredPairClip D q σ τ)
  exact Finset.measurable_sum _ fun σ _ => Finset.measurable_sum _ fun τ _ =>
    ((hw σ).mul (hw τ)).mul_const _

theorem privateForkCappedSquare_eqV6 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (hρ : 0 < D.ρ) {H : HistoryTree 4}
    (X : ConnectedSummand H) (q : Level) (a : ℝ)
    (hne : X.original 2 ≠ X.original 3)
    (meet : pairMeet X.history.original (X.original 2, X.original 3) = q) :
    (∫ y, ((2 * |enteringSelf D q y.1 (y.2.2 0) - expectedSelfOverlap D q| + a) *
      physicalProtectedPart (D := D) q X y .privateResidual)^2 ∂physicalSummandLaw D X 2 3) =
    ∫ z, ((2 * |centeredSelf D q z.1| + a) * clipResidual D q z.1 z.2.1 z.2.2)^2
      ∂replicaLaw D q := by
  let Ω := ObservedTreeSample D.N X.arity 3
  let read : Ω → RowEntrance D.N × (Configuration D.N × Configuration D.N) :=
    fun y => ((y.1, y.2.2 0), y.2.1 (X.original 2), y.2.1 (X.original 3))
  have hread : Measurable read :=
    (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd.snd)).prodMk
      (((measurable_pi_apply (X.original 2)).comp measurable_snd.fst).prodMk
        ((measurable_pi_apply (X.original 3)).comp measurable_snd.fst))
  let F : RowEntrance D.N × (Configuration D.N × Configuration D.N) → ℝ :=
    fun z => ((2 * |enteringSelf D q z.1.1 z.1.2 - expectedSelfOverlap D q| + a) *
      (centeredPairClip D q z.2.1 z.2.2 - enteringClip D q z.1.1 z.1.2))^2
  have hF : Measurable F := by
    have hx := ((measurable_enteringSelf_uncurry D q).comp
      (measurable_fst : Measurable (Prod.fst :
        RowEntrance D.N × (Configuration D.N × Configuration D.N) → RowEntrance D.N))).sub_const
          (expectedSelfOverlap D q)
    have hclip : Measurable (fun z : Configuration D.N × Configuration D.N =>
      centeredPairClip D q z.1 z.2) := measurable_of_finite _
    have hc := (hclip.comp (measurable_snd : Measurable (Prod.snd :
      RowEntrance D.N × (Configuration D.N × Configuration D.N) →
        Configuration D.N × Configuration D.N))).sub
      ((measurable_enteringClip D q).comp measurable_fst)
    exact (((hx.abs.const_mul 2).add_const a).mul hc).pow_const 2
  let readRep : Sample D × (Configuration D.N × Configuration D.N) →
      RowEntrance D.N × (Configuration D.N × Configuration D.N) :=
    fun y => (physicalLawForkEntrance D q y.1, y.2)
  have hRep : Measurable readRep :=
    ((measurable_physicalLawForkEntrance D q).comp measurable_fst).prodMk measurable_snd
  have hm := physicalSummand_map_thermalForkV6 dom hρ X 2 3 0 hne
  change (physicalSummandLaw D X 2 3).map read =
    physicalNativeForkState D (pairMeet X.history.original (X.original 2, X.original 3)) ⊗ₘ
      (physicalNativeForkArm D (pairMeet X.history.original (X.original 2, X.original 3)) ×ₖ
        physicalNativeForkArm D (pairMeet X.history.original (X.original 2, X.original 3))) at hm
  rw [meet] at hm
  calc
    _ = ∫ y, F y ∂(physicalSummandLaw D X 2 3).map read :=
      (integral_map hread.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ y, F y ∂(replicaLaw D q).map readRep := by
      rw [hm, show (replicaLaw D q).map readRep =
        physicalNativeForkState D q ⊗ₘ (physicalNativeForkArm D q ×ₖ physicalNativeForkArm D q) from
          replicaLaw_map_thermalForkV6 D q]
    _ = _ := by
      rw [integral_map hRep.aemeasurable hF.aestronglyMeasurable]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        change ((2 * |enteringSelf D q (nativeEntrance D q y.1).1 (nativeEntrance D q y.1).2 -
            expectedSelfOverlap D q| + a) *
          (centeredPairClip D q y.2.1 y.2.2 -
            enteringClip D q (nativeEntrance D q y.1).1 (nativeEntrance D q y.1).2))^2 = _
        rw [enteringSelf_native, enteringClip_native]
        rfl

def PrivateForkPrefixPairOnV6 {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H)
    (p q : Level) (later : Fin 3) : Prop :=
  (physicalSummandLaw D X 2 3).map (fun y => (y.1, y.2.2 later, y.2.2 0)) =
    (physicalLaw D).map (fun y =>
      ((physicalLawForkEntrance D p y).1, (physicalLawForkEntrance D p y).2,
        (physicalLawForkEntrance D q y).2))

theorem privateForkOverflow_eqV6 {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H)
    (p q : Level) (a : ℝ) (later : Fin 3)
    (joint : PrivateForkPrefixPairOnV6 (D := D) X p q later) :
    (∫ y, (max 0 (|enteringSelf D p y.1 (y.2.2 later) - expectedSelfOverlap D p| -
      2 * |enteringSelf D q y.1 (y.2.2 0) - expectedSelfOverlap D q| - a))^2
      ∂physicalSummandLaw D X 2 3) = reservedOverflowAt D a (p,q) := by
  let E := Couplings D.N × (Fin D.N → ℝ) × (Fin D.N → ℝ)
  let F : E → ℝ := fun z => (max 0 (|enteringSelf D p z.1 z.2.1 - expectedSelfOverlap D p| -
    2 * |enteringSelf D q z.1 z.2.2 - expectedSelfOverlap D q| - a))^2
  have hp := (measurable_enteringSelf_uncurry D p).comp
    ((measurable_fst : Measurable (Prod.fst : E → Couplings D.N)).prodMk measurable_snd.fst)
  have hq := (measurable_enteringSelf_uncurry D q).comp
    ((measurable_fst : Measurable (Prod.fst : E → Couplings D.N)).prodMk measurable_snd.snd)
  have hF : Measurable F := (measurable_const.max
    ((((hp.sub_const _).abs).sub ((hq.sub_const _).abs.const_mul 2)).sub_const a)).pow_const 2
  let read : ObservedTreeSample D.N X.arity 3 → E := fun y => (y.1, y.2.2 later, y.2.2 0)
  have hm : Measurable read := measurable_fst.prodMk
    ((((measurable_pi_apply later).comp measurable_snd.snd)).prodMk
      ((measurable_pi_apply 0).comp measurable_snd.snd))
  let R : Sample D → E := fun y =>
    ((physicalLawForkEntrance D p y).1, (physicalLawForkEntrance D p y).2,
      (physicalLawForkEntrance D q y).2)
  have hR : Measurable R := (measurable_physicalLawForkEntrance D p).fst.prodMk
    ((measurable_physicalLawForkEntrance D p).snd.prodMk
      (measurable_physicalLawForkEntrance D q).snd)
  calc
    _ = ∫ y, F y ∂(physicalSummandLaw D X 2 3).map read :=
      (integral_map hm.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ y, F y ∂(physicalLaw D).map R :=
      congrArg (fun μ => ∫ y, F y ∂μ) joint
    _ = _ := by
      rw [integral_map hR.aemeasurable hF.aestronglyMeasurable]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        dsimp only [F, R, reservedOverflowAt]
        have he : (physicalLawForkEntrance D p y).1 = (physicalLawForkEntrance D q y).1 := rfl
        conv_lhs => rw [he]
        change (max 0 (|enteringSelf D p (nativeEntrance D p y).1 (nativeEntrance D p y).2 -
            expectedSelfOverlap D p| - 2 * |enteringSelf D q (nativeEntrance D q y).1
              (nativeEntrance D q y).2 - expectedSelfOverlap D q| - a))^2 = _
        rw [enteringSelf_native, enteringSelf_native]
        rfl

end SKUpper
