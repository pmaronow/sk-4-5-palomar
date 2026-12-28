module
public import SKUpper.Assemblies.VI.ReservedClassSevenEntranceV2
public import SKUpper.Assemblies.VI.ReservedClassSevenExhaustionV2
import QuantitativePaper.SpinPairMoments
import QuantitativeFollowup.VectorSelfOverlapMoments

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon FiniteTerminalGenealogy
open QuantitativePaper QuantitativeFollowup
open scoped BigOperators
namespace SKUpper

set_option maxHeartbeats 900000

theorem reservedEnteringSelf_measurable (D : Trial) (q : Level) :
    Measurable (fun p : Couplings D.N × (Fin D.N → ℝ) => enteringSelf D q p.1 p.2) := by
  let A := Couplings D.N × (Fin D.N → ℝ)
  let par : A → Level × VectorParameter D.N := fun p => (q, (p.1, 0), WithLp.toLp 2 p.2)
  have hPar : Continuous par :=
    continuous_const.prodMk ((continuous_fst.prodMk continuous_const).prodMk
      ((PiLp.continuous_toLp 2 (fun _ : Fin D.N => ℝ)).comp continuous_snd))
  let m : A → Field D.N := (fun z : Level × VectorParameter D.N =>
    vectorMeasureGradient D.profile.val D.β (oldTime D) z.1 z.2.1 z.2.2) ∘ par
  have hm : Continuous m := (continuous_vectorMeasureGradient D.profile.val D.β
    (oldTime D) (oldTimeBound D)).comp hPar
  have hCoord (j : Fin D.N) : Measurable (fun p : A => m p j) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin D.N => ℝ) j).comp hm).measurable)
  change Measurable (fun p : A => (∑ j : Fin D.N, (m p j)^2) / (D.N : ℝ))
  exact (Finset.measurable_sum _ (fun j _ => (hCoord j).pow_const 2)).div_const _

theorem reservedEnteringSelf_bounds (D : Trial) (q : Level) (g : Couplings D.N)
    (x : Fin D.N → ℝ) : 0 ≤ enteringSelf D q g x ∧ enteringSelf D q g x ≤ 1 := by
  let M := vectorMeasureGradient D.profile.val D.β (oldTime D) q (g,0) (WithLp.toLp 2 x)
  have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hNorm : ‖M‖ ≤ Real.sqrt (D.N : ℝ) :=
    norm_vectorMeasureGradient_le D.profile.val D.β (oldTime D) (oldTimeBound D) q _ _
  change 0 ≤ (∑ i, (M i)^2) / (D.N : ℝ) ∧ (∑ i, (M i)^2) / (D.N : ℝ) ≤ 1
  rw [← EuclideanSpace.real_norm_sq_eq M]
  exact ⟨div_nonneg (sq_nonneg _) hN.le, (div_le_one₀ hN).2
    ((pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans_eq (Real.sq_sqrt hN.le))⟩

private def reservedNativeEntrance (D : Trial) (q : Level) (z : VectorDisorderBrownianSample D.N) :=
  (z.1.1, WithLp.ofLp (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
    (q : ℝ).toNNReal z))

private theorem reservedNativeEntrance_measurable (D : Trial) (q : Level) :
    Measurable (reservedNativeEntrance D q) := by
  let p : VectorState D.N → Couplings D.N × (Fin D.N → ℝ) := fun z => (z.1.1, WithLp.ofLp z.2)
  let F := vectorMeasureJointState (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal
  change Measurable (p ∘ F)
  exact (measurable_fst.fst.prodMk ((WithLp.measurable_ofLp 2 _).comp measurable_snd)).comp
    (measurable_vectorMeasureJointState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal)

private theorem reservedNativeEntrance_map (D : Trial) (q : Level) :
    (physicalLaw D).map (reservedNativeEntrance D q ∘ Prod.fst) = physicalNativeForkState D q := by
  let E := reservedNativeEntrance D q
  have hE : Measurable E := reservedNativeEntrance_measurable D q
  have hq : (q : ℝ).toNNReal ≤ 1 := by
    simpa only [Real.toNNReal_one] using Real.toNNReal_mono q.property.2
  have hdiag : E ∘ vectorRemoveDiagonalSample = E := by
    funext y
    simp only [Function.comp_apply, E, reservedNativeEntrance, vectorMeasureState_diagonal_shift
      D.profile.val D.β (oldTime D) (oldTimeBound D) _ hq y]
    rfl
  change (physicalLaw D).map (E ∘ Prod.fst) = _
  rw [← Measure.map_map hE measurable_fst]
  have hfst : (physicalLaw D).map Prod.fst = vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s :=
    (measurePreserving_vectorMeasureSpinPathLaw_fst (n := D.N)
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).map_eq
  rw [hfst, ← hdiag, ← Measure.map_map hE measurable_vectorRemoveDiagonalSample,
    vectorMeasureDisorderTilt_removeDiagonal _ _ _ _ (oldTimeBound D)]
  let _ : IsProbabilityMeasure (vectorOffDiagonalOuterLaw (n := D.N)
      D.profile.val D.β (oldTime D) D.s) :=
    vectorOffDiagonalOuterLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  rw [← (Measure.map_id (μ := vectorBrownianMeasure D.N)),
    Measure.map_prod_map _ _ measurable_vectorOffDiagonalCompletion measurable_id,
    Measure.map_map hE (measurable_vectorOffDiagonalCompletion.prodMap measurable_id),
    physicalNativeForkState, physicalSourceRoot_eq_offDiagonal]
  rfl

private theorem reservedPhysicalEntrance_mean (D : Trial) (q : Level) :
    (∫ p, enteringSelf D q p.1 p.2 ∂physicalNativeForkState D q) = expectedSelfOverlap D q := by
  rw [← reservedNativeEntrance_map, integral_map
    ((reservedNativeEntrance_measurable D q).comp measurable_fst).aemeasurable
    (reservedEnteringSelf_measurable D q).aestronglyMeasurable]
  have hmean : (∫ y, selfOverlap D q y ∂physicalLaw D) = expectedSelfOverlap D q :=
    integral_vectorSelfOverlap_eq_mean D.positiveSize D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  refine Eq.trans ?_ hmean
  apply integral_congr_ae
  filter_upwards [] with y
  change enteringSelf D q (reservedNativeEntrance D q y.1).1 (reservedNativeEntrance D q y.1).2 =
    selfOverlap D q y
  simp only [enteringSelf, reservedNativeEntrance, selfOverlap, vectorSelfOverlap, vectorMeasureSpinMean,
    EuclideanSpace.real_norm_sq_eq, WithLp.toLp_ofLp]
  simp only [vectorMeasureGradient_diagonal_shift D.profile.val D.β (oldTime D) (oldTimeBound D) q y.1.1]

private theorem reservedReplica_overlap_mean (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    (∫ y : ForkSample D, overlap D.N y.2.1 y.2.2 ∂replicaLaw D q) = expectedSelfOverlap D q := by
  let J := physicalLaw D
  let K := terminalKernel D q
  let _ : IsProbabilityMeasure J := vectorMeasureSpinPathLaw_probability ..
  let _ : IsMarkovKernel K := vectorConditionalTerminalSpinKernel_markov ..
  let _ : IsProbabilityMeasure (J ⊗ₘ (K ×ₖ K)) := vectorConditionalReplicaLaw_probability ..
  have hMeas : Measurable (fun y : ForkSample D => overlap D.N y.2.1 y.2.2) :=
    (measurable_of_finite (fun p : Configuration D.N × Configuration D.N => overlap D.N p.1 p.2)).comp measurable_snd
  have hInt : Integrable (fun y : ForkSample D => overlap D.N y.2.1 y.2.2) (J ⊗ₘ (K ×ₖ K)) :=
    Integrable.of_bound hMeas.aestronglyMeasurable 1 (.of_forall fun y => abs_vectorOverlap_le_one D.positiveSize _ _)
  change (∫ y : ForkSample D, overlap D.N y.2.1 y.2.2 ∂(J ⊗ₘ (K ×ₖ K))) = _
  rw [Measure.integral_compProd hInt]
  have hmean : (∫ y, selfOverlap D q y ∂J) = expectedSelfOverlap D q :=
    integral_vectorSelfOverlap_eq_mean D.positiveSize D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  refine Eq.trans ?_ hmean
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hFirst : ∀ᵐ y ∂J, ∀ i : Fin D.N,
      (∫ σ, Paper.spinSign (σ i) ∂K y) = spinMean D q y.1 i :=
    ae_all_iff.mpr fun i => vectorConditionalTerminalSpinKernel_first_moment D.profile.val
      D.β (oldTime D) D.s D.positiveBeta.ne' ht q i
  apply integral_congr_ae
  filter_upwards [hFirst] with z hz
  rw [Kernel.prod_apply, integral_overlap_spin_product]
  simp_rw [hz]
  simp only [selfOverlap, vectorSelfOverlap, EuclideanSpace.real_norm_sq_eq, spinMean]
  ring

private theorem reservedObserved_spinMap (D : Trial) {k l : ℕ} (G : OriginalTree k)
    (path : Fin l → Fin k) (marks : Fin l → Level) :
    (observedTreeLaw (physicalRow D) G path marks).map (fun y => y.2.1) = physicalSpinsLaw D G := by
  let R := physicalRow D
  let observe : Couplings D.N × Records (VectorBrownianSample D.N) (Configuration D.N) G.tree →
      ObservedTreeSample D.N k l := fun z => (z.1, (fun i => spinAt (G.labels i) z.2),
        fun h => fieldAlong R G.level G.tree (G.labels (path h)) 0 z.2 (marks h))
  have hObserve : Measurable observe := measurable_fst.prodMk ((Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd).prodMk
    (Measurable.of_eval fun h => (measurable_fieldAlong R G.level G.tree (G.labels (path h)) (marks h)).comp
      (measurable_const.prodMk measurable_snd)))
  change ((rawLaw R G.level G.tree).map observe).map (fun y => y.2.1) = _
  rw [Measure.map_map measurable_snd.fst hObserve]
  rfl

theorem reservedObservedPair_meansV2 (row : RowKernelStatement) (semigroup : RowSemigroupStatement)
    (fork : PhysicalSourceNativeForkV3Statement) (pair : PhysicalSourceTreePairV3Statement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    {k l : ℕ} (G : OriginalTree k) (path : Fin l → Fin k) (marks : Fin l → Level) (slot : Fin l)
    (i j : Fin k) (hij : i ≠ j) (hmark : marks slot = pairMeet G (i,j)) :
    let P := observedTreeLaw (physicalRow D) G path marks
    (∫ y, enteringSelf D (marks slot) y.1 (y.2.2 slot) ∂P) = expectedSelfOverlap D (marks slot) ∧
    (∫ y, overlap D.N (y.2.1 i) (y.2.1 j) ∂P) = expectedSelfOverlap D (marks slot) := by
  intro P
  obtain ⟨P₀, _, hLevel, _⟩ := exists_observationPairPruning (E := VectorBrownianSample D.N)
    (S := Configuration D.N) G.tree (G.labels i) (G.labels j) (fun h => hij (G.labels.injective h))
  have hScheduled : marks slot = G.level P₀.splitLevel := by simp only [hmark, pairMeet, meetLevel, hLevel]
  have hEntrance : P.map (fun y => (y.1,y.2.2 slot)) = physicalSourceForkState D (marks slot) :=
    reservedObservedTree_scheduleEntranceV2 D row semigroup G path marks slot P₀.splitLevel
      P₀.splitLevel_le hScheduled
  have hObs : Measurable (fun y : ObservedTreeSample D.N k l => (y.1,y.2.2 slot)) :=
    measurable_fst.prodMk ((measurable_pi_apply slot).comp measurable_snd.snd)
  obtain ⟨hState, hArm⟩ := fork D K tag domain (marks slot)
  constructor
  · let f := fun p : Couplings D.N × (Fin D.N → ℝ) => enteringSelf D (marks slot) p.1 p.2
    have hf : Measurable f := reservedEnteringSelf_measurable D (marks slot)
    have h : (∫ p, f p ∂(P.map (fun y => (y.1,y.2.2 slot)))) =
        (∫ y, f (y.1,y.2.2 slot) ∂P) := integral_map hObs.aemeasurable hf.aestronglyMeasurable
    rw [hEntrance, hState] at h
    exact h.symm.trans (reservedPhysicalEntrance_mean D (marks slot))
  · let pick := fun s : Fin k → Configuration D.N => (s i, s j)
    have hpick : Measurable pick := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have hlaw : (P.map (fun y => pick y.2.1)) = (replicaLaw D (marks slot)).map Prod.snd := by
      change P.map (pick ∘ fun y => y.2.1) = _
      rw [← Measure.map_map hpick measurable_snd.fst]
      have hSpin : P.map (fun y => y.2.1) = physicalSpinsLaw D G := reservedObserved_spinMap D G path marks
      rw [hSpin]
      have hPair := pair D K tag domain k G i j hij
      change (physicalSpinsLaw D G).map pick = physicalSourceForkPair D (pairMeet G (i,j)) at hPair
      rw [hPair, ← hmark, physicalSourceForkPair, hState, replicaLaw_pair_eq_nativeFork]
      simp_rw [hArm]
    let f := fun p : Configuration D.N × Configuration D.N => overlap D.N p.1 p.2
    have hMeas : Measurable f := measurable_of_finite _
    have hPickObs : Measurable (fun y : ObservedTreeSample D.N k l => pick y.2.1) :=
      hpick.comp measurable_snd.fst
    have h1 := integral_map (μ := P) hPickObs.aemeasurable hMeas.aestronglyMeasurable
    have h2 := integral_map (μ := replicaLaw D (marks slot)) measurable_snd.aemeasurable hMeas.aestronglyMeasurable
    rw [hlaw, h2] at h1
    exact h1.symm.trans (reservedReplica_overlap_mean D hρ (marks slot))

end SKUpper
