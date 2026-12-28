module
public import SKUpper.Route.TwoSpinePhysicalCoupling
import all SKUpper.Route.TwoSpinePhysicalCoupling
import all SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Topology.UniformSpace.CompactConvergence

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped NNReal ENNReal Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace SKUpper.Route
open Marked

private abbrev ObservedPair (D : Trial) := ObservedPrefixState D.N × ObservedPrefixState D.N

private def physicalContinuousLaw (D : Trial) : Measure (ContinuousSample D) :=
  (physicalLaw D).map (continuousSample D)

private def continuousObservation (D : Trial) : ContinuousSample D → ObservedPrefixState D.N :=
  physicalObservedPath D ∘ readContinuousSample D

private theorem measurable_continuousObservation (D : Trial) : Measurable (continuousObservation D) :=
  (measurable_physicalObservedPath D).comp (measurable_readContinuousSample D)

private instance physicalContinuousLaw_probability (D : Trial) :
    IsProbabilityMeasure (physicalContinuousLaw D) := by
  let _ := vectorMeasureSpinPathLaw_probability (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_continuousSample D).aemeasurable).2 inferInstance

private instance continuousSample_standardBorel (D : Trial) :
    StandardBorelSpace (ContinuousSample D) := by
  let _ : StandardBorelSpace (Couplings D.N) := by infer_instance
  let _ : StandardBorelSpace (Fin D.N → C(ℝ≥0, ℝ)) := by infer_instance
  exact StandardBorelSpace.prod

private instance continuousSample_nonempty (D : Trial) : Nonempty (ContinuousSample D) :=
  ⟨continuousSample D 0⟩

private def continuousPhysicalGraph (D : Trial) : Measure (ObservedPrefixState D.N × ContinuousSample D) :=
  sampleGraph (physicalContinuousLaw D) (continuousObservation D)

private instance continuousPhysicalGraph_finite (D : Trial) :
    IsFiniteMeasure (continuousPhysicalGraph D) := Measure.isFiniteMeasure_map _ _

private theorem physicalContinuousLaw_observed (D : Trial) :
    (physicalContinuousLaw D).map (continuousObservation D) =
      (physicalLaw D).map (physicalObservedPath D) := by
  unfold continuousObservation
  rw [← Measure.map_map (measurable_physicalObservedPath D) (measurable_readContinuousSample D)]
  exact congrArg (Measure.map (physicalObservedPath D)) (map_readContinuousSample D)

def physicalCompletionKernel (D : Trial) : Kernel (ObservedPrefixState D.N) (Sample D) :=
  (continuousPhysicalGraph D).condKernel.map (readContinuousSample D)

instance physicalCompletionKernel_markov (D : Trial) : IsMarkovKernel (physicalCompletionKernel D) := by
  unfold physicalCompletionKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_readContinuousSample D)

theorem physicalCompletionKernel_comp (D : Trial) :
    physicalCompletionKernel D ∘ₘ ((physicalLaw D).map (physicalObservedPath D)) = physicalLaw D := by
  let γ := continuousPhysicalGraph D
  let κ := γ.condKernel
  have hFst : γ.fst = (physicalLaw D).map (physicalObservedPath D) := by
    rw [show γ = sampleGraph (physicalContinuousLaw D) (continuousObservation D) from rfl,
      sampleGraph_fst _ (measurable_continuousObservation D), physicalContinuousLaw_observed]
  have hSnd : γ.snd = physicalContinuousLaw D :=
    sampleGraph_snd _ (measurable_continuousObservation D)
  rw [← hFst, physicalCompletionKernel,
    ← Measure.map_comp _ κ (measurable_readContinuousSample D),
    ← Measure.snd_compProd, Measure.disintegrate γ κ, hSnd]
  exact map_readContinuousSample D

private theorem physicalCompletionKernel_preimage (D : Trial)
    (S : Set (ObservedPrefixState D.N)) (hS : MeasurableSet S) :
    ∀ᵐ b ∂(physicalLaw D).map (physicalObservedPath D),
      physicalCompletionKernel D b (physicalObservedPath D ⁻¹' S) =
        if b ∈ S then (1 : ℝ≥0∞) else 0 := by
  rw [← physicalContinuousLaw_observed D]
  filter_upwards [condKernel_preimage (physicalContinuousLaw D)
    (measurable_continuousObservation D) S hS] with b hb
  rw [physicalCompletionKernel, Kernel.map_apply _ (measurable_readContinuousSample D),
    Measure.map_apply (measurable_readContinuousSample D) ((measurable_physicalObservedPath D) hS)]
  exact hb

def physicalPairCompletionKernel (D : Trial) :
    Kernel (ObservedPrefixState D.N × ObservedPrefixState D.N) (Sample D × Sample D) :=
  (physicalCompletionKernel D).comap Prod.fst measurable_fst ×ₖ
    (physicalCompletionKernel D).comap Prod.snd measurable_snd

instance physicalPairCompletionKernel_markov (D : Trial) :
    IsMarkovKernel (physicalPairCompletionKernel D) := by
  unfold physicalPairCompletionKernel
  infer_instance

theorem physicalPairCompletionKernel_comp (D : Trial)
    (ν : Measure (ObservedPrefixState D.N × ObservedPrefixState D.N)) [IsProbabilityMeasure ν]
    (h₁ : ν.fst = (physicalLaw D).map (physicalObservedPath D))
    (h₂ : ν.snd = (physicalLaw D).map (physicalObservedPath D)) :
    let Q := physicalPairCompletionKernel D ∘ₘ ν
    Q.map Prod.fst = physicalLaw D ∧ Q.map Prod.snd = physicalLaw D ∧
      Q.map (Prod.map (physicalObservedPath D) (physicalObservedPath D)) = ν := by
  let κ := physicalCompletionKernel D
  let η := physicalPairCompletionKernel D
  let Q := η ∘ₘ ν
  let f := physicalObservedPath D
  let hf := measurable_physicalObservedPath D
  have hBind {g : ObservedPair D → ObservedPrefixState D.N} (hg : Measurable g)
      (hSource : ν.map g = (physicalLaw D).map f) :
      κ.comap g hg ∘ₘ ν = physicalLaw D := by
    rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
      Measure.deterministic_comp_eq_map hg, hSource]
    exact physicalCompletionKernel_comp D
  refine ⟨?_, ?_, ?_⟩
  · change Q.map Prod.fst = _
    rw [Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq,
      show η = (κ.comap Prod.fst measurable_fst) ×ₖ (κ.comap Prod.snd measurable_snd) from rfl,
      Kernel.fst_prod]
    exact hBind measurable_fst h₁
  · change Q.map Prod.snd = _
    rw [Measure.map_comp _ _ measurable_snd, ← Kernel.snd_eq,
      show η = (κ.comap Prod.fst measurable_fst) ×ₖ (κ.comap Prod.snd measurable_snd) from rfl,
      Kernel.snd_prod]
    exact hBind measurable_snd h₂
  · change Q.map (Prod.map f f) = ν
    let _ : IsProbabilityMeasure (Q.map (Prod.map f f)) :=
      (Measure.isProbabilityMeasure_map_iff (hf.prodMap hf).aemeasurable).2 inferInstance
    apply Measure.ext_prod
    intro S T hS hT
    have hRect : (Prod.map f f) ⁻¹' (S ×ˢ T) = (f ⁻¹' S) ×ˢ (f ⁻¹' T) := rfl
    rw [Measure.map_apply (hf.prodMap hf) (hS.prod hT), hRect,
      show Q = η ∘ₘ ν from rfl,
      Measure.bind_apply ((hf hS).prod (hf hT)) η.aemeasurable,
      ← lintegral_indicator_one (hS.prod hT)]
    apply lintegral_congr_ae
    have hLeft := ae_of_ae_map (μ := ν) measurable_fst.aemeasurable
      (h₁.symm ▸ physicalCompletionKernel_preimage D S hS)
    have hRight := ae_of_ae_map (μ := ν) measurable_snd.aemeasurable
      (h₂.symm ▸ physicalCompletionKernel_preimage D T hT)
    filter_upwards [hLeft, hRight] with b hb hc
    change κ b.1 (f ⁻¹' S) = _ at hb
    change κ b.2 (f ⁻¹' T) = _ at hc
    have hη : η b = (κ b.1).prod (κ b.2) := by
      rw [show η = (κ.comap Prod.fst measurable_fst) ×ₖ (κ.comap Prod.snd measurable_snd) from rfl,
        Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]
    rw [hη, Measure.prod_prod, hb, hc]
    by_cases hBS : b.1 ∈ S <;> by_cases hBT : b.2 ∈ T <;>
      simp [Set.indicator, Set.mem_prod, hBS, hBT]

theorem measurable_comp_physicalPairCompletionKernel (D : Trial)
    {X : Type} [MeasurableSpace X]
    (ν : X → Measure (ObservedPrefixState D.N × ObservedPrefixState D.N)) (hν : Measurable ν) :
    Measurable (fun x => physicalPairCompletionKernel D ∘ₘ ν x) :=
  (Measure.measurable_bind' (physicalPairCompletionKernel D).measurable).comp hν

private def physicalStateRead (D : Trial) (z : ℝ≥0 × VectorDisorderBrownianSample D.N) :
    Fin D.N → ℝ :=
  WithLp.ofLp (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) z.1 z.2)

private theorem measurable_physicalStateRead (D : Trial) : Measurable (physicalStateRead D) := by
  let f := Function.uncurry
    (vectorMeasureState (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D))
  have hf : Measurable f := measurable_uncurry_vectorMeasureState _ _ _ _
  have hp : Measurable (WithLp.ofLp : Field D.N → Fin D.N → ℝ) :=
    WithLp.measurable_ofLp 2 (Fin D.N → ℝ)
  show Measurable (WithLp.ofLp ∘ f)
  exact hp.comp hf

private def physicalStateArgument (D : Trial) (z : Level × Sample D) :
    ℝ≥0 × VectorDisorderBrownianSample D.N :=
  ((z.1 : ℝ).toNNReal, z.2.1)

private theorem measurable_physicalStateArgument (D : Trial) : Measurable (physicalStateArgument D) := by
  have hTime : Measurable (fun t : Level => (t : ℝ).toNNReal) :=
    (continuous_real_toNNReal.comp continuous_subtype_val).measurable
  have hLevel : Measurable (Prod.fst : Level × Sample D → Level) := measurable_fst
  have hNoise : Measurable (fun z : Level × Sample D => z.2.1) := measurable_snd.fst
  exact (hTime.comp hLevel).prodMk hNoise

theorem measurable_physicalFieldAt (D : Trial) :
    Measurable (fun z : Level × Sample D => (physicalObservedPath D z.2).2 z.1) := by
  have hRead : physicalStateRead D ∘ physicalStateArgument D =
      (fun z : Level × Sample D => (physicalObservedPath D z.2).2 z.1) := by
    funext z
    unfold physicalStateRead physicalStateArgument physicalObservedPath physicalLawForkEntrance
    rfl
  rw [← hRead]
  exact (measurable_physicalStateRead D).comp (measurable_physicalStateArgument D)

private def scheduledRestartInput (D : Trial) (z : Level × Sample D) : RowEdgeParameters D.N :=
  (z.2.1.1.1, z.1, 1, (physicalObservedPath D z.2).2 z.1)

private theorem measurable_scheduledRestartInput (D : Trial) :
    Measurable (scheduledRestartInput D) :=
  measurable_snd.fst.fst.fst.prodMk (measurable_fst.prodMk
    (measurable_const.prodMk (measurable_physicalFieldAt D)))

private def scheduledNativeRestart (D : Trial) : Kernel (Level × Sample D) (VectorBrownianSample D.N) :=
  (rowStieltjesKernel (physicalRow D)).comap (scheduledRestartInput D)
    (measurable_scheduledRestartInput D)

private theorem scheduledNativeRestart_apply (D : Trial) (c : Level) (x : Sample D) :
    scheduledNativeRestart D (c,x) =
      freshEdge (physicalRow D) (physicalObservedPath D x).1 c 1 ((physicalObservedPath D x).2 c) := by
  let R := physicalRow D
  have hc (i : Fin D.N) : Measurable (R.clock i) :=
    ((physicalSourceRow_admissible D).2.2.2 i).2.1.measurable
  rw [scheduledNativeRestart, Kernel.comap_apply, rowStieltjesKernel_apply R hc (measurable_rowPotential R hc)]
  rfl

private instance scheduledNativeRestart_markov (D : Trial) : IsMarkovKernel (scheduledNativeRestart D) := by
  refine ⟨fun ⟨c,x⟩ => ?_⟩
  rw [scheduledNativeRestart_apply]
  exact (normalizedRowLawsV3.1 _ _ (physicalSourceRow_admissible D)).2.2.2.2.1
    (physicalObservedPath D x).1 c 1 ((physicalObservedPath D x).2 c) c.property.2

private def scheduledObservedPairRead (D : Trial)
    (z : (Level × Sample D) × VectorBrownianSample D.N) : ObservedPair D :=
  (physicalObservedPath D z.1.2,
    sampleObservedPrefix (physicalRow D) z.1.1 1 (physicalObservedPath D z.1.2) z.2)

private theorem measurable_scheduledObservedPairRead (D : Trial) :
    Measurable (scheduledObservedPairRead D) := by
  let Z := (Level × Sample D) × VectorBrownianSample D.N
  let R := physicalRow D
  let hObs := measurable_physicalObservedPath D
  have hClock (i : Fin D.N) : Measurable (R.clock i) :=
    ((physicalSourceRow_admissible D).2.2.2 i).2.1.measurable
  have hBrownian : Measurable (Function.uncurry Paper.canonicalBrownian) :=
    measurable_uncurry_of_continuous_of_measurable
      Paper.continuous_canonicalBrownian Paper.measurable_canonicalBrownian
  have hEntering : Measurable (fun z : Z => (physicalObservedPath D z.1.2).2 z.1.1) :=
    (measurable_physicalFieldAt D).comp measurable_fst
  apply (hObs.comp measurable_fst.snd).prodMk
  apply (hObs.comp measurable_fst.snd).fst.prodMk
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro i
  have hBefore : Measurable (fun z : Z => ((physicalObservedPath D z.1.2).2 t) i) :=
    ((hObs.comp measurable_fst.snd).snd.eval (a := t)).eval
  have hTime : Measurable (fun z : Z => (R.clock i t - R.clock i z.1.1).toNNReal) :=
    continuous_real_toNNReal.measurable.comp (measurable_const.sub ((hClock i).comp measurable_fst.fst))
  have hIncrement : Measurable (fun z : Z =>
      Paper.canonicalBrownian (R.clock i t - R.clock i z.1.1).toNNReal (z.2 i)) :=
    hBrownian.comp (hTime.prodMk (measurable_snd.eval (a := i)))
  have hAfter : Measurable (fun z : Z =>
      ((physicalObservedPath D z.1.2).2 z.1.1) i +
        Paper.canonicalBrownian (R.clock i t - R.clock i z.1.1).toNNReal (z.2 i)) :=
    (hEntering.eval (a := i)).add hIncrement
  have hPiece : Measurable (fun z : Z => if z.1.1 < t then
      ((physicalObservedPath D z.1.2).2 z.1.1) i +
        Paper.canonicalBrownian (R.clock i t - R.clock i z.1.1).toNNReal (z.2 i)
      else ((physicalObservedPath D z.1.2).2 t) i) :=
    Measurable.ite (measurableSet_lt measurable_fst.fst measurable_const) hAfter hBefore
  convert hPiece using 1
  funext z
  by_cases ht : z.1.1 < t
  · have hm : t ∈ Ioc z.1.1 1 := ⟨ht,t.property.2⟩
    have htOne : t ≤ (1 : Level) := t.property.2
    simp [extendObservedPrefix, observedSegment, edgeField, hm, ht, min_eq_right htOne,
      max_eq_right ht.le, R]
  · have hm : t ∉ Ioc z.1.1 1 := fun h => ht h.1
    simp [extendObservedPrefix, hm, ht]

private def scheduledObservedPairFromSample (D : Trial) : Kernel (Level × Sample D) (ObservedPair D) :=
  (Kernel.id ×ₖ scheduledNativeRestart D).map (scheduledObservedPairRead D)

private instance scheduledObservedPairFromSample_markov (D : Trial) :
    IsMarkovKernel (scheduledObservedPairFromSample D) := by
  unfold scheduledObservedPairFromSample
  exact Kernel.IsMarkovKernel.map _ (measurable_scheduledObservedPairRead D)

private theorem scheduledObservedPairFromSample_apply (D : Trial) (c : Level) (x : Sample D) :
    scheduledObservedPairFromSample D (c,x) =
      (rowObservedPrefixKernel (physicalRow D) c 1 (physicalObservedPath D x)).map
        (Prod.mk (physicalObservedPath D x)) := by
  have hSample : Measurable (sampleObservedPrefix (physicalRow D) c 1 (physicalObservedPath D x)) :=
    (measurable_sampleObservedPrefix (physicalRow D) c 1).comp measurable_prodMk_left
  rw [scheduledObservedPairFromSample, Kernel.map_apply _ (measurable_scheduledObservedPairRead D),
    Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map (measurable_scheduledObservedPairRead D) measurable_prodMk_left,
    scheduledNativeRestart_apply, rowObservedPrefixKernel_apply _ (physicalSourceRow_admissible D),
    Measure.map_map measurable_prodMk_left hSample]
  rfl

def nativeObservedPairKernel (D : Trial) :
    Kernel Level (ObservedPrefixState D.N × ObservedPrefixState D.N) :=
  scheduledObservedPairFromSample D ∘ₖ (Kernel.id ×ₖ Kernel.const Level (physicalLaw D))

instance nativeObservedPairKernel_markov (D : Trial) : IsMarkovKernel (nativeObservedPairKernel D) := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  unfold nativeObservedPairKernel
  infer_instance

theorem nativeObservedPairKernel_apply (D : Trial) (c : Level) :
    nativeObservedPairKernel D c =
      ((physicalLaw D).map (physicalObservedPath D)) ⊗ₘ
        rowObservedPrefixKernel (physicalRow D) c 1 := by
  let R := physicalRow D
  let K := rowObservedPrefixKernel R c 1
  let f := physicalObservedPath D
  let hf := measurable_physicalObservedPath D
  let J := scheduledObservedPairFromSample D
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsProbabilityMeasure ((physicalLaw D).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  let _ : IsMarkovKernel K :=
    rowObservedPrefixKernel_markov R (physicalSourceRow_admissible D) c 1 c.property.2
  have hTag : Measurable (fun z : ObservedPrefixState D.N => (K z).map (Prod.mk z)) :=
    measurable_tag K.measurable fun _ => inferInstance
  change (J ∘ₖ (Kernel.id ×ₖ Kernel.const Level (physicalLaw D))) c = ((physicalLaw D).map f) ⊗ₘ K
  rw [Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    bind_map_measurable _ measurable_prodMk_left J.measurable,
    measure_compProd_eq_bind_record, bind_map_measurable _ hf hTag]
  apply Measure.bind_congr_right
  exact Filter.Eventually.of_forall fun x => scheduledObservedPairFromSample_apply D c x

theorem nativeObservedPairKernel_at_rawSpines {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {d : ℕ} (q : ℕ → Level)
    (h₁ : q 0 = 1) (hq : Antitone q) (h₀ : q d = 0)
    (T : FiniteTerminalGenealogy d) (i j : SpinAddress T) :
    nativeObservedPairKernel D (q (observationCommonLevel T i j)) =
      (rawLaw (physicalRow D) q T).map (rawTwoPhysicalSpines D q T i j) := by
  rw [nativeObservedPairKernel_apply, physicalLaw_map_observedPath domain]
  exact (rawLaw_map_twoObservedSpines (physicalRow D) (physicalSourceRow_admissible D)
    q h₁ hq h₀ T i j).symm

def nativePhysicalPairKernel (D : Trial) : Kernel Level (Sample D × Sample D) :=
  physicalPairCompletionKernel D ∘ₖ nativeObservedPairKernel D

instance nativePhysicalPairKernel_markov (D : Trial) : IsMarkovKernel (nativePhysicalPairKernel D) := by
  unfold nativePhysicalPairKernel
  infer_instance

theorem nativePhysicalPairKernel_at_rawSpines {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {d : ℕ} (q : ℕ → Level)
    (h₁ : q 0 = 1) (hq : Antitone q) (h₀ : q d = 0)
    (T : FiniteTerminalGenealogy d) (i j : SpinAddress T) :
    let Q := nativePhysicalPairKernel D (q (observationCommonLevel T i j))
    Q.map Prod.fst = physicalLaw D ∧ Q.map Prod.snd = physicalLaw D ∧
      Q.map (Prod.map (physicalObservedPath D) (physicalObservedPath D)) =
      (rawLaw (physicalRow D) q T).map (rawTwoPhysicalSpines D q T i j) := by
  let R := physicalRow D
  let hR := physicalSourceRow_admissible D
  let read := rawTwoPhysicalSpines D q T i j
  let μ := rawLaw R q T
  let ν := μ.map read
  have hOne (k : SpinAddress T) :
      Measurable (fun z : RawSample D.N T => (z.1, fieldAlong R q T k 0 z.2)) :=
    measurable_fst.prodMk (Measurable.of_eval fun t =>
      (measurable_fieldAlong R q T k t).comp (measurable_const.prodMk measurable_snd))
  have hRead : Measurable read := (hOne i).prodMk (hOne j)
  let _ : IsProbabilityMeasure μ :=
    (normalizedRowLawsV3.1 D.N R hR).2.2.2.2.2.2.2 d q T h₁ hq h₀
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hRead.aemeasurable).2 inferInstance
  have hν₁ : ν.fst = (physicalLaw D).map (physicalObservedPath D) := by
    unfold ν Measure.fst
    rw [Measure.map_map measurable_fst hRead, physicalLaw_map_observedPath domain]
    exact rawLaw_map_observedSpine R hR q h₁ hq h₀ T i
  have hν₂ : ν.snd = (physicalLaw D).map (physicalObservedPath D) := by
    unfold ν Measure.snd
    rw [Measure.map_map measurable_snd hRead, physicalLaw_map_observedPath domain]
    exact rawLaw_map_observedSpine R hR q h₁ hq h₀ T j
  have hNative : nativeObservedPairKernel D (q (observationCommonLevel T i j)) = ν :=
    nativeObservedPairKernel_at_rawSpines domain q h₁ hq h₀ T i j
  simp only [nativePhysicalPairKernel, Kernel.comp_apply, hNative]
  exact physicalPairCompletionKernel_comp D ν hν₁ hν₂

end SKUpper.Route
