module
public import HeatChartActiveSquare
public import EnergySpineEndpoint
import all SKUpper.W.K_5_5a_entrance_2e2ff65aa57a.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology BigOperators NNReal

namespace SKSharp.Heat.Spine
noncomputable section

open CompactShape SKSharp.Path SKSharp.Thermal
open private projection_eq_raw from SKUpper.W.K_5_5a_entrance_2e2ff65aa57a.Main

variable {X : Type} (D : Trial)

def rawSidePair (p q : Level) (H : PairSpin D → ℝ) (z : Sample D) : ℝ :=
  let F (z : Sample D) := statePairRead D q H (vectorTrialObservation D q z.1)
  if p<q then (physicalLaw D)[F | brownianPast D p] z else F z

theorem rawSidePair_measurable (p q : Level) (H : PairSpin D → ℝ) : Measurable (rawSidePair D p q H) := by
  have h : brownianPast D p ≤ (inferInstance : MeasurableSpace (Sample D)) := vectorSpinPast_le _ _
  unfold rawSidePair
  dsimp only
  split_ifs
  · exact (stronglyMeasurable_condExp.mono h).measurable
  · exact (statePairRead_measurable D q H).comp ((vectorTrialObservation_measurable D q).comp measurable_fst)

set_option backward.isDefEq.respectTransparency false in
theorem rawSidePair_projected (hN : 2≤D.N) (hρ : 0<D.ρ) (p q : Level) (H : PairSpin D → ℝ) :
    ∀ᵐ ω ∂physicalLaw D, rawSidePair D p q H ω = projectedSidePair D p q H ω := by
  let F (z : Sample D) := statePairRead D q H (vectorTrialObservation D q z.1)
  have hm : Measurable F := (statePairRead_measurable D q H).comp ((vectorTrialObservation_measurable D q).comp measurable_fst)
  have he : ∀ ω : Sample D, F ω = pathPairRead D q H ω := fun ω => (pathPairRead_state D q H ω).symm
  by_cases hpq : p<q
  · let C := ∑ y : PairSpin D, ‖H y‖
    have hC (x : PairSpin D) : ‖H x‖≤C := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ x)
    let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
    have hI : Integrable F (physicalLaw D) := Integrable.of_bound hm.aestronglyMeasurable C
      (.of_forall fun z => statePairRead_bound D q H hC (vectorTrialObservation D q z.1))
    have h := projection_eq_raw D p (native.spin.1 D hN hρ).1 hm hI
    filter_upwards [h] with ω hw
    unfold projectedSidePair rawSidePair
    simp only [ite_eq_left hpq]
    refine hw.trans ?_
    have hf : F=pathPairRead D q H := funext he
    rw [← hf]
    rfl
  · exact .of_forall fun ω => by simpa only [rawSidePair,projectedSidePair,ite_eq_right hpq] using he ω

abbrev chartPayoff (a : Fin 4 → X) (x y : X) (H : PairSpin D → ℝ) (M : Finset X)
    (w : Assignment (Configuration D.N) M) : ℝ :=
  H (readAssignment w x,readAssignment w y) *
    (overlap D.N (readAssignment w (a 0)) (readAssignment w (a 2)) -
      overlap D.N (readAssignment w (a 3)) (readAssignment w (a 2)))^2

def namedTrialEndpoint (hρ : 0<D.ρ) (M : Finset X) (F : Assignment (Configuration D.N) M → ℝ)
    (T : CompactTree X) : ℝ :=
  endpointValue (trialCompleted D hρ) D.profile.val D.s id (fun t _ z => F (readNames M t z)) T

private theorem chartSpine_clockOrdered (a : Fin 4 → X) (x y : X) (p q : Level) :
    let T := shapeOf ((side x y p q).plug (star a p))
    clockOrdered 0 T.1 T.2 := by
  dsimp only
  rw [clockOrdered_plug]
  refine ⟨side_ordered x y p q, ?_, ?_⟩
  · unfold side
    split_ifs with h h'
    · simp [sideOrdered,two,CompactTree.twig,shapeOf,forestShapeOf,forestClockOrdered,clockOrdered]
    · simp [sideOrdered,two,CompactTree.twig,shapeOf,forestShapeOf,forestClockOrdered,clockOrdered,h'.le]
    · simp [sideOrdered,two,CompactTree.twig,shapeOf,forestShapeOf,forestClockOrdered,clockOrdered]
  · rw [side_cut]
    simp [star,four,indexedForest,CompactTree.twig,shapeOf,forestShapeOf,clockOrdered,forestClockOrdered]

abbrev chartTest (a : Fin 4 → X) (x y : X) (H : PairSpin D → ℝ) (R : FourSpins D → ℝ)
    (M : Finset X) (w : Assignment (Configuration D.N) M) : ℝ :=
  H (readAssignment w x,readAssignment w y) * R (groupFour (fun i => readAssignment w (a i)))

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in

theorem chartTest_namedEndpoint (hN : 2≤D.N) (hρ : 0<D.ρ) (a : Fin 4 → X) (ha : Function.Injective a)
    {x y : X} (hxy : x≠y) (p q : Level) (H : PairSpin D → ℝ) (R : FourSpins D → ℝ) (M : Finset X)
    (hx : x∈M) (hy : y∈M) (hA : ∀ i, a i∈M)
    (hNodup : (chart a x y p q).labels.Nodup)
    (hM : ∀ k∈M, (chart a x y p q).labels.count k=1) :
    (namedTrialEndpoint D hρ M (chartTest D a x y H R M) (chart a x y p q)) =
      ∫ ω, rawSidePair D p q H ω * conditionalFour D p R ω ∂physicalLaw D := by
  let S := side x y p q
  let P := four a
  let U := S.plug (.fork p P)
  let C := chart a x y p q
  let F := chartTest D a x y H R M
  let B := trialCompleted D hρ
  let μ := D.profile.val
  have he : Rearranged U C := Rearranged.chart_spine a x y p q
  have hUD : U.labels.Nodup := he.labels.symm ▸ hNodup
  have hCtl (k : X) (hk : k∈M) : U.labels.count k=1 := by rw [he.labels]; exact hM k hk
  have hEq : namedTrialEndpoint D hρ M F C = namedTrialEndpoint D hρ M F U := by
    exact (Rearranged.endpoint_eq B μ D.s id (fun _ w => F (fun k => w k.val)) he hUD rfl).symm
  have hOrder : clockOrdered 0 (shapeOf U).1 (shapeOf U).2 := chartSpine_clockOrdered a x y p q
  have hP : S.cut 0 ≤ p := by change (side x y p q).cut 0≤p; rw [side_cut]; exact min_le_left _ _
  have hmem (i : Fin 4) : a i∈CompactTree.forestLabels P := by
    fin_cases i <;> simp [P,four,indexedForest,CompactTree.forestLabels,CompactTree.labels,CompactTree.twig]
  have hxS : x∈S.labels := by
    unfold S side
    split_ifs <;> simp [labels,CompactTree.labels,CompactTree.forestLabels,two,CompactTree.twig]
  have hyS : y∈S.labels := by
    unfold S side
    split_ifs <;> simp [labels,CompactTree.labels,CompactTree.forestLabels,two,CompactTree.twig]
  have hFactor (z : AnisotropicDisorderBrownianSample D.N × (SideOutcome D.N S × ForkOutcome D.N P)) :
      F (readNames M (S.continuationShape (.fork p P)) (S.readFork p P z)) =
        SidePairRead D S x y H z.2.1 * activeFour D a R z.2.2 := by
    unfold F chartTest SidePairRead activeFour groupFour
    dsimp only
    rw [S.readFork_side p P M x hx hxS (hCtl x hx),S.readFork_side p P M y hy hyS (hCtl y hy)]
    have hAct (i : Fin 4) := (S.readFork_active p P M (a i) (hA i) (hmem i) (hCtl (a i) (hA i)) z).trans
      (readForkChild_four a ha z.2.2 i)
    rw [hAct 0,hAct 1,hAct 2,hAct 3]
  have hNat := S.namedFork_detached B μ D.s (side_ordered _ _ _ _) hP P M F hCtl
    (SidePairRead D S x y H) (activeFour D a R) hFactor
  change namedTrialEndpoint D hρ M F C = _
  rw [hEq]
  unfold namedTrialEndpoint endpointValue
  dsimp only
  rw [clip_eq _ _ _ hOrder,mapClocks_id,hNat]
  let f (ω : AnisotropicDisorderBrownianSample D.N) :=
    (∫ b, SidePairRead D S x y H b ∂S.sideKernel B μ ω) *
      (∫ z, activeFour D a R z ∂forestKernel B μ p (forestShapeOf P).1 (forestShapeOf P).2
        (anisotropicNativeObservation B μ p ω))
  have hfm : Measurable f := by
    let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
    let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
    exact ((measurable_of_finite (SidePairRead D S x y H)).stronglyMeasurable.integral_kernel.measurable).mul
      (((measurable_of_finite (activeFour D a R)).stronglyMeasurable.integral_kernel.measurable).comp
        (measurable_anisotropicNativeObservation B μ p))
  have hMP := measurePreserving_anisotropicMeasureSpinPathLaw_fst B μ D.s
  have hC : MeasurePreserving standardSKMarkedCompression (trialNativeLaw D hρ) (physicalLaw D) :=
    ⟨measurable_standardSKMarkedCompression,trialNativeLaw_compression D hρ⟩
  let g := conditionalFour D p R
  have hgm : AEStronglyMeasurable g (physicalLaw D) := (conditionalFour_measurable D p R).aestronglyMeasurable
  change (∫ ω, f ω ∂anisotropicMeasureSampleLaw B μ D.s) = ∫ ω, rawSidePair D p q H ω*g ω ∂physicalLaw D
  rw [← hMP.map_eq,integral_map measurable_fst.aemeasurable hfm.aestronglyMeasurable,
    ← hC.map_eq,integral_map hC.measurable.aemeasurable
      (by rw [hC.map_eq]; exact (rawSidePair_measurable D p q H).aestronglyMeasurable.mul hgm)]
  apply integral_congr_ae
  filter_upwards [chartSidePair_projection D hN hρ p q hxy H,activeFour_path_ae D hρ p a R,
    hC.quasiMeasurePreserving.ae (rawSidePair_projected D hN hρ p q H)] with ω h₁ h₂ h₃
  unfold f g
  rw [h₁,h₂,h₃]

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in

theorem chartSquare_namedEndpoint (hN : 2≤D.N) (hρ : 0<D.ρ) (a : Fin 4 → X) (ha : Function.Injective a)
    {x y : X} (hxy : x≠y) (p q : Level) (H : PairSpin D → ℝ) (M : Finset X)
    (hx : x∈M) (hy : y∈M) (hA : ∀ i, a i∈M)
    (hNodup : (chart a x y p q).labels.Nodup)
    (hM : ∀ k∈M, (chart a x y p q).labels.count k=1) :
    (namedTrialEndpoint D hρ M (chartPayoff D a x y H M) (chart a x y p q)) =
      ∫ ω, rawSidePair D p q H ω * (2*(armTraceRead D p none none ω+armLongitudinalRead D p none ω))
        ∂physicalLaw D := by
  refine (chartTest_namedEndpoint D hN hρ a ha hxy p q H (fun t => (fourForkTest D t)^2)
    M hx hy hA hNodup hM).trans ?_
  apply integral_congr_ae
  filter_upwards [fourForkSquare_conditional D hρ p] with ω h
  exact congrArg (rawSidePair D p q H ω * ·) h

end
end SKSharp.Heat.Spine
