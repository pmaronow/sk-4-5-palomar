module
public import HeatSpineJoint
public import HeatNativeSidePair
public import ShortThermalLeafSpine

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology BigOperators

namespace SKSharp.Heat
noncomputable section

open CompactShape SKSharp.Thermal

variable {X : Type} (D : Trial)

def rawSpineRead (A : Multiset X) (U Q P : CompactForestShape X)
    (kU : Kernel (Sample D) (ForestOutcome (Configuration D.N) U))
    (kQ : Kernel (Sample D) (ForestOutcome (Configuration D.N) Q))
    (kP : Kernel (Sample D) (ForestOutcome (Configuration D.N) P))
    (F : Outcome (Configuration D.N) (threeSpineShape A U Q P) → ℝ) (ω : Sample D) : ℝ :=
  ∫ yP, ∫ yQ, ∫ yU, F (((ω.2,yU),yQ),yP) ∂kU ω ∂kQ ω ∂kP ω

set_option backward.isDefEq.respectTransparency false in
theorem rawSpineRead_measurable (A : Multiset X) (U Q P : CompactForestShape X)
    (kU : Kernel (Sample D) (ForestOutcome (Configuration D.N) U)) [IsMarkovKernel kU]
    (kQ : Kernel (Sample D) (ForestOutcome (Configuration D.N) Q)) [IsMarkovKernel kQ]
    (kP : Kernel (Sample D) (ForestOutcome (Configuration D.N) P)) [IsMarkovKernel kP]
    (F : Outcome (Configuration D.N) (threeSpineShape A U Q P) → ℝ) :
    Measurable (rawSpineRead D A U Q P kU kQ kP F) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) U
  let _ := forestOutcomeSingleton (S := Configuration D.N) Q
  let _ := forestOutcomeSingleton (S := Configuration D.N) P
  let _ := outcomeSingleton (S := Configuration D.N) (threeSpineShape A U Q P)
  let k : Kernel (Sample D) (ForestOutcome (Configuration D.N) P ×
      ForestOutcome (Configuration D.N) Q × ForestOutcome (Configuration D.N) U) := kP ×ₖ (kQ ×ₖ kU)
  let f : Sample D × (ForestOutcome (Configuration D.N) P ×
      ForestOutcome (Configuration D.N) Q × ForestOutcome (Configuration D.N) U) → ℝ :=
    fun z => F (((z.1.2,z.2.2.2),z.2.2.1),z.2.1)
  have hF : Measurable F := measurable_of_finite _
  have hf : Measurable f := hF.comp
    (((measurable_fst.snd.prodMk measurable_snd.snd.snd).prodMk measurable_snd.snd.fst).prodMk measurable_snd.fst)
  have hm := (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := k)).measurable
  have h (ω : Sample D) : (∫ u, f (ω,u) ∂k ω) = rawSpineRead D A U Q P kU kQ kP F ω := by
    unfold k
    rw [Kernel.prod_apply,integral_prod _ Integrable.of_finite]
    unfold rawSpineRead
    apply integral_congr_ae
    filter_upwards [] with u
    rw [Kernel.prod_apply,integral_prod _ Integrable.of_finite]
  simpa only [h] using hm

theorem threeSpine_joint_path (hρ : 0<D.ρ) {p q u : Level} (hpq : p≤q) (hqu : q≤u)
    (A : Multiset X) (U Q P : CompactForestShape X) (r : forestClocks U) (t : forestClocks Q) (s : forestClocks P)
    (kU : Kernel (Sample D) (ForestOutcome (Configuration D.N) U)) [IsMarkovKernel kU]
    (kQ : Kernel (Sample D) (ForestOutcome (Configuration D.N) Q)) [IsMarkovKernel kQ]
    (kP : Kernel (Sample D) (ForestOutcome (Configuration D.N) P)) [IsMarkovKernel kP]
    (hU : ∀ᵐ z ∂trialNativeLaw D hρ, forestKernel (trialCompleted D hρ) D.profile.val u U r (trialState D hρ u z) =
      kU (standardSKMarkedCompression z))
    (hQ : ∀ᵐ z ∂trialNativeLaw D hρ, forestKernel (trialCompleted D hρ) D.profile.val q Q t (trialState D hρ q z) =
      kQ (standardSKMarkedCompression z))
    (hP : ∀ᵐ z ∂trialNativeLaw D hρ, forestKernel (trialCompleted D hρ) D.profile.val p P s (trialState D hρ p z) =
      kP (standardSKMarkedCompression z))
    (M : Finset X) (F : Assignment (Configuration D.N) M → ℝ)
    (hM : ∀ x∈M, (shapeLabels (threeSpineShape A U Q P)).count x=1) :
    let S := threeSpineShape A U Q P
    (∫ z, F (readNames M S z) ∂spinLaw (trialCompleted D hρ) D.profile.val D.s S (threeSpineClocks p q u r t s)) =
      ∫ ω, rawSpineRead D A U Q P kU kQ kP (fun z => F (readNames M S z)) ω ∂physicalLaw D := by
  let S := threeSpineShape A U Q P
  let G := fun z => F (readNames M S z)
  let Φ := rawSpineRead D A U Q P kU kQ kP G
  have hm : Measurable Φ := rawSpineRead_measurable D A U Q P kU kQ kP G
  change (∫ z, G z ∂spinLaw (trialCompleted D hρ) D.profile.val D.s S (threeSpineClocks p q u r t s)) =
    ∫ ω, Φ ω ∂physicalLaw D
  rw [threeSpine_joint _ D.profile.val D.s hpq hqu A U Q P r t s M F hM]
  rw [← trialNativeLaw_compression D hρ,integral_map measurable_standardSKMarkedCompression.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hU,hQ,hP] with ω hu hq hp
  unfold threeSpineRead Φ rawSpineRead
  rw [← hu,← hq,← hp]
  rfl

def terminalForest (q : Level) : (l : List X) → Kernel (Sample D) (ForestOutcome (Configuration D.N) (leafSideForest l))
  | [] => Kernel.const _ (Measure.dirac ())
  | _::l => terminalKernel D q ×ₖ terminalForest q l

theorem terminalForest_markov (q : Level) (l : List X) : IsMarkovKernel (terminalForest D q l) := by
  cases l with
  | nil => exact inferInstanceAs (IsMarkovKernel (Kernel.const _ (Measure.dirac ())))
  | cons x l =>
    let _ : IsMarkovKernel (terminalKernel D q) := vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ q
    let _ := terminalForest_markov q l
    exact inferInstanceAs (IsMarkovKernel (terminalKernel D q ×ₖ terminalForest D q l))
termination_by structural l

theorem terminalForest_native_ae (hρ : 0<D.ρ) (q : Level) (l : List X) :
    ∀ᵐ z ∂trialNativeLaw D hρ, forestKernel (trialCompleted D hρ) D.profile.val q
      (leafSideForest l) (leafSideClocks l) (trialState D hρ q z) =
        terminalForest D q l (standardSKMarkedCompression z) := by
  cases l with
  | nil => exact .of_forall fun _ => rfl
  | cons x l =>
    filter_upwards [nativeTerminal_ae_eq_trialKernel D hρ q,terminalForest_native_ae hρ q l] with z hz h
    let _ := kernel_markov (trialCompleted D hρ) D.profile.val q (.leaf (x ::ₘ 0)) ()
    let _ := forestKernel_markov (trialCompleted D hρ) D.profile.val q (leafSideForest l) (leafSideClocks l)
    let _ : IsMarkovKernel (terminalKernel D q) := vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ q
    let _ := terminalForest_markov D q l
    change (kernel (trialCompleted D hρ) D.profile.val q (.leaf (x ::ₘ 0)) () ×ₖ forestKernel
      (trialCompleted D hρ) D.profile.val q (leafSideForest l) (leafSideClocks l)) (trialState D hρ q z) =
        (terminalKernel D q ×ₖ terminalForest D q l) (standardSKMarkedCompression z)
    rw [Kernel.prod_apply,Kernel.prod_apply,h]
    change (nativeTerminal D hρ q (trialState D hρ q z)).prod _ = _
    rw [hz]
termination_by structural l

end
end SKSharp.Heat
