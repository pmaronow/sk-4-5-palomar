module
public import ShortMixedScalarAtom
public import EnergySpineTrialRead
public import EnergyThermalWeight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape CompactRow Cavity MarkedNames Thermal SKSharp.Scalar SKSharp.Energy

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} [Fintype O] {n : ℕ}

def rawPrefixRead (D : Trial) (S : Spine (Name O)) (G : (O → Configuration D.N) → ℝ)
    (ω : Sample D) : ℝ :=
  ∫ z, G (fun o => S.readSide z (.inl o)) ∂S.trialSideKernel D ω

omit [Fintype O] in
theorem rawPrefixRead_measurable (D : Trial) (S : Spine (Name O)) (G : (O → Configuration D.N) → ℝ) :
    Measurable (rawPrefixRead D S G) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := S.trialSideKernel_markov D
  exact (measurable_of_finite
    (fun z : Spine.SideOutcome D.N S => G (fun o => S.readSide z (.inl o)))).stronglyMeasurable.integral_kernel.measurable

omit [Fintype O] in
theorem rawPrefixRead_adapted (D : Trial) (p : Level) (S : Spine (Name O)) (hS : S.ordered 0)
    (hp : S.cut 0≤p) (G : (O → Configuration D.N) → ℝ) :
    Measurable[Path.past D p] (fun ω : Path.Point D => rawPrefixRead D S G ω) :=
  S.trialSideRead_adapted D p 0 hS hp (fun z => G (fun o => S.readSide z (.inl o)))

omit [Fintype O] in
theorem rawPrefixRead_bound (D : Trial) (S : Spine (Name O)) (G : (O → Configuration D.N) → ℝ)
    {C : ℝ} (hG : ∀ x, ‖G x‖≤C) (ω : Path.Point D) : ‖rawPrefixRead D S G ω‖≤C := by
  let _ := S.trialSideKernel_markov D
  simpa only [rawPrefixRead,probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ := S.trialSideKernel D ω) (.of_forall (fun z => hG (fun o => S.readSide z (.inl o)))))

omit [Fintype O] in
theorem rawPrefixRead_memLp_top (D : Trial) (S : Spine (Name O)) (G : (O → Configuration D.N) → ℝ)
    {C : ℝ} (hG : ∀ x, ‖G x‖≤C) : MemLp (fun ω : Path.Point D => rawPrefixRead D S G ω) ⊤ (Path.law D) :=
  MemLp.of_bound ((rawPrefixRead_measurable D S G).comp (Path.measurable_sample D)).aestronglyMeasurable C
    (.of_forall (rawPrefixRead_bound D S G hG))

def rawDrawThermal (D : Trial) (p : Level) (ω : Sample D) : ℝ :=
  ∫ z : Configuration D.N × Configuration D.N,
    (overlap D.N z.1 z.2 - selfOverlap D p ω)^2 ∂(terminalKernel D p ω).prod (terminalKernel D p ω)

theorem rawDrawThermal_measurable (D : Trial) (p : Level) : Measurable (rawDrawThermal D p) := by
  let F := fun z : Sample D × (Configuration D.N × Configuration D.N) =>
    (overlap D.N z.2.1 z.2.2-selfOverlap D p z.1)^2
  let K := terminalKernel D p ×ₖ terminalKernel D p
  let _ : IsMarkovKernel (terminalKernel D p) := vectorConditionalTerminalSpinKernel_markov
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) p
  have hF : Measurable F :=
    (((measurable_of_finite (fun z : Configuration D.N × Configuration D.N => overlap D.N z.1 z.2)).comp
      measurable_snd).sub ((measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) p).comp
      measurable_fst)).pow_const 2
  have hG := (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  have he (ω : Sample D) : (∫ σ,F (ω,σ) ∂K ω)=rawDrawThermal D p ω := by
    unfold K rawDrawThermal
    rw [Kernel.prod_apply]
  simp_rw [he] at hG
  exact hG

theorem rawDrawThermal_eq_ae (D : Trial) (p : Level) :
    ∀ᵐ ω : Sample D ∂physicalLaw D, drawThermal D p ω=rawDrawThermal D p ω := by
  filter_upwards [Path.draw_native D p] with ω hω
  unfold drawThermal rawDrawThermal
  rw [hω]

omit [Fintype O] in
theorem twicePrefixPredictor_path (D : Trial) (ht : 0<D.ρ) (p : Level) (S : Spine (Name O)) (hS : S.sideOrdered)
    (G : (O → Configuration D.N) → ℝ) :
    twicePrefixPredictor D ht p S G =
      ∫ ω, rawPrefixRead D S G ω*(centeredSelf D p ω)^2 ∂Path.law D := by
  let M := trialCompleted D ht
  let μ := D.profile.val
  let h := fun ω : AnisotropicDisorderBrownianSample D.N =>
    S.prefixRead D ht (fun z => G (fun o => S.readSide z (.inl o))) ω*
      (nativeForkPredictor D ht p (anisotropicNativeObservation M μ p ω))^2
  let g := fun ω : Sample D => rawPrefixRead D S G ω*(centeredSelf D p ω)^2
  have hg : Measurable g := (rawPrefixRead_measurable D S G).mul
    (((measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) p).sub measurable_const).pow_const 2)
  have hh : Measurable h := (S.prefixRead_measurable D ht _).mul
    (((nativePairRead_measurable D ht p _).comp (measurable_anisotropicNativeObservation M μ p)).pow_const 2)
  calc
    _ = ∫ ω, h ω ∂anisotropicMeasureSampleLaw M μ D.s := rfl
    _ = ∫ ω : Sample D, g ω ∂physicalLaw D := by
      rw [← (measurePreserving_anisotropicMeasureSpinPathLaw_fst M μ D.s).map_eq,← trialNativeLaw_compression D ht,
        integral_map measurable_fst.aemeasurable hh.aestronglyMeasurable,
        integral_map measurable_standardSKMarkedCompression.aemeasurable hg.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [nativeForkPredictor_ae D ht p] with z hZ
      have hz := S.trialSideKernel_completed D ht hS z
      change S.prefixRead D ht (fun y => G (fun o => S.readSide y (.inl o))) z.1*
          (nativeForkPredictor D ht p (trialState D ht p z))^2=g (standardSKMarkedCompression z)
      rw [hZ]
      unfold g rawPrefixRead Spine.prefixRead
      rw [hz]
    _ = _ := (integral_measure_completion (physicalLaw D) g hg).symm

omit [Fintype O] in
theorem twicePrefixThermal_path (D : Trial) (ht : 0<D.ρ) (p : Level) (S : Spine (Name O)) (hS : S.sideOrdered)
    (G : (O → Configuration D.N) → ℝ) :
    twicePrefixThermal D ht p S G =
      ∫ ω, rawPrefixRead D S (fun x => |G x|) ω*drawThermal D p ω ∂Path.law D := by
  let M := trialCompleted D ht
  let μ := D.profile.val
  let h := fun ω : AnisotropicDisorderBrownianSample D.N =>
    S.prefixRead D ht (fun z => |G (fun o => S.readSide z (.inl o))|) ω*
      nativeForkVariance D ht p (anisotropicNativeObservation M μ p ω)
  let g := fun ω : Sample D => rawPrefixRead D S (fun x => |G x|) ω*rawDrawThermal D p ω
  have hg : Measurable g :=
    (rawPrefixRead_measurable D S (fun x => |G x|)).mul (rawDrawThermal_measurable D p)
  have hh : Measurable h := (S.prefixRead_measurable D ht _).mul
    ((nativeForkVariance_measurable D ht p).comp (measurable_anisotropicNativeObservation M μ p))
  have hRaw : (∫ ω : Path.Point D, rawPrefixRead D S (fun x => |G x|) ω*drawThermal D p ω ∂Path.law D)
      = ∫ ω : Sample D, g ω ∂physicalLaw D := by
    rw [← integral_measure_completion (physicalLaw D) g hg]
    apply integral_congr_ae
    change ∀ᵐ ω : Sample D ∂physicalLaw D, _
    filter_upwards [rawDrawThermal_eq_ae D p] with ω hω
    dsimp only [g]
    rw [hω]
  rw [hRaw]
  change (∫ ω, h ω ∂anisotropicMeasureSampleLaw M μ D.s)=∫ ω, g ω ∂physicalLaw D
  rw [← (measurePreserving_anisotropicMeasureSpinPathLaw_fst M μ D.s).map_eq,← trialNativeLaw_compression D ht,
    integral_map measurable_fst.aemeasurable hh.aestronglyMeasurable,
    integral_map measurable_standardSKMarkedCompression.aemeasurable hg.aestronglyMeasurable]
  apply integral_congr_ae
  have hMP : MeasurePreserving standardSKMarkedCompression (trialNativeLaw D ht) (physicalLaw D) :=
    ⟨measurable_standardSKMarkedCompression,trialNativeLaw_compression D ht⟩
  filter_upwards [nativeForkVariance_ae D ht p,
    hMP.quasiMeasurePreserving.ae (rawDrawThermal_eq_ae D p)] with z hZ hTh
  have hz := S.trialSideKernel_completed D ht hS z
  change S.prefixRead D ht (fun y => |G (fun o => S.readSide y (.inl o))|) z.1*
      nativeForkVariance D ht p (trialState D ht p z)=g (standardSKMarkedCompression z)
  rw [hZ,hTh]
  unfold g rawPrefixRead Spine.prefixRead
  rw [hz]

end
end SKSharp.Heat.Sites
