module
public import LowerBranchTail
public import EnergyRootConditional

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology ENNReal
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem kernel_condExp_of_events {Ω B E : Type*} {m₀ m : MeasurableSpace Ω}
    [MeasurableSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : @Measure Ω m₀) [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    (K : @Kernel Ω B m inferInstance) [IsMarkovKernel K] {Y : Ω → B}
    (hY : Measurable[m₀] Y)
    (hevent : ∀ (A : Set B), MeasurableSet A →
      (fun z => (K z).real A) =ᵐ[μ] μ[(fun z => A.indicator (fun _ => (1 : ℝ)) (Y z)) | m])
    {f : B → E} (hf : StronglyMeasurable f) {L : ℝ} (hL : ∀ x, ‖f x‖ ≤ L) :
    (fun z => ∫ x, f x ∂K z) =ᵐ[μ] μ[(fun z => f (Y z)) | m] := by
  let K₀ : @Kernel Ω B m₀ inferInstance := K.comap id (measurable_id'' hm)
  let : MeasurableSpace Ω := m₀
  have hF : Integrable (fun z => f (Y z)) μ :=
    Integrable.of_bound (hf.comp_measurable hY).aestronglyMeasurable L (.of_forall fun z => hL (Y z))
  have hg := hf.integral_kernel (κ := K)
  have hgI : Integrable (fun z => ∫ x, f x ∂K z) μ := by
    refine Integrable.of_bound (hg.mono hm).aestronglyMeasurable L (.of_forall fun z => ?_)
    simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ:=K z) (.of_forall hL))
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hF (fun _ _ _ => hgI.integrableOn)
    (fun s hs _ => ?_) hg.aestronglyMeasurable
  have hlaw : K₀ ∘ₘ (μ.restrict s) = (μ.restrict s).map Y := by
    ext A hA
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [Measure.bind_apply hA K₀.aemeasurable, Measure.map_apply hY hA,
      ← integral_toReal (K₀.measurable_coe hA).aemeasurable
        (.of_forall fun z => measure_lt_top (K₀ z) A)]
    have hInd : (fun z => A.indicator (fun _ => (1 : ℝ)) (Y z)) =
        (Y ⁻¹' A).indicator (fun _ => (1 : ℝ)) := rfl
    have hIndInt : Integrable ((Y ⁻¹' A).indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const _).indicator (hY hA)
    change (∫ z in s, (K z).real A ∂μ) = _
    rw [setIntegral_congr_ae (hm s hs) ((hevent A hA).mono fun _ h _ => h),
      hInd,setIntegral_condExp hm hIndInt hs,integral_indicator_const 1 (hY hA),
      smul_eq_mul,mul_one,Measure.real]
  have hInt : Integrable f (K₀ ∘ₘ (μ.restrict s)) := Integrable.of_bound hf.aestronglyMeasurable L (.of_forall hL)
  calc
    _ = ∫ x, f x ∂(K₀ ∘ₘ (μ.restrict s)) := by
      rw [Measure.comp_eq_comp_const_apply] at hInt ⊢
      rw [Kernel.integral_comp hInt,Kernel.const_apply]
      rfl
    _ = _ := by rw [hlaw,integral_map hY.aemeasurable hf.aestronglyMeasurable]

theorem physicalBranchRecord_measurable (D : Trial) (r : Level) :
    Measurable (physicalBranchRecord D r) :=
  ((measurable_vectorMeasureJointState D.profile.val D.β (oldTime D) (oldTimeBound D)
    (r:ℝ).toNNReal).comp measurable_fst).prodMk measurable_snd

theorem branchEntrance_observed (D : Trial) (q : Level) :
    Measurable[observedPast D q] (fun z => (physicalBranchRecord D q z).1) := by
  refine (Measurable.of_comap_le le_sup_left).prodMk (Measurable.of_comap_le ?_)
  apply le_trans _ le_sup_right
  exact le_iSup (fun r : {r : Level // r ≤ q} =>
    MeasurableSpace.comap (fun z : Sample D => (physicalBranchRecord D r.val z).1.2)
      inferInstance) ⟨q,le_rfl⟩

theorem branchKernel_observed (D : Trial) (q r : Level) :
    Measurable[observedPast D q] (fun z => momentBranchKernel D q r z) := by
  unfold momentBranchKernel
  simp only [Kernel.comap_apply]
  exact (Kernel.measurable _).comp (branchEntrance_observed D q)

theorem branchIntegral_eq_condExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {q r : Level} (hqr : q ≤ r)
    {f : MomentBranch D → E} (hf : StronglyMeasurable f) {L : ℝ} (hL : ∀ x, ‖f x‖ ≤ L) :
    (fun ω : Path.Point D => ∫ x, f x ∂momentBranchKernel D q r ω) =ᵐ[Path.law D]
      (Path.law D)[(fun ω => f (physicalBranchRecord D r ω)) | Path.past D q] := by
  let P := Path.law D
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have hO : observedPast D q ≤ Path.past D q := by
    rw [(native.spin.1 D hN hρ).1 q]
    exact rawPast_le D hN hρ q
  have hkMeas : Measurable[Path.past D q] (fun z : Path.Point D => momentBranchKernel D q r z) :=
    (branchKernel_observed D q r).mono hO le_rfl
  let K : @Kernel (Path.Point D) (MomentBranch D) (Path.past D q) inferInstance :=
    @Kernel.mk (Path.Point D) (MomentBranch D) (Path.past D q) inferInstance
      (fun z => momentBranchKernel D q r z) hkMeas
  obtain ⟨hKraw,hR⟩ := Path.forkEntrance D hN hρ q r hqr
  let : IsMarkovKernel (momentBranchKernel D q r) := hKraw
  let : IsMarkovKernel K := ⟨fun z => inferInstanceAs (IsProbabilityMeasure (momentBranchKernel D q r z))⟩
  let Y : Path.Point D → MomentBranch D := fun z => physicalBranchRecord D r z
  have hY : Measurable Y := (physicalBranchRecord_measurable D r).comp (Path.measurable_sample D)
  change (fun ω => ∫ x, f x ∂K ω) =ᵐ[P] P[(fun z => f (Y z))|Path.past D q]
  refine kernel_condExp_of_events P (Path.pastLe hN hρ q) K hY ?_ hf hL
  exact fun A hA => (hR A hA).2

end
end SKSharp.Energy
