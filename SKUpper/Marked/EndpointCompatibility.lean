module
public import SKUpper.Marked.Receiver
public import SKUpper.Definitions.Restarts

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter

namespace SKUpper.Marked

theorem compatibleContinuation_of_siblingProduct
    {Ω X A B : Type} [full : MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace B]
    (P : ProbabilityMeasure Ω) (old : Ω → X) (reveal : Ω → A) (future : Ω → B)
    (ho : Measurable old) (hr : Measurable reveal) (hf : Measurable future)
    (κs : Kernel X A) [IsMarkovKernel κs] (κf : Kernel X B) [IsMarkovKernel κf]
    (hjoint : (P : Measure Ω).map (fun w => (old w,reveal w,future w)) =
      (P : Measure Ω).map old ⊗ₘ (κs ×ₖ κf)) :
    CompatibleContinuation P (MeasurableSpace.comap old inferInstance)
      (MeasurableSpace.comap (fun w => (old w,reveal w)) inferInstance)
      future (fun w => κf (old w)) := by
  let μ := (P : Measure Ω)
  let E := fun w => (old w,reveal w)
  let κ := Kernel.prodMkRight A κf
  have hE : Measurable[full] E := ho.prodMk hr
  have hNM : (MeasurableSpace.comap old inferInstance) ≤ (MeasurableSpace.comap E inferInstance) :=
    MeasurableSpace.comap_le_comap_of_eq_comp Prod.fst measurable_fst rfl
  have hMF : (MeasurableSpace.comap E inferInstance) ≤ full := hE.comap_le
  have hOld : Measurable[(MeasurableSpace.comap old inferInstance)] old := comap_measurable _
  have hprod : κs ×ₖ κf = κs ⊗ₖ κ := by
    ext x s hs
    rw [Kernel.prod_apply' _ _ _ hs, Kernel.compProd_apply hs]
    rfl
  have hAssoc : μ.map (fun w => (E w,future w)) = (μ.map old ⊗ₘ κs) ⊗ₘ κ := by
    let e : X × (A × B) ≃ᵐ (X × A) × B := MeasurableEquiv.prodAssoc.symm
    have h := congrArg (fun ξ : Measure (X × (A × B)) => ξ.map e) hjoint
    rw [Measure.map_map e.measurable (ho.prodMk (hr.prodMk hf)), hprod] at h
    rw [show (e ∘ (fun w => (old w,reveal w,future w))) = (fun w => (E w,future w)) from rfl] at h
    simpa only [e, Measure.compProd_assoc] using h
  have hBase : μ.map E = μ.map old ⊗ₘ κs := by
    calc
      μ.map E = (μ.map (fun w => (E w,future w))).fst := by
        change _ = Measure.map Prod.fst (μ.map (fun w => (E w,future w)))
        rw [Measure.map_map measurable_fst (hE.prodMk hf)]
        rfl
      _ = _ := by rw [hAssoc, Measure.fst_compProd]
  have hUse : μ.map (fun w => (E w,future w)) = μ.map E ⊗ₘ κ :=
    hAssoc.trans (congrArg (fun ν => ν ⊗ₘ κ) hBase.symm)
  refine ⟨hNM,hMF,hf,κf.measurable.comp hOld,fun _ => inferInstance,?_⟩
  intro S hS
  let φ := S.indicator (fun _ : B => (1:ℝ))
  let Y := fun w => φ (future w)
  have hφ : Measurable φ := measurable_const.indicator hS
  have hY : Integrable Y μ := (integrable_const 1).mono' (hφ.comp hf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by
      by_cases hw : future w ∈ S <;> simp [Y, φ, hw])
  let κy := κ.map φ
  let _ : IsMarkovKernel κy := Kernel.IsMarkovKernel.map κ hφ
  have hJ : JointTerminalLaw μ E Y κy := by
    unfold JointTerminalLaw
    change μ.map (Prod.map id φ ∘ (fun w => (E w,future w))) = μ.map E ⊗ₘ κy
    rw [← Measure.map_map (measurable_id.prodMap hφ) (hE.prodMk hf), hUse,
      Measure.compProd_map hφ]
  have hEnl := condExp_of_jointTerminalLaw μ hE hY κy hJ
  have hMean (w : Ω) : (∫ r, r ∂κy (E w)) = (κf (old w)).real S := by
    rw [Kernel.map_apply _ hφ,
      integral_map (f := fun r : ℝ => r) hφ.aemeasurable measurable_id.aestronglyMeasurable]
    exact integral_indicator_one hS
  have hM : μ[Y | (MeasurableSpace.comap E inferInstance)] =ᵐ[μ] fun w => (κf (old w)).real S :=
    hEnl.trans (Filter.Eventually.of_forall hMean)
  have hNV : StronglyMeasurable[(MeasurableSpace.comap old inferInstance)] (fun w => (κf (old w)).real S) :=
    ((κf.measurable_coe hS).ennreal_toReal.comp hOld).stronglyMeasurable
  have hInt : Integrable (fun w => (κf (old w)).real S) μ :=
    integrable_condExp.congr hM
  have ht : μ[μ[Y | (MeasurableSpace.comap E inferInstance)] | (MeasurableSpace.comap old inferInstance)] =ᵐ[μ] μ[Y | (MeasurableSpace.comap old inferInstance)] :=
    condExp_condExp_of_le hNM hMF
  have hN : μ[Y | (MeasurableSpace.comap old inferInstance)] =ᵐ[μ] fun w => (κf (old w)).real S :=
    ht.symm.trans (condExp_congr_ae hM |>.trans
      (Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (hNM.trans hMF) hNV hInt)))
  simpa only [μ, E, Y, φ, Set.indicator] using And.intro hN hM

theorem compatibleContinuation_of_subfields {Ω Y : Type}
    [full : MeasurableSpace Ω] [MeasurableSpace Y]
    (P : ProbabilityMeasure Ω) (past enlarged past' enlarged' : MeasurableSpace Ω)
    (future : Ω → Y) (K : Ω → Measure Y)
    (h : @CompatibleContinuation Ω Y full _ P past enlarged future K)
    (hp : past' ≤ enlarged') (he : enlarged' ≤ enlarged) (hK : Measurable[past'] K) :
    @CompatibleContinuation Ω Y full _ P past' enlarged' future K := by
  classical
  obtain ⟨_,hfull,hFuture,_,hProb,hTests⟩ := h
  refine ⟨hp,he.trans hfull,hFuture,hK,hProb,?_⟩
  intro S hS
  let μ : Measure[full] Ω := @ProbabilityMeasure.toMeasure Ω full P
  let F := fun w => if future w ∈ S then (1:ℝ) else 0
  let B := fun w => (K w).real S
  have hRight : μ[F | enlarged] =ᵐ[μ] B := (hTests S hS).2
  have hi : Integrable B μ := integrable_condExp.congr hRight
  have hState : StronglyMeasurable[past'] B :=
    ((Measure.measurable_coe hS).ennreal_toReal.comp hK).stronglyMeasurable
  have hUnder (m : MeasurableSpace Ω) (hm₀ : past' ≤ m) (hm₁ : m ≤ enlarged) :
      μ[F | m] =ᵐ[μ] B :=
    (condExp_condExp_of_le hm₁ hfull).symm.trans
      ((condExp_congr_ae hRight).trans
        (.of_eq (condExp_of_stronglyMeasurable (hm₁.trans hfull) (hState.mono hm₀) hi)))
  exact ⟨hUnder past' le_rfl (hp.trans he),hUnder enlarged' hp he⟩

end SKUpper.Marked
