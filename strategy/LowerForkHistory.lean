module
public import LowerForkTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped ENNReal

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1400000

def entranceState (D : Trial) (q : Level) (ω : Sample D) : VectorState D.N :=
  (ω.1.1,vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q:ℝ).toNNReal ω.1)

theorem entranceState_past (D : Trial) (q : Level) :
    Measurable[observedPast D q] (entranceState D q) := by
  let d := fun ω : Sample D => ω.1.1
  let x := fun ω : Sample D => vectorMeasureState D.profile.val D.β
    (oldTime D) (oldTimeBound D) (q:ℝ).toNNReal ω.1
  have hd : Measurable[observedPast D q] d := by
    exact (comap_measurable d).mono le_sup_left le_rfl
  have hx : Measurable[observedPast D q] x := by
    apply (comap_measurable x).mono _ le_rfl
    apply le_sup_of_le_right
    exact le_iSup (fun r : {r : Level // r ≤ q} => MeasurableSpace.comap
      (fun ω : Sample D => vectorMeasureState D.profile.val D.β
        (oldTime D) (oldTimeBound D) (r.val:ℝ).toNNReal ω.1) inferInstance) ⟨q,le_rfl⟩
  exact hd.prodMk hx

theorem entranceState_measurable (D : Trial) (q : Level) : Measurable (entranceState D q) := by
  have ht : Measurable (fun ω : Sample D => ((q:ℝ).toNNReal,ω.1)) :=
    measurable_const.prodMk measurable_fst
  have hs := (measurable_uncurry_vectorMeasureState (n:=D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D)).comp ht
  have hcoord : Measurable (fun ω : Sample D => ω.1.1) := measurable_fst.fst
  have hstate : Measurable (fun ω : Sample D => vectorMeasureState D.profile.val D.β
      (oldTime D) (oldTimeBound D) (q:ℝ).toNNReal ω.1) := by
    simpa only [Function.comp_def,Function.uncurry] using hs
  exact hcoord.prodMk hstate

theorem physicalBranchRecord_measurable (D : Trial) (b : Level) : Measurable (physicalBranchRecord D b) :=
  (entranceState_measurable D b).prodMk measurable_snd

theorem forkHistory_map {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {a b : Level} (hab : a ≤ b)
    (F : MomentBranch D × MomentBranch D → MomentBranch D) (hF : Measurable F)
    (hmap : ∀ ω, (((momentBranchKernel D a b ×ₖ momentBranchKernel D a b) ω).map F) =
      momentBranchKernel D a b ω) :
    (momentForkLaw D a b).map (fun z => (entranceState D a z.1,F z.2)) =
      (physicalLaw D).map (fun ω => (entranceState D a ω,physicalBranchRecord D b ω)) := by
  let P := physicalLaw D
  let K := momentBranchKernel D a b
  let X := entranceState D a
  let Y := physicalBranchRecord D b
  have hP : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hK : IsMarkovKernel K := (forkEntrance D hN hρ a b hab).1
  have : IsProbabilityMeasure (momentForkLaw D a b) := by unfold momentForkLaw; infer_instance
  have hX : Measurable X := entranceState_measurable D a
  have hY : Measurable Y := physicalBranchRecord_measurable D b
  have hm : observedPast D a ≤ (inferInstance : MeasurableSpace (Sample D)) := by
    rw [(native.spin.1 D hN hρ).1 a]
    exact vectorSpinPast_le D.N (a:ℝ).toNNReal
  apply Measure.ext_prod
  intro A B hA hB
  let E := X ⁻¹' A
  let V := Y ⁻¹' B
  have hE := hX hA
  have hEa : MeasurableSet[observedPast D a] E := entranceState_past D a hA
  have hV := hY hB
  have hLm : Measurable (fun z : Sample D × (MomentBranch D × MomentBranch D) => (X z.1,F z.2)) :=
    (hX.comp measurable_fst).prodMk (hF.comp measurable_snd)
  change ((momentForkLaw D a b).map (fun z => (X z.1,F z.2))) (A ×ˢ B) =
    (P.map (fun ω => (X ω,Y ω))) (A ×ˢ B)
  rw [Measure.map_apply hLm (hA.prod hB),Measure.map_apply (hX.prodMk hY) (hA.prod hB)]
  change (P ⊗ₘ (K ×ₖ K)) (E ×ˢ (F ⁻¹' B)) = P (E ∩ V)
  rw [Measure.compProd_apply_prod hE (hF hB)]
  have hKB (ω : Sample D) : (K ×ₖ K) ω (F ⁻¹' B) = K ω B := by
    rw [← Measure.map_apply hF hB,hmap]
  simp_rw [hKB]
  let φ (ω : Sample D) := (K ω).real B
  let ψ (ω : Sample D) := V.indicator (fun _ => (1:ℝ)) ω
  have hφ0 (ω : Sample D) : 0 ≤ φ ω := ENNReal.toReal_nonneg
  have hφm : Measurable φ := (K.measurable_coe hB).ennreal_toReal
  have hφi : Integrable φ P :=
    Integrable.of_bound hφm.aestronglyMeasurable 1 (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hφ0 ω)]
      exact measureReal_le_one)
  have hψi : Integrable ψ P := (integrable_const 1).indicator hV
  have hrece := ((forkEntrance D hN hρ a b hab).2 B hB).1
  have heq : (fun z : Sample D => B.indicator (fun _ => (1:ℝ)) (Y z)) = ψ := by
    funext ω
    change B.indicator (fun _ => (1:ℝ)) (Y ω) = V.indicator (fun _ => (1:ℝ)) ω
    by_cases hv : ω ∈ V
    · exact (indicator_of_mem (show Y ω ∈ B from hv) _).trans (indicator_of_mem hv (fun _ : Sample D => (1:ℝ))).symm
    · exact (indicator_of_notMem (show Y ω ∉ B from hv) _).trans (indicator_of_notMem hv (fun _ : Sample D => (1:ℝ))).symm
  rw [heq] at hrece
  have hInt : (∫ ω in E, φ ω ∂P) = (P (E ∩ V)).toReal := by
    calc
      _ = ∫ ω in E, P[ψ | observedPast D a] ω ∂P := integral_congr_ae (ae_restrict_of_ae hrece)
      _ = ∫ ω in E, ψ ω ∂P := setIntegral_condExp hm hψi hEa
      _ = _ := by
        change (∫ ω in E, V.indicator (fun _ => (1:ℝ)) ω ∂P) = _
        rw [integral_indicator hV,Measure.restrict_restrict hV,integral_const,smul_eq_mul,mul_one,
          measureReal_def,Measure.restrict_apply_univ,inter_comm]
  have hl : (∫⁻ ω in E, K ω B ∂P) = ENNReal.ofReal (∫ ω in E, φ ω ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hφi.integrableOn (.of_forall hφ0)]
    refine lintegral_congr fun ω => ?_
    exact (ENNReal.ofReal_toReal (measure_ne_top (K ω) B)).symm
  rw [hl,hInt,ENNReal.ofReal_toReal (measure_ne_top P _)]

theorem forkHistory_first {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {a b : Level} (hab : a ≤ b) :
    (momentForkLaw D a b).map (fun z => (entranceState D a z.1,z.2.1)) =
      (physicalLaw D).map (fun ω => (entranceState D a ω,physicalBranchRecord D b ω)) := by
  have hk : IsMarkovKernel (momentBranchKernel D a b) := (forkEntrance D hN hρ a b hab).1
  exact forkHistory_map hN hρ hab Prod.fst measurable_fst (fun ω => by rw [Kernel.prod_apply]; simp)

theorem forkHistory_second {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {a b : Level} (hab : a ≤ b) :
    (momentForkLaw D a b).map (fun z => (entranceState D a z.1,z.2.2)) =
      (physicalLaw D).map (fun ω => (entranceState D a ω,physicalBranchRecord D b ω)) := by
  have hk : IsMarkovKernel (momentBranchKernel D a b) := (forkEntrance D hN hρ a b hab).1
  exact forkHistory_map hN hρ hab Prod.snd measurable_snd (fun ω => by rw [Kernel.prod_apply]; simp)

end
end SKSharp.Path
