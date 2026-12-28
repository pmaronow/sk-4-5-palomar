module
public import EnergyWeakScore
public import EnergyCross

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

def markedFuture (D : Trial) (q : Level) (ω : Sample D) : ℝ :=
  ∫ u : Level, if q<u then markedCross D q u ω else 0 ∂(D.profile.val : Measure Level)

def physicalDrift (D : Trial) (q : Level) (ω : Sample D) : ℝ :=
  2*clockMass D.N D.β D.ρ*(cdf D q*Path.innovation D q ω+markedFuture D q ω)-traceRate D q ω

theorem traceRate_eq_rawHessian (D : Trial) (q : Level) (ω : Sample D) :
    traceRate D q ω = fieldSpeed D.β D.ρ/(D.N:ℝ)*vectorHessianHilbertSquare (rawHessian D q ω) := by
  unfold traceRate spinHessian
  rw [vectorMeasureHessianMatrix_trace_square]
  rfl

theorem measureScoreDrift_physical (D : Trial) (q : Level) (ω : Sample D) :
    measureScoreDrift D.profile.val D.β (oldTime D) (oldTimeBound D) q ω = physicalDrift D q ω := by
  let μ := D.profile.val
  let t := oldTime D
  let ht := oldTimeBound D
  let R := fun r : Level => measureRawResidual μ D.β t ht r ω
  let K := rawHessian D q ω
  let G := fun u : Level => if q<u then R u else 0
  let S := measureWeightedResidual μ D.β t ht q ω
  let L := (innerSL ℝ (R q)).comp K
  have hN : (D.N:ℝ) ≠ 0 := (Nat.cast_pos.mpr D.positiveSize).ne'
  let E : Level → Level × Sample D := fun u => (u,ω)
  have hE : Measurable E := measurable_id.prodMk measurable_const
  let M := fun p : Level × Sample D => measureRawResidual μ D.β t ht p.1 p.2
  have hM : Measurable M := measurable_uncurry_measureRawResidual μ D.β t ht
  have hR : Measurable R := hM.comp hE
  have hG : Measurable G := Measurable.ite (measurableSet_lt measurable_const measurable_id) hR measurable_const
  have hi : Integrable G (μ : Measure Level) := Integrable.of_bound hG.aestronglyMeasurable
    (2*Real.sqrt (D.N:ℝ)) (.of_forall fun u => by
      change ‖if q<u then R u else 0‖ ≤ _
      split_ifs
      · exact measureRawResidual_bound μ D.β t ht u ω
      · simp)
  have hL (u : Level) : L (R u) = (D.N:ℝ)^2*markedCross D q u ω := by
    rw [markedCross_raw]
    change ⟪R q,K (R u)⟫_ℝ = (D.N:ℝ)^2*(⟪R q,K (R u)⟫_ℝ/(D.N:ℝ)^2)
    field_simp
  have hG' : (∫ u, L (G u) ∂(μ : Measure Level)) = (D.N:ℝ)^2*markedFuture D q ω := by
    unfold markedFuture
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun u => by
      by_cases hu : q<u
      · simp only [G,hu,ite_true,hL]
      · simp only [G,hu,ite_false,map_zero,mul_zero]
  have hS : L S = (D.N:ℝ)^2*(cdf D q*Path.innovation D q ω+markedFuture D q ω) := by
    change L (Paper.parisiCDF μ q • R q + ∫ u, G u ∂(μ : Measure Level)) = _
    rw [map_add,map_smul,hL,markedCross_diag,← L.integral_comp_comm hi,hG',smul_eq_mul]
    change cdf D q*((D.N:ℝ)^2*Path.innovation D q ω)+(D.N:ℝ)^2*markedFuture D q ω = _
    ring
  rw [measureScoreDrift_formula]
  change ((1-t)*D.β^2)/(D.N:ℝ)*(2*L S-vectorHessianHilbertSquare K) = _
  rw [hS,physicalDrift,traceRate_eq_rawHessian]
  unfold t clockMass fieldSpeed oldTime K
  field_simp
  ring

theorem integral_measure_completion {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (F : Ω → ℝ) (hF : Measurable F) :
    (∫ z : NullMeasurableSpace Ω Q, F z ∂Q.completion) = ∫ z,F z ∂Q := by
  let e : NullMeasurableSpace Ω Q → Ω := fun z => z
  have hm : Measurable e := fun _ h => h.nullMeasurableSet
  have he : Q.completion.map e = Q := by
    ext E hE
    rw [Measure.map_apply hm hE]
    rfl
  have hM : AEStronglyMeasurable F (Q.completion.map e) := he.symm ▸ hF.aestronglyMeasurable
  exact (integral_map hm.aemeasurable hM).symm.trans (by rw [he])

theorem physical_weakScore (D : Trial) (hρ : 0 < D.ρ) (p q : Level) (hpq : p ≤ q)
    (H : Sample D → ℝ) (B : ℝ) (hB : ∀ z, ‖H z‖ ≤ B)
    (hH : ∀ σ : Configuration D.N, Measurable[vectorBrownianFiltration D.N (p:ℝ).toNNReal] (fun ω => H (ω,σ))) :
    (∫ ω : Path.Point D, H ω*(scoreStar D q ω-scoreStar D p ω) ∂Path.law D) =
    ∫ ω : Path.Point D, H ω*(∫ x in (p:ℝ)..(q:ℝ), physicalDrift D (projIcc 0 1 zero_le_one x) ω) ∂Path.law D := by
  let μ := D.profile.val
  let t := oldTime D
  let ht := oldTime_strict D hρ
  let C := max B 1
  let W := fun z : Sample D => H z/C
  let e := projIcc (0:ℝ) 1 zero_le_one
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hW (z : Sample D) : ‖W z‖ ≤ 1 := by
    change ‖H z / C‖ ≤ _
    rw [norm_div,Real.norm_of_nonneg hC.le,div_le_one hC]
    exact (hB z).trans (le_max_left _ _)
  have hWm (σ : Configuration D.N) :
      Measurable[vectorBrownianFiltration D.N (p:ℝ).toNNReal] (fun ω => W (ω,σ)) := (hH σ).div_const _
  have h := measure_weakScore μ D.β t D.s D.positiveBeta.ne' ht p q hpq W hW hWm
  have hmH : Measurable H := measurable_from_prod_countable_left fun σ =>
    (hH σ).mono ((vectorBrownianFiltration D.N).le _) le_rfl
  have hL : Measurable (fun ω : Sample D => H ω*(scoreStar D q ω-scoreStar D p ω)) := by
    simp_rw [Path.scoreStar_eq,spinScore]
    exact hmH.mul (((measurable_vectorMeasureOverlapScore _ _ _ _ _).const_mul 2).sub
      ((measurable_vectorMeasureOverlapScore _ _ _ _ _).const_mul 2))
  have hR : Measurable (fun ω : Sample D => H ω*(∫ x in (p:ℝ)..(q:ℝ),physicalDrift D (e x) ω)) := by
    simp_rw [← measureScoreDrift_physical,intervalIntegral.integral_of_le hpq]
    let F := fun z : ℝ × Sample D => measureScoreDrift μ D.β t (oldTimeBound D) (e z.1) z.2
    let T : ℝ × Sample D → Level × Sample D := Prod.map e id
    have he : Measurable e := continuous_projIcc.measurable
    have hT : Measurable T := he.prodMap measurable_id
    have hF₀ : Measurable ((Function.uncurry (measureScoreDrift μ D.β t (oldTimeBound D))) ∘ T) :=
      (measurable_uncurry_measureScoreDrift μ D.β t (oldTimeBound D)).comp hT
    have hF : Measurable F := hF₀
    exact hmH.mul hF.stronglyMeasurable.integral_prod_left'.measurable
  change (∫ ω : Path.Point D, H ω*(scoreStar D q ω-scoreStar D p ω) ∂Path.law D) =
    ∫ ω : Path.Point D,H ω*(∫ x in (p:ℝ)..(q:ℝ),physicalDrift D (e x) ω) ∂Path.law D
  rw [integral_measure_completion _ _ hL,integral_measure_completion _ _ hR]
  have heH (ω : Sample D) : H ω = C*W ω := by unfold W; field_simp
  conv_lhs =>
    arg 2
    intro ω
    rw [heH,Path.scoreStar_eq,Path.scoreStar_eq]
  conv_rhs =>
    arg 2
    intro ω
    rw [heH]
  simp only [mul_assoc,integral_const_mul,← measureScoreDrift_physical]
  exact congrArg (fun x : ℝ => C*x) h

end
end SKSharp.Energy
