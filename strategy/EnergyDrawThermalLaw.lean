module
public import EnergyThermalRank
public import EnergyThermalWeight

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 740000
set_option backward.isDefEq.respectTransparency false

def centeredLeaf (D : Trial) (q : Level) (z : Path.Branch D) : ℝ :=
  QuantitativePaper.overlap D.N z.1.2 z.2 - selfOverlap D q z.1

theorem selfOverlap_past (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) :
    Measurable[Path.past D q] (fun ω : Path.Point D => selfOverlap D q ω) := by
  let _ : MeasurableSpace (Path.Point D) := Path.past D q
  simp_rw [Path.selfOverlap_eq_normSq]
  exact (x_past D hN hρ q).norm.pow_const 2

theorem selfOverlap_bounds (D : Trial) (q : Level) (ω : Path.Point D) : selfOverlap D q ω ∈ Icc (0:ℝ) 1 := by
  rw [Path.selfOverlap_eq_normSq]
  exact ⟨sq_nonneg _,(pow_le_pow_left₀ (norm_nonneg _) (Path.meanNorm D q ω) 2).trans_eq (one_pow _)⟩

theorem centeredLeaf_bound (D : Trial) (q : Level) (ω : Path.Point D) (σ τ : Configuration D.N) :
    |QuantitativePaper.overlap D.N σ τ - selfOverlap D q ω| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (abs_vectorOverlap_le_one D.positiveSize σ τ)
    ((abs_of_nonneg (selfOverlap_bounds D q ω).1).trans_le (selfOverlap_bounds D q ω).2)).trans_eq (by norm_num))

theorem drawThermal_redraw (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) :
    drawThermal D q =ᵐ[Path.law D]
      (Path.law D)[(Path.read D q (fun z => (centeredLeaf D q z)^2))|Path.past D q] := by
  let F (τ : Configuration D.N) := fun z : Path.Branch D =>
    (QuantitativePaper.overlap D.N τ z.2 - selfOverlap D q z.1)^2
  let G := fun z : Path.Branch D => Path.read D q (F z.2) z.1
  have hG (τ : Configuration D.N) : StronglyMeasurable[Path.past D q] (fun ω => G (ω,τ)) := by
    refine Path.read_known hN hρ (le_rfl (a:=q)) (F:=F τ) (fun σ => ?_)
    let _ : MeasurableSpace (Path.Point D) := Path.past D q
    change Measurable (fun ω : Path.Point D => (QuantitativePaper.overlap D.N τ σ - selfOverlap D q ω)^2)
    exact (measurable_const.sub (selfOverlap_past D hN hρ q)).pow_const 2
  have hg (τ : Configuration D.N) : MemLp (fun ω => G (ω,τ)) ⊤ (Path.law D) := by
    refine MemLp.of_bound ((hG τ).mono (Path.pastLe hN hρ q)).aestronglyMeasurable 4 (.of_forall fun ω => ?_)
    simpa only [G,Path.read,probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ:=Path.draw D q ω) (.of_forall fun σ => by
        change ‖(QuantitativePaper.overlap D.N τ σ - selfOverlap D q ω)^2‖ ≤ 4
        rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (centeredLeaf_bound D q ω τ σ) 2).trans_eq (by norm_num)))
  have h := Path.redraw hN hρ (F:=G) hG hg
  have he : Path.read D q G = drawThermal D q := by
    funext ω
    let f := fun z : Configuration D.N × Configuration D.N =>
      (QuantitativePaper.overlap D.N z.1 z.2 - selfOverlap D q ω)^2
    change (∫ σ, ∫ τ, f (σ,τ) ∂Path.draw D q ω ∂Path.draw D q ω) =
      ∫ z, f z ∂(Path.draw D q ω).prod (Path.draw D q ω)
    exact (integral_prod f Integrable.of_finite).symm
  rw [he] at h
  exact h

theorem drawThermal_integral_eq (D : Trial) (q : Level) :
    (∫ ω, drawThermal D q ω ∂Path.law D) = physicalThermalSquare D q := by
  let F := fun z : Sample D × (Configuration D.N × Configuration D.N) =>
    (QuantitativePaper.overlap D.N z.2.1 z.2.2 - selfOverlap D q z.1)^2
  let K := terminalKernel D q ×ₖ terminalKernel D q
  let G := fun ω : Sample D => ∫ σ, F (ω,σ) ∂K ω
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (replicaLaw D q) := vectorConditionalReplicaLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have : IsMarkovKernel (terminalKernel D q) := vectorConditionalTerminalSpinKernel_markov
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  let f := fun σ : Configuration D.N × Configuration D.N => QuantitativePaper.overlap D.N σ.1 σ.2
  have hf : Measurable f := measurable_of_finite f
  have hfS : Measurable (fun z : Sample D × (Configuration D.N × Configuration D.N) => f z.2) := hf.comp measurable_snd
  have hs : Measurable (fun z : Sample D × (Configuration D.N × Configuration D.N) => selfOverlap D q z.1) :=
    (measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q).comp measurable_fst
  have hm : Measurable F := (hfS.sub hs).pow_const 2
  have hi : Integrable F (replicaLaw D q) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 4 (.of_forall fun z => ?_)
    dsimp only [F]
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (centeredLeaf_bound D q z.1 z.2.1 z.2.2) 2).trans_eq (by norm_num)
  have hG : Measurable G := (hm.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)).measurable
  have he : drawThermal D q =ᵐ[Path.law D] G := by
    have hD : ∀ᵐ ω ∂Path.law D, Path.draw D q ω = terminalKernel D q ω := Path.draw_native D q
    filter_upwards [hD] with ω hω
    unfold drawThermal G K
    rw [hω,Kernel.prod_apply]
  calc
    _ = ∫ ω, G ω ∂Path.law D := integral_congr_ae he
    _ = ∫ ω, G ω ∂physicalLaw D := Thermal.integralCompletion _ hG
    _ = _ := (Measure.integral_compProd (μ:=physicalLaw D) (κ:=K) hi).symm

end
end SKSharp.Energy
