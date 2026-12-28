module
public import EnergyActiveRawArm

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

variable {Λ : Type} [MeasurableSpace Λ] [Fintype Λ] [MeasurableSingletonClass Λ]

def detachedPayoff (D : Trial) (p : Level) (U : Option Level) (K : Kernel (Sample D) Λ)
    (e : Λ → Configuration D.N) (H : Λ → ℝ) (g : ℝ) (ω : Path.Point D) : ℝ :=
  ∫ v, (H v-(∫ u, H u ∂K ω)) *
    (∫ z : SpinPair D × SpinPair D,
      (QuantitativePaper.overlap D.N z.1.1 z.2.2-QuantitativePaper.overlap D.N z.2.1 z.2.2) *
        (QuantitativePaper.overlap D.N z.1.2 (e v)-g)
        ∂(rawActiveArm D p U ω).prod ((Path.draw D p ω).prod (Path.draw D p ω))) ∂K ω

theorem detachedPayoff_eq (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (t p : Level)
    (U : Option Level) (hU : ∀ u ∈ U, p ≤ u)
    (K : Kernel (Sample D) Λ) [IsMarkovKernel K] (e : Λ → Configuration D.N) (H : Λ → ℝ)
    (hK : ∀ᵐ ω ∂Path.law D, (K ω).map e = Path.draw D t ω) (g : ℝ) :
    detachedPayoff D p U K e H g =ᵐ[Path.law D] fun ω =>
      ⟪Path.x D p ω,matrixOp (rawArmMatrix D p U ω) (detachedExterior D t K e H ω)⟫_ℝ := by
  let _ := rawActiveArm_markov D p U
  have h := detached_centered_response D hρ t p K e H hK (rawActiveArm D p U)
    (rawActiveArm_old_unitMean D hρ p U hU) g
  filter_upwards [h, rawActiveArm_covariance D hN hρ p U hU] with ω hw hm
  change detachedPayoff D p U K e H g ω =
    ⟪Path.x D p ω,matrixOp (activeCovariance D (rawActiveArm D p U ω) (Path.x D p ω))
      (detachedExterior D t K e H ω)⟫_ℝ at hw
  change activeCovariance D (rawActiveArm D p U ω) (Path.x D p ω) = rawArmMatrix D p U ω at hm
  rwa [hm] at hw

theorem detachedPayoff_majorant {T : Type*} [MeasurableSpace T] {χ : Measure T}
    (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (t r p : T → Level)
    (U : T → Option Level) (hU : ∀ z, ∀ u ∈ U z, p z ≤ u)
    (K : T → Kernel (Sample D) Λ) (hMk : ∀ z, IsMarkovKernel (K z))
    (e : T → Λ → Configuration D.N) (H : T → Λ → ℝ) (w : ℝ) (j : ℕ)
    (hK : ∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, (K z ω).map (e z) = Path.draw D (t z) ω)
    (hSq : ∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, (∫ u, (H z u)^2 ∂K z ω) =
      (Path.law D)[Path.sidePair D (r z) w (2*j)|Path.past D (t z)] ω)
    (g : T → ℝ) (W : T → Path.Point D → ℝ)
    (hW : ∀ᵐ z ∂χ, MemLp (W z) ⊤ (Path.law D)) {J V₀ : ℝ}
    (hJ : Moving.Majorant χ (fun z => SKUpper.longitudinal D (p z)) J)
    (hV : Moving.Majorant χ (fun z => ∫ ω, pairArmTrace D (t z) (r z) (p z) w j (W z) ω ∂Path.law D) V₀) :
    Moving.Majorant χ (fun z => |∫ ω, W z ω*detachedPayoff D (p z) (U z) (K z) (e z) (H z) (g z) ω ∂Path.law D|)
      (Real.sqrt J*Real.sqrt V₀) := by
  refine (detachedArm_majorant D hN hρ t r p K hMk e H w j hK hSq (fun z => rawArmMatrix D (p z) (U z))
    W (.of_forall fun z => rawArmMatrix_order D hN hρ (p z) (U z) (hU z)) hW hJ hV).mono ?_
  filter_upwards [hK] with z hk
  let _ := hMk z
  have hz := detachedPayoff_eq D hN hρ (t z) (p z) (U z) (hU z) (K z) (e z) (H z) hk (g z)
  apply le_of_eq
  congr 1
  exact integral_congr_ae (hz.mono fun ω hw => congrArg (fun v : ℝ => W z ω*v) hw)

end
end SKSharp.Energy
