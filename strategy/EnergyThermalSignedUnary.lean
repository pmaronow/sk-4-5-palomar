module
public import EnergyThermalSignedWeighted

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Path SKSharp.Moving SKSharp.LowerFork
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 940000
set_option backward.isDefEq.respectTransparency false

theorem signedStageUnaryThermal {β η M₀ A₀ : ℝ} (hβ : 1 < β) (J : Core β)
    (hη : 0 < η) (hm : ShapeBound M₀) (hA₀ : 0 < A₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      let r := radius n
      let L := r*b^4
      let R := r/b^3
      ∀ D : Trial, D.N=n → D.β=β → D.ρ=r^2 → D.s=(r^4/b^10)/β →
      ∀ σ : Fin (countTiles J L) → Bool,
        Formula D.profile (J.spreadCDF D.s R) (tileLeft J L) L (1/b^11) σ →
        defect D ≤ A₀*R^2 →
      ∀ d : ℕ, (∀ i<d, r^10 < 1/(2:ℝ)^(i^3)) →
      ∀ {χ : Measure ℝ} [IsFiniteMeasure χ], χ ≤ volume →
        (∀ᵐ x ∂χ, x ∈ retainedRegion D J (tileLeft J L) L r η) →
      ∀ {u W : ℝ}, Sides.Stage r d u W →
      let p := translatedMark u
      Majorant χ (fun x => SKUpper.longitudinal D (p x)) (C*r^3) ∧
      Majorant χ (fun x => ∫ ω, V D (p x) ω ∂Path.law D) (C*r^3) := by
  let v := J.a/2
  have hv : 0 < v := half_pos J.start
  have hv₁ : v ≤ 1 := by unfold v; linarith only [J.width,J.interior.trans J.top.2]
  obtain ⟨B,_,hPrep⟩ := prepare hβ J hm hA₀
  obtain ⟨C₀,hC₀,hSupp⟩ := signedStageSupport_eventually hβ J hη
  obtain ⟨A,E,d₀,Q,S,K,H,hA,hE,hd₀,hQ,hS,hK,hH,hGeo⟩ := signedThermalData_eventually hβ J hm hA₀ hv hv₁
  let C := C₀*Q/β^2
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [hPrep,hGeo,eventually_ge_atTop (1:ℝ)] with b hbPrep hbGeo hb
  filter_upwards [hbPrep,hbGeo,hSupp,Sides.fits_eventually hη,eventually_ge_atTop (2:ℕ)]
    with n hnPrep hnGeo hnSupp hnFit hn
  dsimp only at hnPrep hnGeo ⊢
  intro D hN hDB hDρ hFloor σ hf hDef d hDepth χ _ hχ hS u W hStage
  let p := translatedMark u
  have hn₀ : 0 < n := by omega
  have hN₀ : 2 ≤ D.N := hN.symm ▸ hn
  have geom := hnGeo D hN hDB hDρ hFloor σ hf hDef
  obtain ⟨dsg,_,_,_,_⟩ := hnPrep D hN hDB hDρ hFloor
  obtain ⟨hDom,hCar⟩ := hnSupp b hb dsg hf hFloor (hnFit d hDepth) hχ hS hStage
  have hpv : ∀ᵐ z ∂χ, p z ∈ cutoffBand v := hCar.mono fun z hz =>
    (show J.a/2 ≤ J.a by linarith only [J.start]).trans hz.2.1
  obtain ⟨hT,hJ⟩ := signedThermal_unary_mark_price D hN₀ geom p (translatedMark_measurable u) hpv hC₀.le hDom
  have he : C₀*(Q/clockMass D.N D.β D.ρ) = C*radius n^3 := by
    rw [signed_clockMass_eq hn₀ hN hDB hDρ,div_div_eq_mul_div]
    unfold C
    ring
  exact ⟨he ▸ hJ,he ▸ hT⟩

end
end SKSharp.Energy
