module
public import EnergyThermalSignedUnary
public import EnergyThermalWordPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.Sites SKSharp.Path SKSharp.Moving SKSharp.LowerFork
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem signedStageWordThermal {O : Type} {ι : Type*} {β η M₀ A₀ : ℝ} (hβ : 1 < β) (J : Core β)
    (hη : 0 < η) (hbuf : 2*η ≤ J.c-J.a) (hm : ShapeBound M₀) (hA₀ : 0 < A₀) (J₀ B e : ℕ) :
    ∃ I : ℕ, ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      let r := radius n
      let L := r*b^4
      let R := r/b^3
      ∀ D : Trial, D.N=n → D.β=β → D.ρ=r^2 → D.s=(r^4/b^10)/β →
      ∀ σ : Fin (countTiles J L) → Bool,
        Formula D.profile (J.spreadCDF D.s R) (tileLeft J L) L (1/b^11) σ →
        defect D ≤ A₀*R^2 →
      ∀ d m : ℕ, 2 ≤ m → Even m → 2*m ≤ J₀*(d+1) →
        (∀ i<d, r^10 < 1/(2:ℝ)^(i^3)) →
      ∀ {χ : Measure ℝ} [IsFiniteMeasure χ], χ ≤ volume →
        (∀ᵐ x ∂χ, x ∈ retainedRegion D J (tileLeft J L) L r η) →
      ∀ {u W : ℝ}, Sides.Stage r d u W →
      ∀ (s : Finset ι) (a w : ι → ℝ), s.card ≤ J₀*(d+1) → 2*e*s.card ≤ m →
        (∀ i ∈ s, Sides.Stage r d (a i) (w i)) →
      ∀ (S : ℝ → Spine O) (f : (z : ℝ) → Path.Point D → SideOutcome D.N (S z) → ℝ)
        (x : ι → (z : ℝ) → SideOutcome D.N (S z) → ℝ),
      let p := translatedMark u
      let q := fun i => translatedMark (a i)
      (∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, ∀ y, |f z ω y| ≤ Sides.price d B*∏ i ∈ s, (1+|x i z y|)^e) →
      (∀ i ∈ s, ∀ᵐ z ∂χ, ∃ c : SidePairSlot (p z) (q i z) (S z), x i z = c.charge D (w i)) →
      WordThermalPrice D χ p (fun z ω => ∫ y, f z ω y ∂(S z).trialSideKernel D ω) (Sides.price d I*r^3) := by
  obtain ⟨P,hPair⟩ := signedStageWeightedCosts hβ J hη hbuf hm hA₀ J₀
  obtain ⟨C,hC,hUnary⟩ := signedStageUnaryThermal hβ J hη hm hA₀
  let K := max P ⌈C⌉₊
  refine ⟨B+B+J₀+(1+J₀)+K,?_⟩
  filter_upwards [hPair,hUnary] with b hbPair hbUnary
  filter_upwards [hbPair,hbUnary,eventually_ge_atTop (2:ℕ)] with n hnPair hnUnary hn
  intro r L R D hN hDB hDρ hFloor σ hf hDef d m hm₀ hmEven hmJ hDepth χ _ hχ hCore
    u W hp s a w hs hsM hStage S f x p q hF hSites
  have hr := radius_pos (by omega : 0 < n)
  have hN₀ : 2 ≤ D.N := hN.symm ▸ hn
  have ht : 0 < D.ρ := hDρ.symm ▸ sq_pos_of_pos hr
  have hB₁ : 1 ≤ Sides.price d B := one_le_pow₀ (by norm_num)
  have hC' : C*r^3 ≤ Sides.price d K*r^3 :=
    mul_le_mul_of_nonneg_right ((Sides.Small.fixed d hC.le).2.trans (price_mono_depth d (le_max_right _ _)))
      (pow_nonneg hr.le _)
  have hP' : Sides.price d P*r^3 ≤ Sides.price d K*r^3 :=
    mul_le_mul_of_nonneg_right (price_mono_depth d (le_max_left _ _)) (pow_nonneg hr.le _)
  obtain ⟨hJ,hV⟩ := hnUnary D hN hDB hDρ hFloor σ hf hDef d hDepth hχ hCore hp
  have hPriced := fun i hi => hnPair D hN hDB hDρ hFloor σ hf hDef d m hm₀ hmEven hmJ hDepth hχ hCore hp (hStage i hi)
  apply wordThermalPrice_of_pairs D hN₀ ht S p q w f x hB₁ hsM hF hSites
    (hJ.enlarge hC') (fun i hi => (hPriced i hi).1.enlarge hP') (hV.enlarge hC')
    (fun i hi => (hPriced i hi).2.enlarge hP')
  exact wordPrice_stage_rate (pow_nonneg hr.le 3) (by omega) hs

end
end SKSharp.Energy
