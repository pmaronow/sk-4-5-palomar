module
public import EnergyThermalUpperWeighted
public import EnergyThermalUpperUnary
public import EnergyThermalWordPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.Sites SKSharp.Path SKSharp.Moving SKSharp.UpperFlank
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open BudgetScale
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem actualUpperHistoryWordThermal {X : Type*} [MeasurableSpace X] {O : Type} {ι : Type*}
    {β top C Q D₀ : ℝ} (hβ : 1 < β) (hTop : top ∈ Ioo (0:ℝ) 1) (hC : 1 ≤ C)
    (hQ : 1 ≤ Q) (hD₀ : 0 ≤ D₀) (B J P e : ℕ) :
    ∃ I K : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O₀ : Trial, AtTimeSumNode n β ρ O₀ → Ordinary O₀ →
      ∀ μ : Profile O₀.s, Penalized (atProfile O₀ μ) (trialCenter O₀) →
      let D := atProfile O₀ μ
      let A := ρ/hardStart n
      let W := UpperFlank.width (radius n) A
      let M := clockMass D.N D.β D.ρ
      ∀ Δ : ℝ, CDFControls D top C Δ → pressureWidth D ≤ Δ → Δ ≤ Q*(root n)^40 →
      A ≤ (ell n)^B → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
        ∀ d m : ℕ, 2 ≤ m → Even m → 2*m ≤ J*(d+1) → (d:ℝ)+1 ≤ D₀*(ell n)^(1/3:ℝ) →
        ∀ {ν ζ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure ζ],
          ν ≤ fineMeasure O₀ D v → (∀ᵐ p ∂ν, p ∈ closedBand D top A v) →
          ζ ≤ trimmedMeasure ν W (W/flankFactor A v) →
        ∀ {χ : Measure X} [IsFiniteMeasure χ] {x : X → ℝ} {q : X → Level},
          Measurable x → Measurable q → χ.map x ≤ volume → χ.map q ≤ ζ →
          (∀ᵐ z ∂χ, x z ∈ Ioo 0 (ζ.real univ)) →
          (∀ᵐ z ∂χ, cellIndex W (q z) = cellIndex W (rankMark ζ 0 (x z))) →
        ∀ {a : Option ℝ}, rankHistoryActive ζ x χ a →
        ∀ (s : Finset ι) (b : ι → Option ℝ), s.card ≤ J*(d+1) → 2*e*s.card ≤ m →
          (∀ i ∈ s, rankHistoryActive ζ x χ (b i)) →
        ∀ (S : X → Spine O) (f : (z : X) → Path.Point D → SideOutcome D.N (S z) → ℝ)
          (g : ι → (z : X) → SideOutcome D.N (S z) → ℝ),
        let p := rankHistoryMark ζ x q a
        let t := fun i => rankHistoryMark ζ x q (b i)
        (∀ i ∈ s, ∀ᵐ z ∂χ, |(t i z:ℝ)-(p z:ℝ)| ≤ √(radius n)) →
        (∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, ∀ y, |f z ω y| ≤ Sides.price d P*∏ i ∈ s, (1+|g i z y|)^e) →
        (∀ i ∈ s, ∀ᵐ z ∂χ, ∃ c : SidePairSlot (p z) (t i z) (S z), g i z = c.charge D W) →
        WordThermalPrice D χ p (fun z ω => ∫ y, f z ω y ∂(S z).trialSideKernel D ω) (Sides.price d I*A^K/M) := by
  obtain ⟨I₀,K₀,hPair⟩ := actualUpperHistoryWeightedCosts (X:=X) hβ hTop hC hQ hD₀ B J
  obtain ⟨U,hU,hUnary⟩ := actualUpperUnaryThermal (X:=X) hβ B
  let I := max I₀ ⌈U⌉₊
  let K := max K₀ 4
  refine ⟨P+P+J+(1+J)+I,K,?_⟩
  filter_upwards [hPair,hUnary,eventually_ge_atTop (2:ℕ)] with n hnPair hnUnary hn
  intro ρ hρ hHalf O₀ hO hOrd μ hPen D A W M Δ F hPW hΔ hAmax v hv hv₁ d m hm hmEven hmJ hd
    ν ζ _ _ hν hνS hζ χ _ x q hx hq hxχ hqχ hx₀ hLink a ha s b hs hsM hStage S f g p t hGap hF hSites
  have hr := radius_pos (by omega : 0 < n)
  have hN : 2 ≤ D.N := hO.1.symm ▸ hn
  have ht := hPen.1
  have hM := clockMass_pos D ht
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos hr)).mpr hρ
  have hA₀ := zero_le_one.trans hA
  have hp : Measurable p := rankHistoryMark_measurable hx hq a
  have hpζ : χ.map p ≤ ζ := rankHistory_marginal hx hxχ hqχ ha
  have hpν : χ.map p ≤ ν := hpζ.trans (hζ.trans Measure.restrict_le_self)
  have hpF : χ.map p ≤ ENNReal.ofReal 1 • freeMeasure D := by
    simpa only [ENNReal.ofReal_one,one_smul] using hpν.trans (hν.trans (fineMeasure_free O₀ D v))
  have hpV : ∀ᵐ z ∂χ, v ≤ cdf D (p z) :=
    (ae_of_ae_map hp.aemeasurable (ae_mono hpν hνS)).mono fun _ hp => hp.1.1
  obtain ⟨hJ,hV⟩ := hnUnary ρ hρ hHalf O₀ hO hOrd μ hPen hAmax v hv hp zero_le_one hpF hpV
  have hU' : 1*U*A^4/M ≤ Sides.price d I*A^K/M := by
    rw [one_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul
      ((Sides.Small.fixed d hU.le).2.trans (price_mono_depth d (le_max_right _ _)))
      (pow_le_pow_right₀ hA (le_max_right _ _)) (pow_nonneg hA₀ _) (Sides.price_pos _ _).le) hM.le
  have hP' : Sides.price d I₀*A^K₀/M ≤ Sides.price d I*A^K/M :=
    div_le_div_of_nonneg_right (mul_le_mul (price_mono_depth d (le_max_left _ _))
      (pow_le_pow_right₀ hA (le_max_left _ _)) (pow_nonneg hA₀ _) (Sides.price_pos _ _).le) hM.le
  have hPriced := fun i hi => hnPair ρ hρ hHalf O₀ hO hOrd μ hPen Δ F hPW hΔ hAmax v hv hv₁ d m hm hmEven hmJ hd
    hν hνS hζ hx hq hxχ hqχ hx₀ hLink ha (hStage i hi) (hGap i hi)
  have hP₁ : 1 ≤ Sides.price d P := one_le_pow₀ (by norm_num)
  have he : Sides.price d I*A^K/M = Sides.price d I*(A^K/M) := by ring
  apply wordThermalPrice_of_pairs D hN ht S p t (fun _ => W) f g hP₁ hsM hF hSites
    (hJ.enlarge hU') (fun i hi => (hPriced i hi).1.enlarge hP') (hV.enlarge hU')
    (fun i hi => (hPriced i hi).2.enlarge hP')
  rw [he,show Sides.price d (P+P+J+(1+J)+I)*A^K/M =
    Sides.price d (P+P+J+(1+J)+I)*(A^K/M) by ring]
  exact wordPrice_stage_rate (div_nonneg (pow_nonneg hA₀ _) hM.le) (by omega) hs

end
end SKSharp.Energy
