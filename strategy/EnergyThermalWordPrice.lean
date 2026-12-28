module
public import EnergyThermalHistoryProduct
public import SidesGrowth

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.Sites SKSharp.Path SKSharp.Moving
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [MeasurableSpace X] {χ : Measure X}

structure WordThermalPrice (D : Trial) (χ : Measure X) (p : X → Level)
    (H : X → Path.Point D → ℝ) (C : ℝ) : Prop where
  longitudinal : Majorant χ (fun z => ∫ ω, |H z ω| * Path.covarianceForm D (p z) (Path.x D (p z) ω) ω ∂Path.law D) C
  longitudinalSq : Majorant χ (fun z => ∫ ω, (H z ω)^2 * Path.covarianceForm D (p z) (Path.x D (p z) ω) ω ∂Path.law D) C
  transverse : Majorant χ (fun z => ∫ ω, |H z ω| * V D (p z) ω ∂Path.law D) C
  transverseSq : Majorant χ (fun z => ∫ ω, (H z ω)^2 * V D (p z) ω ∂Path.law D) C

theorem wordThermalPrice_of_pairs (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {O : Type} {ι : Type*} {s : Finset ι} {m e : ℕ} (S : X → Spine O)
    (p : X → Level) (q : ι → X → Level) (w : ι → ℝ)
    (f : (z : X) → Path.Point D → SideOutcome D.N (S z) → ℝ)
    (x : ι → (z : X) → SideOutcome D.N (S z) → ℝ)
    {B C E : ℝ} (hB : 1 ≤ B) (hm : 2*e*s.card ≤ m)
    (hF : ∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, ∀ y, |f z ω y| ≤ B*∏ i ∈ s, (1+|x i z y|)^e)
    (hSites : ∀ i ∈ s, ∀ᵐ z ∂χ,
      ∃ c : SidePairSlot (p z) (q i z) (S z), x i z = c.charge D (w i))
    (hJ : Majorant χ (fun z => SKUpper.longitudinal D (p z)) C)
    (hJPair : ∀ i ∈ s, Majorant χ (fun z => weightedJ D (p z) (q i z) (w i) m) C)
    (hV : Majorant χ (fun z => ∫ ω, V D (p z) ω ∂Path.law D) C)
    (hVPair : ∀ i ∈ s, Majorant χ (fun z => ∫ ω,
      pairProjection D (p z) (q i z) (w i) m ω*V D (p z) ω ∂Path.law D) C)
    (hPrice : (B^2*2^m)*((1+s.card)*C) ≤ E) :
    WordThermalPrice D χ p (fun z ω => ∫ y, f z ω y ∂(S z).trialSideKernel D ω) E := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := sideHistory_thermal_product D hN ht S p q w f x
    (zero_le_one.trans hB) hm hF hSites hJ hJPair hV hVPair
  have hC : 0 ≤ C := by
    obtain ⟨g,_,hg,hp⟩ := hJ
    exact (integral_nonneg_of_ae (hp.mono fun _ h => h.1)).trans hg
  have hAb : (B*2^m)*((1+s.card)*C) ≤ E := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)).trans hPrice
    nlinarith only [hB,sq_nonneg (B-1)]
  exact ⟨h₁.enlarge hAb,h₂.enlarge hPrice,h₃.enlarge hAb,h₄.enlarge hPrice⟩

theorem wordPrice_stage_rate {d m c J I B : ℕ} {W : ℝ} (hW : 0 ≤ W)
    (hm : m ≤ J*(d+1)) (hc : c ≤ J*(d+1)) :
    ((Sides.price d B)^2*2^m)*((1+(c:ℝ))*(Sides.price d I*W)) ≤
      Sides.price d (B+B+J+(1+J)+I)*W := by
  have hA : Sides.Small d J ((2:ℝ)^m) := by
    refine ⟨by positivity,pow_le_pow_right₀ (by norm_num) (hm.trans (Nat.mul_le_mul_left _ ?_))⟩
    exact Nat.le_self_pow (by decide) _
  have hC : Sides.Small d (1+J) (1+(c:ℝ)) := by
    simpa only [zero_add] using (Sides.Small.unit d).add (Sides.Small.of_nat hc)
  have hB := Sides.Small.paid d B
  have hBig := (((hB.mul hB).mul hA).mul hC).mul (Sides.Small.paid d I)
  calc
    _ = ((((Sides.price d B*Sides.price d B)*2^m)*(1+(c:ℝ)))*Sides.price d I)*W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hBig.2 hW

theorem price_mono_depth (d : ℕ) {i j : ℕ} (h : i ≤ j) : Sides.price d i ≤ Sides.price d j :=
  pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

end
end SKSharp.Energy
