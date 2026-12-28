module
public import EnergyThermalSpineSlot

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Spine SKSharp.Path SKSharp.Moving
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

theorem historyCoeff_abs_le {I L : Type*} (s : Finset I) (l : Finset L) (d : ℕ)
    (x : I → ℝ) (a A : L → ℝ) (f : L → I → ℝ)
    (ha : ∀ b ∈ l, |a b| ≤ A b)
    (hf : ∀ b ∈ l, ∀ i ∈ s, |f b i| ≤ (1+|x i|)^d) :
    |∑ b ∈ l, a b*(∏ i ∈ s, f b i)| ≤ (∑ b ∈ l, A b)*(∏ i ∈ s, (1+|x i|)^d) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro b hb
  rw [abs_mul,Finset.abs_prod]
  exact mul_le_mul (ha b hb) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (hf b hb))
    (Finset.prod_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans (ha b hb))

theorem historyCoeff_factor_abs_le {I L : Type*} (s : Finset I) (l : Finset L) (d : ℕ)
    (x : I → ℝ) (a A : L → ℝ) (f : L → I → ℝ) (B : ℝ)
    (ha : ∀ b ∈ l, |a b| ≤ A b) (hA : (∑ b ∈ l,A b) ≤ B)
    (hf : ∀ b ∈ l, ∀ i ∈ s, |f b i| ≤ (1+|x i|)^d) :
    |∑ b ∈ l, a b*(∏ i ∈ s, f b i)| ≤ B*(∏ i ∈ s, (1+|x i|)^d) :=
  (historyCoeff_abs_le s l d x a A f ha hf).trans
    (mul_le_mul_of_nonneg_right hA (Finset.prod_nonneg fun _ _ => by positivity))

variable {X : Type*} [MeasurableSpace X] {χ : Measure X}

theorem sideHistory_thermal_product (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {O : Type} {ι : Type*} {s : Finset ι} {n d : ℕ} (S : X → Spine O)
    (p : X → Level) (q : ι → X → Level) (w : ι → ℝ)
    (f : (z : X) → Path.Point D → SideOutcome D.N (S z) → ℝ)
    (x : ι → (z : X) → SideOutcome D.N (S z) → ℝ)
    {B J V₀ : ℝ} (hB : 0 ≤ B) (hn : 2*d*s.card ≤ n)
    (hF : ∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, ∀ y, |f z ω y| ≤ B*∏ i ∈ s, (1+|x i z y|)^d)
    (hSites : ∀ i ∈ s, ∀ᵐ z ∂χ,
      ∃ c : SidePairSlot (p z) (q i z) (S z), x i z = c.charge D (w i))
    (hJ : Majorant χ (fun z => SKUpper.longitudinal D (p z)) J)
    (hJPair : ∀ i ∈ s, Majorant χ (fun z => weightedJ D (p z) (q i z) (w i) n) J)
    (hV : Majorant χ (fun z => ∫ ω, V D (p z) ω ∂Path.law D) V₀)
    (hVPair : ∀ i ∈ s, Majorant χ (fun z => ∫ ω,
      pairProjection D (p z) (q i z) (w i) n ω*V D (p z) ω ∂Path.law D) V₀) :
    let H := fun z (ω : Path.Point D) => ∫ y, f z ω y ∂(S z).trialSideKernel D ω
    let Jform := fun z ω => Path.covarianceForm D (p z) (Path.x D (p z) ω) ω
    (Majorant χ (fun z => ∫ ω, |H z ω| * Jform z ω ∂Path.law D) ((B*2^n)*((1+s.card)*J)) ∧
      Majorant χ (fun z => ∫ ω, (H z ω)^2*Jform z ω ∂Path.law D) ((B^2*2^n)*((1+s.card)*J))) ∧
    (Majorant χ (fun z => ∫ ω, |H z ω| * V D (p z) ω ∂Path.law D) ((B*2^n)*((1+s.card)*V₀)) ∧
      Majorant χ (fun z => ∫ ω, (H z ω)^2*V D (p z) ω ∂Path.law D) ((B^2*2^n)*((1+s.card)*V₀))) := by
  intro H Jform
  have hMarginal (i : ι) (hi : i ∈ s) : ∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D,
      (∫ y, |x i z y|^n ∂(S z).trialSideKernel D ω) ≤ pairProjection D (p z) (q i z) (w i) n ω := by
    filter_upwards [hSites i hi] with z hz
    obtain ⟨c,hc⟩ := hz
    rw [hc]
    exact (c.charge_marginal D hN ht (w i) n).le
  have hJF : ∀ᵐ z ∂χ, 0 ≤ᵐ[Path.law D] Jform z :=
    .of_forall fun z => (covarianceForm_longitudinal D hN ht (p z)).2.1
  have hVF : ∀ᵐ z ∂χ, 0 ≤ᵐ[Path.law D] V D (p z) :=
    .of_forall fun z => .of_forall (V_nonneg D (p z))
  exact ⟨rawSpine_word_pay D S p q w f x hB hn hF hMarginal hJF (covariance_pay_one D hN ht p hJ)
      (fun i hi => pairCovariance_pay D hN ht p (q i) (w i) n (hJPair i hi)),
    rawSpine_word_pay D S p q w f x hB hn hF hMarginal hVF (trace_pay_one D hN ht p hV)
      (fun i hi => pairTrace_pay D hN ht p (q i) (w i) n (hVPair i hi))⟩

end
end SKSharp.Energy
