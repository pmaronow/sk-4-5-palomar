module
public import HeatCubicArmMarginal

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Moving

variable {I X : Type} {k : ℕ} (D : Trial)

theorem armProduct_abs_bound (S : Spine X) (T : Fin k → CompactTree X) (A : Finset I) (a b : I → X)
    (F : I → Configuration D.N → Configuration D.N → ℝ) {τ : ℝ}
    (_hτ : 0≤τ) (hF : ∀ i∈A,∀ x y,|F i x y|≤τ) (j : Fin k) (ζ : SideOutcome D.N S) (v : ForkChild D (T j)) :
    |armProduct D S T A a b F j ζ v|≤τ^(armPairSet T A a b j).card := by
  unfold armProduct armPairSet
  rw [Finset.abs_prod,← Finset.prod_const τ]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun i hi => hF i (Finset.mem_filter.mp hi).1 _ _)

theorem projectedArmProduct_abs_bound (S : Spine X) (T : Fin k → CompactTree X) (A : Finset I) (a b : I → X)
    (F : I → Configuration D.N → Configuration D.N → ℝ) {τ : ℝ}
    (hτ : 0≤τ) (hF : ∀ i∈A,∀ x y,|F i x y|≤τ) (j : Fin k) (ζ : SideOutcome D.N S)
    (p : Level) (ω : Sample D) :
    |compactArm D p (T j) (armProduct D S T A a b F j ζ) ω|≤τ^(armPairSet T A a b j).card := by
  rw [←Real.norm_eq_abs]
  exact armProjection_bound D p _ _ _ (fun z => by
    rw [Real.norm_eq_abs]
    exact armProduct_abs_bound D S T A a b F hτ hF j ζ z) ω

def exteriorPairSet (T : Fin k → CompactTree X) (A : Finset I) (a b : I → X) : Finset I :=
  A.filter (fun i => pairChild T (a i) (b i)=none)

theorem exteriorProduct_abs_bound (S : Spine X) (T : Fin k → CompactTree X) (A : Finset I) (a b : I → X)
    (F : I → Configuration D.N → Configuration D.N → ℝ) (G : (X → Configuration D.N) → ℝ)
    {C τ : ℝ} (hC : 0≤C) (hG : ∀ w,|G w|≤C) (_hτ : 0≤τ)
    (hF : ∀ i∈A,∀ x y,|F i x y|≤τ) (ζ : SideOutcome D.N S) :
    |exteriorProduct D S T A a b F G ζ|≤C*τ^(exteriorPairSet T A a b).card := by
  unfold exteriorProduct exteriorPairSet
  rw [abs_mul,Finset.abs_prod,← Finset.prod_const τ]
  exact mul_le_mul (hG _) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun i hi => hF i (Finset.mem_filter.mp hi).1 _ _)) (Finset.prod_nonneg fun _ _ => abs_nonneg _) hC

variable {Ω : Type*}

theorem remainingIncrement_abs_bound (S J : Finset I) (i j : I) (V U : I → Ω → ℝ) (z : Ω)
    (d : I → ℕ) {τ : ℝ} (hτ : 0≤τ) (hV : ∀ a,|V a z|≤τ^d a) (hU : ∀ a,|U a z|≤τ^d a) :
    |remainingIncrement S J i j V U z| ≤
      (2:ℝ)^((J.erase i).erase j).card*
        τ^((∑ a ∈ (J.erase i).erase j,d a)+(∑ a ∈ S\J,d a)) := by
  let J' := (J.erase i).erase j
  unfold remainingIncrement
  rw [abs_mul,Finset.abs_prod,Finset.abs_prod]
  have h₁ : (∏ a ∈ J',|V a z-U a z|)≤∏ a ∈ J',2*τ^d a :=
    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun a _ => (abs_sub _ _).trans ((add_le_add (hV a) (hU a)).trans_eq (by ring)))
  have h₂ : (∏ a ∈ S\J,|U a z|)≤∏ a ∈ S\J,τ^d a :=
    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun a _ => hU a)
  refine (mul_le_mul h₁ h₂ (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Finset.prod_nonneg fun _ _ => ?_)).trans_eq ?_
  · exact mul_nonneg (by positivity) (pow_nonneg hτ _)
  · rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,pow_add]
    exact mul_assoc _ _ _

end
end SKSharp.Heat.Cubic
