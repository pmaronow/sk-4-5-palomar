module
public import HeatCubicSidePrefix
public import HeatCubicCrossPrice
public import HeatCubicSide

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

variable {X : Type} (D : Trial)

set_option maxHeartbeats 1800000 in
theorem prefix_increment_cauchy (S R : Spine X) {u : Level}
    (hS : (S.concat R).ordered u) (hP : S.ordered u)
    (F G : SideOutcome D.N S → Sample D → ℝ)
    (hF : ∀ ζ,MemLp (F ζ) ⊤ (physicalLaw D)) (hG : ∀ ζ,MemLp (G ζ) ⊤ (physicalLaw D))
    (H : SideOutcome D.N (S.concat R) → Sample D → ℝ) {C : ℝ} (hC : 0≤C)
    (hH : ∀ ζ,∀ᵐ ω ∂physicalLaw D,|H ζ ω|≤C) :
    |∑ ζ,∫ ω,trialSideMass D (S.concat R) ζ ω*H ζ ω*
        (F (sidePrefix S R ζ) ω*G (sidePrefix S R ζ) ω) ∂physicalLaw D| ≤
      C*∑ ζ,Real.sqrt (∫ ω,trialSideMass D S ζ ω*(F ζ ω)^2 ∂physicalLaw D)*
        Real.sqrt (∫ ω,trialSideMass D S ζ ω*(G ζ ω)^2 ∂physicalLaw D) := by
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ := forestOutcomeSingleton (S := Configuration D.N) (S.concat R).sideShape
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let K := trialSideKernel D (S.concat R)
  let K₀ := trialSideKernel D S
  let _ : IsMarkovKernel K := (S.concat R).trialSideKernel_markov D
  let _ : IsMarkovKernel K₀ := S.trialSideKernel_markov D
  let f (ζ : SideOutcome D.N S) (ω : Sample D) := |F ζ ω*G ζ ω|
  have hf (ζ : SideOutcome D.N S) : MemLp (f ζ) ⊤ P := ((hF ζ).fun_mul (r := ⊤) (hG ζ)).abs
  let proj := sidePrefix (n := D.N) S R
  have hW (ζ : SideOutcome D.N (S.concat R)) : MemLp (trialSideMass D (S.concat R) ζ) ⊤ P := by
    simpa only [mul_one] using (sideWeighted_memLp D (S.concat R) ζ ((S.concat R).cut u) u hS le_rfl 1).2
  have hW₀ (ζ : SideOutcome D.N S) : MemLp (trialSideMass D S ζ) ⊤ P := by
    simpa only [mul_one] using (sideWeighted_memLp D S ζ (S.cut u) u hP le_rfl 1).2
  let h (ζ : SideOutcome D.N (S.concat R)) (ω : Sample D) :=
    trialSideMass D (S.concat R) ζ ω*f (proj ζ) ω
  let q (ζ : SideOutcome D.N S) (ω : Sample D) := trialSideMass D S ζ ω*f ζ ω
  have hh (ζ : SideOutcome D.N (S.concat R)) : Integrable (h ζ) P :=
    ((hW ζ).fun_mul (r := ⊤) (hf (proj ζ))).integrable le_top
  have hq (ζ : SideOutcome D.N S) : Integrable (q ζ) P :=
    ((hW₀ ζ).fun_mul (r := ⊤) (hf ζ)).integrable le_top
  have fiber (ω : Sample D) : (∑ ζ,h ζ ω)=∑ ζ,q ζ ω := by
    have e : (∫ ζ,f ζ ω ∂K₀ ω)=∫ ζ,f (proj ζ) ω ∂K ω := by
      rw [← trialSideKernel_map_prefix D S R ω,
        integral_map (sidePrefix_measurable S R).aemeasurable (measurable_of_finite (fun ζ => f ζ ω)).aestronglyMeasurable]
    rw [integral_fintype Integrable.of_finite,integral_fintype Integrable.of_finite] at e
    exact e.symm
  have hmain (ζ : SideOutcome D.N (S.concat R)) :
      |∫ ω,trialSideMass D (S.concat R) ζ ω*H ζ ω*(F (proj ζ) ω*G (proj ζ) ω)∂P|≤
        C*∫ ω,h ζ ω ∂P := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((hh ζ).const_mul C)
    filter_upwards [hH ζ] with ω hω
    rw [abs_mul,abs_mul,abs_of_nonneg (trialSideMass_nonneg D (S.concat R) ζ ω)]
    unfold h f
    have e : trialSideMass D (S.concat R) ζ ω*|H ζ ω| *|F (proj ζ) ω*G (proj ζ) ω|=
      |H ζ ω| *(trialSideMass D (S.concat R) ζ ω*|F (proj ζ) ω*G (proj ζ) ω|) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hω (mul_nonneg (trialSideMass_nonneg D (S.concat R) ζ ω) (abs_nonneg _))
  have cauchy (ζ : SideOutcome D.N S) : (∫ ω,q ζ ω ∂P)≤
      Real.sqrt (∫ ω,trialSideMass D S ζ ω*(F ζ ω)^2 ∂P)*
      Real.sqrt (∫ ω,trialSideMass D S ζ ω*(G ζ ω)^2 ∂P) := by
    have h := weighted_increment_cauchy (W := trialSideMass D S ζ) (H := fun _ => 1) (B := fun _ => 1)
      (hW₀ ζ) (.of_forall fun _ => trialSideMass_nonneg D S ζ _) (hF ζ) (hG ζ)
      zero_le_one zero_le_one (.of_forall fun _ => abs_one.le) (.of_forall fun _ => abs_one.le)
    simp only [mul_one,one_mul] at h
    refine (le_of_eq (integral_congr_ae (.of_forall fun ω => ?_))).trans h
    unfold q f
    symm
    rw [abs_mul,abs_of_nonneg (trialSideMass_nonneg D S ζ ω)]
  calc
    _ ≤ ∑ ζ,|∫ ω,trialSideMass D (S.concat R) ζ ω*H ζ ω*(F (proj ζ) ω*G (proj ζ) ω) ∂P| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ζ,C*∫ ω,h ζ ω ∂P := Finset.sum_le_sum fun ζ _ => hmain ζ
    _ = C*∫ ω,∑ ζ,q ζ ω ∂P := by
      rw [← Finset.mul_sum,← integral_finsetSum _ (fun ζ _ => hh ζ)]
      exact congrArg (C*·) (integral_congr_ae (.of_forall fiber))
    _ ≤ _ := by
      rw [integral_finsetSum _ (fun ζ _ => hq ζ)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ζ _ => cauchy ζ) hC

end
end SKSharp.Heat.Cubic
