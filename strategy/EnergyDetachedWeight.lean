module
public import HeatNativeSidePair
public import MovingNorm

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open SKSharp.Path SKSharp.Heat
open scoped NNReal ENNReal Topology InnerProductSpace
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem sidePair_square_le_double (D : Trial) (q : Level) (w : ℝ) (j : ℕ) (ω : Path.Point D) :
    (Path.sidePair D q w j ω)^2 ≤ Path.sidePair D q w (2*j) ω := by
  let χ := (Path.draw D q ω).prod (Path.draw D q ω)
  let F : PairSpin D → ℝ := fun z => |(QuantitativePaper.overlap D.N z.1 z.2-expectedSelfOverlap D q)/w|^j
  have hχ : IsProbabilityMeasure χ := by unfold χ; infer_instance
  have hF : Integrable F χ := Integrable.of_finite
  have hi : Integrable (fun z => |F z|^2) χ := Integrable.of_finite
  have h := MomentBound.jensen (show χ.real univ ≤ 1 by rw [probReal_univ]) hF hi (by norm_num : 0 < 2)
  change |pathPairRead D q F ω|^2 ≤ ∫ z, |F z|^2 ∂χ at h
  rw [sq_abs,show pathPairRead D q F ω = Path.sidePair D q w j ω from pathPairRead_power D q w j ω] at h
  have hEq : (∫ z, |F z|^2 ∂χ) = pathPairRead D q
      (fun z => |(QuantitativePaper.overlap D.N z.1 z.2-expectedSelfOverlap D q)/w|^(2*j)) ω := by
    apply integral_congr_ae
    exact .of_forall fun z => by simp only [sq_abs,F,← pow_mul,mul_comm j 2]
  rwa [hEq,pathPairRead_power] at h

theorem sidePair_projected_square_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (t q : Level) (w : ℝ) (j : ℕ) :
    let H := (Path.law D)[Path.sidePair D q w j|Path.past D t]
    StronglyMeasurable[Path.past D t] H ∧ MemLp H ⊤ (Path.law D) ∧ (0 ≤ᵐ[Path.law D] H) ∧
      (∫ ω, (H ω)^2 ∂Path.law D) ≤ ∫ ω, Path.sidePair D q w (2*j) ω ∂Path.law D := by
  let P := Path.law D
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have h (m : ℕ) : MemLp (Path.sidePair D q w m) ⊤ P :=
    MemLp.of_bound ((Path.sidePair_meas D w m).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      ((2/|w|)^m) (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Path.sidePair_nonneg D q w m ω)]
        exact Path.sidePair_bound D q w m ω)
  refine ⟨stronglyMeasurable_condExp,(h j).condExp le_top,
    condExp_nonneg (.of_forall (Path.sidePair_nonneg D q w j)),?_⟩
  have hl := Moving.cond_square (P:=P) (Path.pastLe hN hρ t) (h:=fun _ => (1:ℝ))
    (memLp_const _) (.of_forall fun _ => zero_le_one) stronglyMeasurable_const (h j)
  simp only [one_mul] at hl
  exact hl.trans (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((h (2*j)).integrable le_top)
    (.of_forall (sidePair_square_le_double D q w j)))

end
end SKSharp.Energy
