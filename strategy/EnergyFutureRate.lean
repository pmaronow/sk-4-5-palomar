module
public import EnergyNearField
public import EnergyFarTime
public import EnergyPhysicalWeak

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

def nearCostRate (D : Trial) (η x : ℝ) (ω : Path.Point D) : ℝ :=
  ∫ u : Level, nearDiagonal D η x u ω+nearResidual D η x u ω ∂(D.profile.val : Measure Level)

theorem nearCostRate_meas (D : Trial) (η : ℝ) :
    Measurable (fun p : Path.Point D × ℝ => nearCostRate D η p.2 p.1) := by
  let T : Level × (Path.Point D × ℝ) → ℝ × Level × Path.Point D := fun p => (p.2.2,p.1,p.2.1)
  have hT : Measurable T := (measurable_snd.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  let F := fun p : ℝ × Level × Path.Point D => nearDiagonal D η p.1 p.2.1 p.2.2+nearResidual D η p.1 p.2.1 p.2.2
  have hF : Measurable F := (nearDiagonal_meas D η).add (nearResidual_meas D η)
  have hm : Measurable (F ∘ T) := hF.comp hT
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

theorem nearCostRate_bounds (D : Trial) (η x : ℝ) (ω : Path.Point D) :
    nearCostRate D η x ω ∈ Icc (0:ℝ) (8*clockMass D.N D.β D.ρ) := by
  let μ := (D.profile.val : Measure Level)
  have hA (u : Level) : 0 ≤ nearDiagonal D η x u ω+nearResidual D η x u ω :=
    add_nonneg (nearDiagonal_bounds D η x u ω).1 (nearResidual_bounds D η x u ω).1
  have hB (u : Level) : ‖nearDiagonal D η x u ω+nearResidual D η x u ω‖ ≤ 8*clockMass D.N D.β D.ρ := by
    rw [Real.norm_of_nonneg (hA u)]
    linarith only [(nearDiagonal_bounds D η x u ω).2,(nearResidual_bounds D η x u ω).2]
  refine ⟨integral_nonneg hA,?_⟩
  unfold nearCostRate
  have h := norm_integral_le_of_norm_le (μ:=μ) (integrable_const (8*clockMass D.N D.β D.ρ)) (.of_forall hB)
  rw [integral_const,probReal_univ,one_smul] at h
  exact (le_abs_self _).trans h

theorem young_positive (c X Y : ℝ) (hc : 0 < c) : 2*X*Y ≤ c*X^2+c⁻¹*Y^2 := by
  apply le_of_mul_le_mul_left _ hc
  calc
    c*(2*X*Y) ≤ (c*X)^2+Y^2 := by nlinarith only [sq_nonneg (c*X-Y)]
    _ = c*(c*X^2+c⁻¹*Y^2) := by field_simp

theorem markedFuture_inner_lower (D : Trial) {η : ℝ} (hη : 0 < η) (x : ℝ) (u : Level) (ω : Path.Point D) :
    -(nearDiagonal D η x u ω+nearResidual D η x u ω) - 2*Real.sqrt (energyRate D x ω)*farImage D η (realLevel x) u ω ≤
    if realLevel x<u then 2*clockMass D.N D.β D.ρ*markedCross D (realLevel x) u ω else 0 := by
  let q := realLevel x
  let M := clockMass D.N D.β D.ρ
  let A := rootImage D q q ω
  let B := rootImage D q u ω
  have hM : 0 ≤ M := clockMass_nonneg D
  have hC : -(‖A‖*‖B‖) ≤ markedCross D q u ω := by
    rw [markedCross_root]
    exact (abs_le.mp (abs_real_inner_le_norm _ _)).1
  have he : Real.sqrt (energyRate D x ω) = Real.sqrt M * ‖A‖ := by
    change Real.sqrt (M*Path.innovation D q ω) = _
    rw [← rootImage_diag,Real.sqrt_mul hM,Real.sqrt_sq (norm_nonneg _)]
  change -(nearDiagonal D η x u ω+nearResidual D η x u ω)-
    2*Real.sqrt (energyRate D x ω)*farImage D η q u ω ≤
    if q<u then 2*M*markedCross D q u ω else 0
  by_cases hqu : q<u
  · by_cases hn : nearAt η (realLevel x) u
    · have hf : ¬ (q:ℝ)+η ≤ (u:ℝ) := not_le_of_gt hn.2
      simp only [hqu,ite_true,nearDiagonal,nearResidual,hn,farImage,hf,ite_false,mul_zero,sub_zero]
      change -(energyRate D x ω+M*‖B‖^2) ≤ 2*M*markedCross D q u ω
      have eA : energyRate D x ω = M*‖A‖^2 := by
        change M*Path.innovation D q ω = M*‖rootImage D q q ω‖^2
        rw [rootImage_diag]
      rw [eA]
      nlinarith only [mul_le_mul_of_nonneg_left hC (mul_nonneg (by norm_num : (0:ℝ)≤2) hM),
        mul_nonneg hM (sq_nonneg (‖A‖-‖B‖))]
    · have hf : (q:ℝ)+η ≤ (u:ℝ) := le_of_not_gt fun hz => hn ⟨hqu,hz⟩
      simp only [hqu,ite_true,nearDiagonal,nearResidual,hn,ite_false,farImage,hf,zero_add,neg_zero,zero_sub,he]
      change -(2*(Real.sqrt M*‖A‖)*(Real.sqrt M*‖B‖)) ≤ 2*M*markedCross D q u ω
      have e : 2*(Real.sqrt M*‖A‖)*(Real.sqrt M*‖B‖) = 2*M*(‖A‖*‖B‖) := by
        rw [show 2*(Real.sqrt M*‖A‖)*(Real.sqrt M*‖B‖) = 2*(Real.sqrt M)^2*(‖A‖*‖B‖) by ring,
          Real.sq_sqrt hM]
      rw [e,← mul_neg]
      exact mul_le_mul_of_nonneg_left hC (by positivity)
  · have hn : ¬ nearAt η (realLevel x) u := fun h => hqu h.1
    have hf : ¬ (q:ℝ)+η ≤ (u:ℝ) := fun h => hqu ((lt_add_of_pos_right (q:ℝ) hη).trans_le h)
    simp [hqu,nearDiagonal,nearResidual,hn,farImage,hf]

theorem markedFuture_lower (D : Trial) {η : ℝ} (hη : 0 < η) (x : ℝ) (ω : Path.Point D) :
    -nearCostRate D η x ω - 2*Real.sqrt (energyRate D x ω)*farRoot D η (realLevel x) ω ≤
      2*clockMass D.N D.β D.ρ*markedFuture D (realLevel x) ω := by
  let μ := (D.profile.val : Measure Level)
  let q := realLevel x
  let M := clockMass D.N D.β D.ρ
  let A := fun u => if q<u then markedCross D q u ω else 0
  let B := fun u => farImage D η q u ω
  let C := fun u => nearDiagonal D η x u ω + nearResidual D η x u ω
  let T : Level → Level × Level × Sample D := fun u => (q,u,ω)
  have hT : Measurable T := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  let FM := fun p : Level × Level × Sample D => markedCross D p.1 p.2.1 p.2.2
  have hFM : Measurable FM := measurable_markedCross D
  have hFT : Measurable (FM ∘ T) := hFM.comp hT
  have hA : Measurable A := Measurable.ite (measurableSet_lt measurable_const measurable_id) hFT measurable_const
  have hAi : Integrable A μ := Integrable.of_bound hA.aestronglyMeasurable 4 (.of_forall fun u => by
    change ‖if q<u then markedCross D q u ω else 0‖ ≤ _
    split_ifs
    · exact markedCross_bound D q u ω
    · norm_num)
  let U : Level → Level × Level × Path.Point D := fun u => (q,u,ω)
  have hU : Measurable U := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  let FB := fun p : Level × Level × Path.Point D => farImage D η p.1 p.2.1 p.2.2
  have hFB : Measurable FB := measurable_farImage D η
  have hB : Measurable B := hFB.comp hU
  have hBi : Integrable B μ := Integrable.of_bound hB.aestronglyMeasurable (2*Real.sqrt M) (.of_forall fun u => by
    change ‖farImage D η q u ω‖ ≤ _
    rw [Real.norm_of_nonneg (farImage_bounds D η q u ω).1]
    exact (farImage_bounds D η q u ω).2)
  let V : Level → ℝ × Level × Path.Point D := fun u => (x,u,ω)
  have hV : Measurable V := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  let FC := fun p : ℝ × Level × Path.Point D => nearDiagonal D η p.1 p.2.1 p.2.2+nearResidual D η p.1 p.2.1 p.2.2
  have hFC : Measurable FC := (nearDiagonal_meas D η).add (nearResidual_meas D η)
  have hC : Measurable C := hFC.comp hV
  have hCi : Integrable C μ := Integrable.of_bound hC.aestronglyMeasurable (8*M) (.of_forall fun u => by
    change ‖nearDiagonal D η x u ω+nearResidual D η x u ω‖ ≤ _
    rw [Real.norm_of_nonneg (add_nonneg (nearDiagonal_bounds D η x u ω).1 (nearResidual_bounds D η x u ω).1)]
    linarith only [(nearDiagonal_bounds D η x u ω).2,(nearResidual_bounds D η x u ω).2])
  let c := 2*Real.sqrt (energyRate D x ω)
  let F := fun u => -C u-c*B u
  let G := fun u => 2*M*A u
  have hFi : Integrable F μ := hCi.neg.sub (hBi.const_mul c)
  have hGi : Integrable G μ := hAi.const_mul (2*M)
  have hAm (u : Level) : 2*M*A u = if q<u then 2*M*markedCross D q u ω else 0 := by
    unfold A
    split_ifs <;> simp
  have h := integral_mono hFi hGi
    (fun u => by change -C u-c*B u ≤ 2*M*A u; rw [hAm]; exact markedFuture_inner_lower D hη x u ω)
  change (∫ u,-C u-c*B u ∂μ) ≤ ∫ u,2*M*A u ∂μ at h
  have hCi' : Integrable (fun u => -C u) μ := hCi.neg
  have hBi' : Integrable (fun u => c*B u) μ := hBi.const_mul c
  rw [integral_sub hCi' hBi',integral_neg,integral_const_mul,integral_const_mul] at h
  exact h

theorem physicalDrift_lower (D : Trial) {η v c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (x : ℝ) (ω : Path.Point D) (hCDF : v ≤ cdf D (realLevel x)) :
    2*v*energyRate D x ω-(nearCostRate D η x ω+c*energyRate D x ω+
      c⁻¹*farSqRate D η x ω+traceRate D (realLevel x) ω) ≤ physicalDrift D (realLevel x) ω := by
  let E := energyRate D x ω
  let F := farRoot D η (realLevel x) ω
  have hy := young_positive c (Real.sqrt E) F hc
  rw [Real.sq_sqrt (energyRate_bounds D x ω).1] at hy
  have h := markedFuture_lower D hη x ω
  have hC := mul_le_mul_of_nonneg_right hCDF (show 0 ≤ 2*E from mul_nonneg (by norm_num) (energyRate_bounds D x ω).1)
  have he : physicalDrift D (realLevel x) ω =
      2*cdf D (realLevel x)*E+2*clockMass D.N D.β D.ρ*markedFuture D (realLevel x) ω-
        traceRate D (realLevel x) ω := by unfold physicalDrift E energyRate; ring
  rw [he]
  unfold farSqRate
  change 2*v*E-(nearCostRate D η x ω+c*E+c⁻¹*F^2+traceRate D (realLevel x) ω) ≤ _
  linarith only [hC,hy,h]

end
end SKSharp.Energy
