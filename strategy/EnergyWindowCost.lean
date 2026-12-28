module
public import EnergyFutureRate
public import EnergyNearMoment

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 675000
set_option backward.isDefEq.respectTransparency false

theorem nearCost_integral (D : Trial) (η : ℝ) (a b : Level) (hab : a ≤ b) (ω : Path.Point D) :
    (∫ x in (a:ℝ)..(b:ℝ), nearCostRate D η x ω) = nearMajorant D η a b ω := by
  let F := fun (x : ℝ) (u : Level) => nearDiagonal D η x u ω+nearResidual D η x u ω
  let T : ℝ × Level → ℝ × Level × Path.Point D := fun p => (p.1,p.2,ω)
  have hT : Measurable T := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  let G := fun p : ℝ × Level × Path.Point D => nearDiagonal D η p.1 p.2.1 p.2.2+nearResidual D η p.1 p.2.1 p.2.2
  have hG : Measurable G := (nearDiagonal_meas D η).add (nearResidual_meas D η)
  have hF : Measurable (Function.uncurry F) := hG.comp hT
  let ν := volume.restrict (Ioc (a:ℝ) (b:ℝ))
  let μ := (D.profile.val : Measure Level)
  have hi : Integrable (Function.uncurry F) (ν.prod μ) := by
    refine Integrable.of_bound hF.aestronglyMeasurable (8*clockMass D.N D.β D.ρ) (.of_forall fun p => ?_)
    change ‖nearDiagonal D η p.1 p.2 ω+nearResidual D η p.1 p.2 ω‖ ≤ _
    rw [Real.norm_of_nonneg (add_nonneg (nearDiagonal_bounds D η p.1 p.2 ω).1
      (nearResidual_bounds D η p.1 p.2 ω).1)]
    linarith only [(nearDiagonal_bounds D η p.1 p.2 ω).2,(nearResidual_bounds D η p.1 p.2 ω).2]
  rw [intervalIntegral.integral_of_le hab]
  exact integral_integral_swap hi

theorem nearMajorant_meas (D : Trial) (η : ℝ) (a b : Level) : Measurable (nearMajorant D η a b) :=
  (nearSlice_meas D η a b).stronglyMeasurable.integral_prod_left'.measurable

theorem nearMajorant_bounds (D : Trial) (η : ℝ) (a b : Level) (hab : a ≤ b) (ω : Path.Point D) :
    nearMajorant D η a b ω ∈ Icc (0:ℝ) (8*clockMass D.N D.β D.ρ*((b:ℝ)-a)) := by
  rw [← nearCost_integral D η a b hab ω]
  let T : ℝ → Path.Point D × ℝ := fun x => (ω,x)
  have hT : Measurable T := measurable_const.prodMk measurable_id
  let F := fun p : Path.Point D × ℝ => nearCostRate D η p.2 p.1
  have hF : Measurable F := nearCostRate_meas D η
  have hm : Measurable (F ∘ T) := hF.comp hT
  have hb (x : ℝ) : ‖nearCostRate D η x ω‖ ≤ 8*clockMass D.N D.β D.ρ :=
    (Real.norm_of_nonneg (nearCostRate_bounds D η x ω).1).trans_le (nearCostRate_bounds D η x ω).2
  have hi := intervalIntegrable_of_global_bound hm hb (a:ℝ) (b:ℝ)
  refine ⟨intervalIntegral.integral_nonneg hab (fun x _ => (nearCostRate_bounds D η x ω).1),?_⟩
  have h := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
    (fun x _ => (nearCostRate_bounds D η x ω).2)
  rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm ((b:ℝ)-a)] at h

theorem scoreStar_abs_le_three (D : Trial) (q : Level) (ω : Path.Point D) : |scoreStar D q ω| ≤ 3 := by
  have h := vectorMeasureOverlapScore_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q ω
  rw [Path.scoreStar_eq,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by norm_num)

theorem scoreOscillation_bounds (D : Trial) {a b : Level} (hab : a ≤ b) (ω : Path.Point D) :
    scoreOscillation D a b ω ∈ Icc (0:ℝ) 6 := by
  let F := fun p : Icc a b × Icc a b => |scoreStar D p.1.val ω-scoreStar D p.2.val ω|
  let i : Icc a b := ⟨a,le_rfl,hab⟩
  let _ : Nonempty (Icc a b) := ⟨i⟩
  have hF (p : Icc a b × Icc a b) : F p ≤ 6 :=
    (abs_sub _ _).trans ((add_le_add (scoreStar_abs_le_three D _ ω) (scoreStar_abs_le_three D _ ω)).trans_eq (by norm_num))
  have hB : BddAbove (range F) := ⟨_,forall_mem_range.mpr hF⟩
  exact ⟨(abs_nonneg _).trans (le_ciSup hB (i,i)),ciSup_le hF⟩

theorem scoreOscillation_controls (D : Trial) {a b p q : Level} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b)
    (ω : Path.Point D) : |scoreStar D q ω-scoreStar D p ω| ≤ scoreOscillation D a b ω := by
  let F := fun p : Icc a b × Icc a b => |scoreStar D p.1.val ω-scoreStar D p.2.val ω|
  have hF (p : Icc a b × Icc a b) : F p ≤ 6 :=
    (abs_sub _ _).trans ((add_le_add (scoreStar_abs_le_three D _ ω) (scoreStar_abs_le_three D _ ω)).trans_eq (by norm_num))
  have hB : BddAbove (range F) := ⟨_,forall_mem_range.mpr hF⟩
  exact le_ciSup hB (⟨q,hq⟩,⟨p,hp⟩)

def windowRateCost (D : Trial) (η c x : ℝ) (ω : Path.Point D) : ℝ :=
  traceRate D (realLevel x) ω+nearCostRate D η x ω+c*energyRate D x ω+c⁻¹*farSqRate D η x ω

def windowError (D : Trial) (η c : ℝ) (a b : Level) (ω : Path.Point D) : ℝ :=
  scoreOscillation D a b ω+traceIntegral D a b ω+nearMajorant D η a b ω+
    c*energyIntegral D a b ω+c⁻¹*farMajorant D η a b ω

theorem windowError_meas (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (η c : ℝ) (a b : Level) (hab : a ≤ b) : Measurable (windowError D η c a b) :=
  ((((measurable_scoreOscillation D hN hρ hab).add (traceIntegral_meas D a b)).add
    (nearMajorant_meas D η a b)).add ((energyIntegral_meas D a b).const_mul c)).add
      ((farMajorant_meas D η a b).const_mul c⁻¹)

def windowErrorBound (D : Trial) (c : ℝ) (a b : Level) : ℝ :=
  6+rateBound D*((b:ℝ)-a)+8*clockMass D.N D.β D.ρ*((b:ℝ)-a)+
    c*(4*clockMass D.N D.β D.ρ*((b:ℝ)-a))+c⁻¹*(4*clockMass D.N D.β D.ρ*((b:ℝ)-a))

theorem windowError_bounds (D : Trial) (η : ℝ) {c : ℝ} (hc : 0 < c)
    (a b : Level) (hab : a ≤ b) (ω : Path.Point D) :
    windowError D η c a b ω ∈ Icc (0:ℝ) (windowErrorBound D c a b) := by
  have ho := scoreOscillation_bounds D hab ω
  have ht := traceIntegral_bounds D (show (a:ℝ)≤b from hab) ω
  have hn := nearMajorant_bounds D η a b hab ω
  have hE := energyIntegral_bounds D (show (a:ℝ)≤b from hab) ω
  have hF := farMajorant_bounds D η a b hab ω
  unfold windowError windowErrorBound rateBound
  exact ⟨add_nonneg (add_nonneg (add_nonneg (add_nonneg ho.1 ht.1) hn.1) (mul_nonneg hc.le hE.1))
    (mul_nonneg (inv_nonneg.mpr hc.le) hF.1),add_le_add (add_le_add (add_le_add (add_le_add ho.2 ht.2) hn.2)
    (mul_le_mul_of_nonneg_left hE.2 hc.le)) (mul_le_mul_of_nonneg_left hF.2 (inv_nonneg.mpr hc.le))⟩

end
end SKSharp.Energy
