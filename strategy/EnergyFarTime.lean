module
public import EnergyFarMoment
public import EnergyBudget

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

def farSqRate (D : Trial) (η x : ℝ) (ω : Path.Point D) : ℝ := farRoot D η (realLevel x) ω ^ 2

def farMajorant (D : Trial) (η : ℝ) (a b : Level) (ω : Path.Point D) : ℝ :=
  ∫ x in Ioc (a:ℝ) (b:ℝ), farSqRate D η x ω

theorem farSqRate_meas (D : Trial) (η : ℝ) : Measurable (fun p : Path.Point D × ℝ => farSqRate D η p.2 p.1) := by
  let T : Path.Point D × ℝ → Level × Path.Point D := fun p => (realLevel p.2,p.1)
  have he : Measurable realLevel := continuous_projIcc.measurable
  have hT : Measurable T := (he.comp measurable_snd).prodMk measurable_fst
  have hM : Measurable ((Function.uncurry (farRoot D η)) ∘ T) := (measurable_farRoot D η).comp hT
  exact hM.pow_const 2

theorem farSqRate_bounds (D : Trial) (η x : ℝ) (ω : Path.Point D) :
    farSqRate D η x ω ∈ Icc (0:ℝ) (4*clockMass D.N D.β D.ρ) := by
  have h := farRoot_bounds D η (realLevel x) ω
  refine ⟨sq_nonneg _,?_⟩
  exact (pow_le_pow_left₀ h.1 h.2 2).trans_eq (by rw [mul_pow,Real.sq_sqrt (clockMass_nonneg D)]; ring)

theorem farMajorant_meas (D : Trial) (η : ℝ) (a b : Level) : Measurable (farMajorant D η a b) :=
  (farSqRate_meas D η).stronglyMeasurable.integral_prod_right'.measurable

theorem farMajorant_bounds (D : Trial) (η : ℝ) (a b : Level) (hab : a ≤ b) (ω : Path.Point D) :
    farMajorant D η a b ω ∈ Icc (0:ℝ) (4*clockMass D.N D.β D.ρ*((b:ℝ)-a)) := by
  refine ⟨integral_nonneg fun x => (farSqRate_bounds D η x ω).1,?_⟩
  have hh := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc (a:ℝ) (b:ℝ)))
    (f := fun x => farSqRate D η x ω) (.of_forall fun x =>
      (Real.norm_of_nonneg (farSqRate_bounds D η x ω).1).trans_le (farSqRate_bounds D η x ω).2)
  rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hh
  exact (le_abs_self _).trans hh

theorem farMajorant_moment (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {η : ℝ} (hη : 0 < η)
    (a b : Level) (hab : a ≤ b) (k : ℕ) (hk : 2 ≤ k) {B : ℝ} (hB : 0 ≤ B)
    (hTail : ∀ q ∈ Icc a b, tailClock D η q ≤ B) :
    lpNorm (farMajorant D η a b) (k:ENNReal) (Path.law D) ≤ 4320*k*B^2*((b:ℝ)-a) := by
  let ν := volume.restrict (Ioc (a:ℝ) (b:ℝ))
  let F := fun p : Path.Point D × ℝ => farSqRate D η p.2 p.1
  let C := 4320*(k:ℝ)*B^2
  have hC : 0 ≤ C := by unfold C; positivity
  have he : ∀ᵐ x ∂ν, (∫ ω : Path.Point D,F (ω,x)^k ∂Path.law D) ≤ C^k := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc (a:ℝ) (b:ℝ)))] with x hx
    have hq : realLevel x ∈ Icc a b := ⟨(realLevel_endpoint a) ▸ realLevel_mono hx.1.le,
      (realLevel_endpoint b) ▸ realLevel_mono hx.2⟩
    have hM := (farRootSq_moment D hN hρ hη (realLevel x) k hk hB (hTail _ hq)).bound
    have hAbs (ω : Path.Point D) : |farRoot D η (realLevel x) ω^2| = farRoot D η (realLevel x) ω^2 :=
      abs_of_nonneg (sq_nonneg _)
    simp_rw [hAbs] at hM
    exact hM
  have h := integral_lpNorm_le_envelope (P:=Path.law D) (ν:=ν) F (farSqRate_meas D η)
    (4*clockMass D.N D.β D.ρ) (fun p => farSqRate_bounds D η p.2 p.1) k (by omega)
    (fun _ => C) (integrable_const C) (.of_forall fun _ => hC) he
  change lpNorm (farMajorant D η a b) (k:ENNReal) (Path.law D) ≤ _ at h
  rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab),mul_comm] at h
  exact h

end
end SKSharp.Energy
