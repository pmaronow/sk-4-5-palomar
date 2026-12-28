module
public import MovingResidual

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {ν : Measure Level} [IsFiniteMeasure ν] {a b : ℝ}

def scoreRate (D : Trial) (z : Level) := 8*meanEnergy D z
def fluctuationRate (D : Trial) (z : Level) := 16*meanEnergy D z + 8*longitudinal D z

theorem score_control (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hν : ν ≤ freeMeasure D) :
    Control (law D) ν (Y D) (scoreRate D) := by
  refine ⟨subprob hν,Y_meas D,Y_bound D,(energy_integrable D ν).const_mul 8,
    fun z => mul_nonneg (by norm_num) (energy_nonneg D z),?_⟩
  intro s
  simp only [scoreRate,integral_const_mul]
  exact signed_square hN ht (Measure.restrict_le_self.trans hν)

theorem fluctuation_control (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hν : ν ≤ freeMeasure D) :
    Control (law D) ν (fluctuation D) (fluctuationRate D) := by
  have he := (energy_integrable D ν).const_mul 16
  have hl := (long_int (ν := ν) hN ht).const_mul 8
  refine ⟨subprob hν,fluctuation_meas hN ht,
    fun z ω => (centeredSelf_bound D z ω).trans (by norm_num),he.add hl,fun z => ?_,?_⟩
  · exact add_nonneg (mul_nonneg (by norm_num) (energy_nonneg D z))
      (mul_nonneg (by norm_num) (Thermal.residualVariance_nonneg _ _ _))
  intro s
  have hh : IntegrableOn (fun z => 16*meanEnergy D z) s ν := he.integrableOn
  have hh' : IntegrableOn (fun z => 8*longitudinal D z) s ν := hl.integrableOn
  unfold fluctuationRate
  rw [integral_add hh hh',integral_const_mul,integral_const_mul]
  exact fluctuation_square hN ht (Measure.restrict_le_self.trans hν)

variable {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
  {H : T → Point D → ℝ} {t : T → Level} {C E L ε : ℝ}

def payment (C E L B ε : ℝ) := 100*((C+L)*B+E*18)+ε

theorem Control.endpoint {G : Level → Point D → ℝ} {Q : Level → ℝ}
    (d : Control (law D) ν G Q) (h : Weight (law D) χ H C E)
    (m : Delay.Marginal χ (fun z => (t z:ℝ)) L)
    (ht : Measurable t) (hε : 0 < ε) :
    Majorant χ (fun z => ∫ ω, H z ω*(∫ q in below (t z), G q ω ∂ν)^2 ∂law D)
      (payment C E L (∫ q, Q q ∂ν) ε) := by
  let u := fun z => (t z:ℝ)
  have hm : Measurable u := continuous_subtype_val.measurable.comp ht
  have hp := d.toCurve.price h m hm (show (-1:ℝ)<1 by norm_num) hε
  have h₀ : below (-1) = ∅ := by
    ext z
    change (z:ℝ) ≤ -1 ↔ _
    exact iff_of_false (by linarith only [z.property.1]) (notMem_empty _)
  have h₁ : below 1 = univ := eq_univ_of_forall fun z => z.property.2
  refine (hp.mono ?_).enlarge ?_
  · filter_upwards with z
    have hz : z ∈ u ⁻¹' Ioc (-1) 1 := ⟨lt_of_lt_of_le (by norm_num) (t z).property.1,
      (t z).property.2⟩
    unfold moving
    rw [Set.indicator_of_mem hz]
    simp [square,curve,primitive,h₀]
  have hn : 0 ≤ ∫ q, Q q ∂ν := integral_nonneg d.nonneg
  have hw : reach ν 1 - reach ν (-1) ≤ 18 := by
    simp only [reach,h₁,h₀,measureReal_empty]
    linarith only [d.mass]
  simp only [primitive,h₁,h₀,setIntegral_empty,Measure.restrict_univ,sub_zero,payment]
  have ha := add_nonneg h.main m.bound
  have hb := h.error
  have hc : 50*√(1-(-1:ℝ)) ≤ 100 := by
    have hv : √(1-(-1:ℝ)) ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    linarith only [hv]
  apply add_le_add_left
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw hb)) (by positivity)) ?_
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end
end SKSharp.Moving
