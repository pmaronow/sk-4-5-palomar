module
public import HighOverlap

@[expose] public section

open MeasureTheory QuantitativePaper QuantitativeFollowup SpinGlass Filter Set SKUpper
open scoped Classical Topology NNReal ENNReal

namespace SKSharp.TwoCopy
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} {β a t ρ R : ℝ}

def driftAdmissible (n : ℕ) (β a R : ℝ) :=
  128*(1+|β|)^4*a^2+(radius n)^4 ≤ R^4

lemma tilted_sqrt (h : driftAdmissible n β a R) :
    Real.exp ((1+|β|)^2*n*a^2) *
      Real.sqrt (((n:ℝ)+1)*Real.exp (-((n:ℝ)*R^4)/(64*(1+|β|)^2))) ≤
    Real.sqrt (((n:ℝ)+1)*Real.exp (-((n:ℝ)*radius n^4)/(64*(1+|β|)^2))) := by
  rw [← Real.sqrt_sq (Real.exp_pos ((1+|β|)^2*n*a^2)).le,← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [sq,← Real.exp_add,mul_left_comm,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  unfold driftAdmissible at h
  rw [← sub_nonpos]
  have hm := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)
  field_simp
  linarith only [hm]

lemma exceptional_at (hn : 0 < n) (μ : Paper.ParisiMeasure) (ht : t ≤ 1)
    (h : driftAdmissible n β a R) {E : Set (Couplings n)}
    (hE : MeasurableSet E)
    (hp : (SKMeanBias.couplingLaw n).real E ≤
      ((n:ℝ)+1)*Real.exp (-((n:ℝ)*R^4)/(64*(1+|β|)^2))) :
    (vectorMeasureDisorderTilt (n:=n) μ β t a).real {ω | ω.1.1 ∈ E} ≤
      Real.sqrt (((n:ℝ)+1)*Real.exp (-((n:ℝ)*radius n^4)/(64*(1+|β|)^2))) := by
  let A : Set (Couplings n × ℝ) := Prod.fst ⁻¹' E
  have ha : MeasurableSet A := hE.preimage measurable_fst
  have he : (vectorDisorderBrownianMeasure n).real (Prod.fst ⁻¹' A) =
      (SKMeanBias.couplingLaw n).real E := by
    rw [measureReal_def,measureReal_def,← Measure.map_apply measurable_fst ha,
      (hasLaw_initialVectorDisorder n).map_eq]
    unfold A completionLaw
    rw [← Measure.map_apply measurable_fst hE,Measure.map_fst_prod,measure_univ,one_smul]
    rfl
  have hb := disorderTilt_event_le hn μ β t a ht (ha.preimage measurable_fst)
  rw [he] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp) (Real.exp_nonneg _)).trans
    (tilted_sqrt h))

lemma tailMass_nonneg (g : Couplings n) (β u : ℝ) : 0 ≤ tailMass β g u := by
  rw [tailMass_eq_oldWeight]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    ite_nonneg (mul_nonneg (oldWeight_pos _ _ _).le (oldWeight_pos _ _ _).le) le_rfl

end
end SKSharp.TwoCopy
