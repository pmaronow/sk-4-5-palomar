module
public import SKUpper.Assemblies.III.RouteTiedTaggedRecordScore
import FRSB.ForwardIntegralSmooth
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace SKUpper.Route

theorem hasDerivAt_likelihoodIntegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (logWeight score : ℝ → Ω → ℝ) (payoff : Ω → ℝ) (x C : ℝ)
    (hC : 0 ≤ C) (hpay : Measurable payoff) (hmeas : ∀ y, Measurable (logWeight y))
    (hs : Measurable (score x))
    (hi : Integrable (fun w => payoff w * Real.exp (logWeight x w)) μ)
    (hd : ∀ y w, HasDerivAt (fun z => logWeight z w) (score y w) y)
    (hbound : ∀ y w, ‖score y w‖ ≤ C) :
    HasDerivAt (fun y => ∫ w, payoff w * Real.exp (logWeight y w) ∂μ)
      (∫ w, payoff w * Real.exp (logWeight x w) * score x w ∂μ) x := by
  let U := Ioo (x-1) (x+1)
  let f := fun y w => payoff w * Real.exp (logWeight y w)
  let d := fun y w => f y w * score y w
  let bound := fun w => (C * Real.exp C) * ‖f x w‖
  have hU : U ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hf (y : ℝ) : Measurable (f y) :=
    hpay.mul (Real.continuous_exp.measurable.comp (hmeas y))
  have hD : Measurable (d x) := (hf x).mul hs
  have derivative (y : ℝ) (w : Ω) : HasDerivAt (fun z => f z w) (d y w) y := by
    have h := (hd y w).exp.const_mul (payoff w)
    simpa only [f,d,mul_assoc] using h
  have comparison (y : ℝ) (hy : y ∈ U) (w : Ω) :
      Real.exp (logWeight y w) ≤ Real.exp C * Real.exp (logWeight x w) := by
    have lip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := (univ : Set ℝ)) (f := fun z => logWeight z w) (f' := fun z => score z w)
      (fun z _ => (hd z w).hasDerivWithinAt) (fun z _ => hbound z w)
      convex_univ (mem_univ x) (mem_univ y)
    have dist : ‖y - x‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h : logWeight y w ≤ C + logWeight x w := by
      rw [Real.norm_eq_abs] at lip
      have he := (le_abs_self (logWeight y w - logWeight x w)).trans
        (lip.trans ((mul_le_mul_of_nonneg_left dist hC).trans_eq (mul_one C)))
      linarith
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 h
  have hb (w : Ω) (y : ℝ) (hy : y ∈ U) : ‖d y w‖ ≤ bound w := by
    have hw : ‖f y w‖ ≤ Real.exp C * ‖f x w‖ := by
      unfold f
      simp only [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (comparison y hy w) (norm_nonneg _)).trans_eq (by ring)
    change ‖f y w * score y w‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul hw (hbound y w) (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).trans_eq (by
      unfold bound
      ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := d) (bound := bound) (s := U) hU
    (.of_forall fun y => (hf y).aestronglyMeasurable) hi hD.aestronglyMeasurable
    (.of_forall hb) (hi.norm.const_mul _) (.of_forall fun w y _ => derivative y w)).2

open QuantitativePaper QuantitativeFollowup
open scoped BigOperators Classical

def taggedFixedScoreEnvelope {v k : ℕ} (T : MarkedSkeleton v k) : ℝ :=
  (k : ℝ) + ∑ i, ((outgoingCount T i : ℝ) + 1) + (v+1 : ℕ) + 1

def TaggedFixedScoreBoundV1Statement : Prop :=
  ∀ (D : Trial) (v k : ℕ) (T : MarkedSkeleton v k)
    (w : Fin (v+1) → VectorBrownianSample 1) (offset : Fin (v+1) → ℝ)
    (σ : Fin k → Bool) (x : ℝ),
    ‖scalarTreeRecordInputScore D T w offset σ x‖ ≤ taggedFixedScoreEnvelope T

def TaggedFixedScoreBorelV1Statement : Prop :=
  ∀ (D : Trial) (v k : ℕ) (T : MarkedSkeleton v k) (Ω : Type) [MeasurableSpace Ω]
    (w : Ω → Fin (v+1) → VectorBrownianSample 1) (offset : Ω → Fin (v+1) → ℝ)
    (σ : Ω → Fin k → Bool), Measurable w → Measurable offset → Measurable σ → ∀ x : ℝ,
    Measurable (fun z => scalarTreeRecordExponent D T (w z) (offset z) (σ z) x) ∧
    Measurable (fun z => scalarTreeRecordInputScore D T (w z) (offset z) (σ z) x)

theorem hasDerivAt_taggedRecordIntegral
    (bounded : TaggedFixedScoreBoundV1Statement) (borel : TaggedFixedScoreBorelV1Statement)
    {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Ω → Fin (v+1) → VectorBrownianSample 1) (offset : Ω → Fin (v+1) → ℝ)
    (σ : Ω → Fin k → Bool) (hw : Measurable w) (ho : Measurable offset) (hσ : Measurable σ)
    (offsets : ∀ z i, i ≠ 0 → offset z i =
      edgeField (responseScalarRow D) (T.level (T.parent i)) (fun _ => offset z (T.parent i))
        (w z i) (T.level i) 0)
    (payoff : Ω → ℝ) (hp : Measurable payoff) (x : ℝ)
    (hi : Integrable (fun z => payoff z *
      Real.exp (scalarTreeRecordExponent D T (w z) (offset z) (σ z) x)) μ) :
    HasDerivAt (fun y => ∫ z, payoff z *
      Real.exp (scalarTreeRecordExponent D T (w z) (offset z) (σ z) y) ∂μ)
      (∫ z, payoff z * Real.exp (scalarTreeRecordExponent D T (w z) (offset z) (σ z) x) *
        scalarTreeRecordInputScore D T (w z) (offset z) (σ z) x ∂μ) x := by
  let exponent := fun y z => scalarTreeRecordExponent D T (w z) (offset z) (σ z) y
  let score := fun y z => scalarTreeRecordInputScore D T (w z) (offset z) (σ z) y
  have hm := borel D v k T Ω w offset σ hw ho hσ
  refine hasDerivAt_likelihoodIntegral μ exponent score payoff x (taggedFixedScoreEnvelope T)
    (by unfold taggedFixedScoreEnvelope; positivity) hp (fun y => (hm y).1) (hm x).2 hi ?_ ?_
  · intro y z
    have hd := scalarTreeRecordDensity_hasDerivAt D T clock mass (w z) (offset z) (σ z) y (offsets z)
    have hl := hd.log (Real.exp_ne_zero _)
    simpa [exponent,score,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hl
  · exact fun y z => bounded D v k T (w z) (offset z) (σ z) y

end SKUpper.Route
