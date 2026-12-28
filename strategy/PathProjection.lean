module
public import PathApprox
public import ScoreAverage
import all LowerProjectionTail
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open private projection_le_of_setIntegral from LowerProjectionTail

variable {D : Trial} {a b : Level} {V : Point D → Field D.N} {k : ℕ}

def riskRadius (D : Trial) (a b : Level) (k : ℕ) := √(4320 * k / elapsedClock D a b)

lemma riskRadius_nonneg : 0 ≤ riskRadius D a b k := Real.sqrt_nonneg _

lemma projBounded (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hV : Measurable[past D a] V)
    (hv : ∀ ω, ‖V ω‖ ≤ 1) (b : Level) :
    MemLp (fun ω => ⟪V ω,residual D b ω⟫_ℝ) ⊤ (law D) := by
  have hm := (hV.mono (pastLe hN ht a) le_rfl).inner (𝕜 := ℝ) (residualMeas hN ht b)
  refine MemLp.of_bound hm.aestronglyMeasurable 2 (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (hv ω) (residualNorm D b ω) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

lemma projSet (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a < b)
    (hV : Measurable[past D a] V) (hv : ∀ ω, ‖V ω‖ ≤ 1)
    (hk : 2 ≤ k) {s : Set (Point D)} (hs : MeasurableSet[past D a] s) :
    (∫ ω in s, |⟪V ω,residual D b ω⟫_ℝ|^(2*k) ∂law D) ≤
      riskRadius D a b k^(2*k) * (law D).real s := by
  have hT := positive ht hab
  have he := bridge hN ht (hV.mono (pastMono D hab.le) le_rfl) hv
  have he' : (∫ ω in s, |⟪V ω,residual D b ω⟫_ℝ|^(2*k) ∂law D) =
      ∫ ω in s, (score D V ω - physicalProjection D b (score D V) ω)^(2*k) ∂law D := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with ω hw
    rw [hw,pow_mul,sq_abs,pow_mul]
  rw [he',riskRadius,pow_mul,Real.sq_sqrt (by positivity)]
  exact (moments hN ht hab hV (.of_forall hv) hs k).trans
    (mul_le_mul_of_nonneg_right (testPrice hT hk) measureReal_nonneg)

lemma projMoment (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a < b)
    (hV : Measurable[past D a] V) (hv : ∀ ω, ‖V ω‖ ≤ 1) (hk : 2 ≤ k) :
    MomentBound (law D) (2*k) (fun ω => ⟪V ω,residual D b ω⟫_ℝ) (riskRadius D a b k) :=
  ⟨projBounded hN ht hV hv b,riskRadius_nonneg,by
    simpa using projSet hN ht hab hV hv hk MeasurableSet.univ⟩

lemma projWeighted (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a < b)
    (hV : Measurable[past D a] V) (hv : ∀ ω, ‖V ω‖ ≤ 1) (hk : 2 ≤ k)
    {u : Point D → ℝ} (hu : StronglyMeasurable[past D a] u) (hub : MemLp u ⊤ (law D))
    (hun : ∀ ω, 0 ≤ u ω) :
    (∫ ω, u ω * |⟪V ω,residual D b ω⟫_ℝ|^(2*k) ∂law D) ≤
      (∫ ω, u ω ∂law D) * riskRadius D a b k^(2*k) := by
  have hm := pastLe hN ht a
  let F := fun ω => |⟪V ω,residual D b ω⟫_ℝ|^(2*k)
  have hf : MemLp F ⊤ (law D) := Power.boundedPow (projBounded hN ht hV hv b).abs _
  have hle := projection_le_of_setIntegral hm (hf.integrable le_top)
    (riskRadius D a b k^(2*k)) (fun _ hs => projSet hN ht hab hV hv hk hs)
  rw [Delay.pull hm hu hub hf,← integral_mul_const]
  refine integral_mono_ae ((Delay.bounded_mul hub (hf.condExp le_top)).integrable le_top)
    ((hub.integrable le_top).mul_const _) ?_
  exact hle.mono fun ω h => mul_le_mul_of_nonneg_left h (hun ω)

end
end SKSharp.Path
