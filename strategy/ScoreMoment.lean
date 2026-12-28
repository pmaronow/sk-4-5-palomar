module
public import ScoreVariance

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open Set Filter FourPapersCommon SpinGlass SpinGlass.Targets
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Planted
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

namespace Test
variable (T : Test)

lemma from_powers {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : Ω → ℝ} (hf : MemLp F ⊤ P) (hg : MemLp G ⊤ P) (hn : 0 ≤ᵐ[P] G)
    (hp : ∀ c : ℝ, ∀ m : ℕ, variance (fun x => (F x-c)^(m+1)) P ≤
      ∫ x, (((m:ℝ)+1)*(F x-c)^m)^2 * G x ∂P) (m : ℕ) :
    (∫ x, ((F x - (∫ z, F z ∂P))^2)^(m+1) ∂P) ≤
      (1+((m:ℝ)+1)^2)^(m+1) * ∫ x, G x^(m+1) ∂P := by
  let c := ∫ z, F z ∂P
  let Z := fun x => F x-c
  have hz : MemLp Z ⊤ P := hf.sub (memLp_const c)
  have h₀ : (∫ x, Z x ∂P) = 0 := by
    unfold Z
    rw [integral_sub (hf.integrable le_top) (integrable_const _)]
    simp [c]
  have h₁ : Var[Z; P] ≤ 1 * ∫ x, G x ∂P := by
    simpa [Z] using hp c 0
  have h₂ : Var[fun x => Z x^(m+1); P] ≤ ((m:ℝ)+1)^2 * ∫ x, (Z x^2)^m*G x ∂P := by
    rw [← integral_const_mul]
    refine (hp c m).trans_eq (integral_congr_ae (.of_forall fun x => ?_))
    change (((m:ℝ)+1)*Z x^m)^2*G x = ((m:ℝ)+1)^2*((Z x^2)^m*G x)
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm m 2,mul_assoc]
  exact Power.twoTests m hz hg hn h₀ zero_le_one (sq_nonneg _) h₁ h₂

theorem moment {K B : ℝ} (hr : T.Regular K B) (hn : 0 < n)
    (μ : Paper.ParisiMeasure) (a β t : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (ha : a ∈ Icc (0:ℝ) 1) (hμ : μ ∈ scalarFloor a) (m : ℕ) :
    let P := vectorMeasureSpinPathLaw (n := n) μ β t a ht.le
    let F := T.average (n := n) μ a β t ht.le
    let G := T.energy (n := n) μ a β t ht.le
    (∫ x, ((F x - (∫ z, F z ∂P))^2)^(m+1) ∂P) ≤
      (1+((m:ℝ)+1)^2)^(m+1) * ∫ x, G x^(m+1) ∂P := by
  let P := vectorMeasureSpinPathLaw (n := n) μ β t a ht.le
  have : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability μ β t a ht.le
  have hf : MemLp (T.average μ a β t ht.le) ⊤ P :=
    MemLp.of_bound (T.average_meas hr μ a β t ht.le).aestronglyMeasurable _
      (.of_forall (T.average_bound hr μ a β t ht.le ha))
  have hg : MemLp (T.energy μ a β t ht.le) ⊤ P :=
    MemLp.of_bound (T.energy_meas hr μ a β t ht.le).aestronglyMeasurable _
      (.of_forall (T.energy_bound hr μ a β t ht.le ha))
  exact from_powers hf hg (.of_forall (T.energy_nonneg μ a β t ht))
    (T.power_variance hr hn μ a β t hβ ht ha hμ) m

end Test

end
end SKSharp.Planted
