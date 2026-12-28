module
public import UWindowPhysical
public import SidesChain

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.Path

theorem center_endpoint {D : Trial} {W G A Q ξ : ℝ} {n k : ℕ} {q : Level}
    {d : Flank.Chain D W G} (h : d.Prices n A) (hG : 0 ≤ G) (hQ : 0 ≤ Q) (hξ : 0 < ξ)
    (hq : q ∈ Icc (d.l 1) (d.r 1)) (hqt : q < d.r 1)
    (hClock : ξ/W^2 ≤ elapsedClock D q (d.r 1)) (hk : 2 ≤ k) (hp : 2*k ≤ n+2)
    (hA : A ≤ Q*(k:ℝ)^7) :
    let H := 8*LowerChain.endpointCoefficient G Q ξ
    MomentBound (law D) k (fun ω => Y D q ω/W) (H*(k:ℝ)^7) ∧
      replicaMoment D q W k ≤ (H*(k:ℝ)^7)^k := by
  let C := LowerChain.endpointCoefficient G Q ξ
  let B := (C/36)*(k:ℝ)^7*W
  have hW := d.active
  obtain ⟨hB,hCost,hRisk⟩ := LowerChain.endpoint_costs hW hG hQ hξ hClock hk hA
  change 0 < B at hB
  change 2*riskRadius D q (d.r 1) k ≤ B at hRisk
  have hCost' : G*W+6*Flank.Chain.bound W G A 1 ≤ 8*B := by
    simpa only [pow_one] using Sides.scale_bound hG hW hCost 1
  have hRisk' : 2*riskRadius D q (d.r 1) k ≤ 8*B := hRisk.trans (by linarith only [hB])
  have he := h.endpoint 1 hq (right_mem_Icc.mpr (d.frame 1).ordered) hqt hk hp
    (mul_pos (by norm_num) hB) hCost' hRisk' W
  have heq : |W⁻¹| * (36*(8*B)) = (8*C)*(k:ℝ)^7 := by
    unfold B
    rw [abs_of_nonneg (inv_nonneg.mpr hW.le)]
    field_simp
  change MomentBound (law D) k (fun ω => Y D q ω/W) (|W⁻¹| * (36*(8*B))) ∧
    replicaMoment D q W k ≤ (|W⁻¹| * (36*(8*B)))^k at he
  rwa [heq] at he

theorem normalized_trivial (D : Trial) (q : Level) {W : ℝ} (hW : 0 < W) (k : ℕ) :
    MomentBound (law D) k (fun ω => Y D q ω/W) (4/W) ∧
      replicaMoment D q W k ≤ (4/W)^k := by
  have hm : Measurable (fun ω => Y D q ω/W) :=
    ((Y_meas D).comp (measurable_const.prodMk measurable_id)).div_const _
  have hY : ∀ ω, |Y D q ω/W| ≤ 4/W := fun ω => by
    rw [abs_div,abs_of_pos hW]
    exact div_le_div_of_nonneg_right (Y_bound D q ω) hW.le
  refine ⟨⟨MemLp.of_bound hm.aestronglyMeasurable (4/W)
    (.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hY ω),
    by positivity,?_⟩,?_⟩
  · exact (integral_mono_of_nonneg (.of_forall fun _ => by positivity) (integrable_const _)
      (.of_forall fun ω => pow_le_pow_left₀ (abs_nonneg _) (hY ω) k)).trans_eq (by simp)
  · have : IsProbabilityMeasure (replicaLaw D q) :=
      vectorConditionalReplicaLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
    unfold replicaMoment
    refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity) (integrable_const ((4/W)^k))
      (.of_forall fun z => ?_)).trans_eq (by simp)
    have h : |overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (abs_vectorOverlap_le_one D.positiveSize _ _)
        ((abs_of_nonneg (mean01 D q).1).trans_le (mean01 D q).2)).trans_eq (by norm_num))
    rw [abs_div,abs_of_pos hW]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (h.trans (by norm_num)) hW.le) _

theorem normalized_large_order {n k : ℕ} {W : ℝ} (hn : 0 < n) (hW : radius n ≤ W)
    (hk : ((2*k:ℕ):ℝ) > ((SKSharp.BudgetScale.root n)⁻¹)^16) :
    4/W ≤ 512*(k:ℝ)^7 := by
  let t := SKSharp.BudgetScale.root n
  have ht := SKSharp.BudgetScale.root_pos hn
  have ht₁ := SKSharp.BudgetScale.root_le hn
  have hInv : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht₁
  have hk' : (t⁻¹)^16 ≤ 2*(k:ℝ) := by exact_mod_cast hk.le
  have hK : (t⁻¹)^112 ≤ 128*(k:ℝ)^7 := by
    rw [show (112:ℕ)=16*7 by decide,pow_mul,show 128*(k:ℝ)^7 = (2*(k:ℝ))^7 by ring]
    exact pow_le_pow_left₀ (pow_nonneg (inv_nonneg.mpr ht.le) 16) hk' 7
  have hL : 1/(radius n) ≤ (t⁻¹)^112 := by
    have h : (t⁻¹)^100 ≤ (t⁻¹)^112 :=
      pow_le_pow_right₀ hInv (by decide)
    have he : (t⁻¹)^100 = 1/radius n := by
      rw [inv_pow,show t^100 = radius n from SKSharp.BudgetScale.root_pow n,one_div]
    rwa [he] at h
  calc
    _ ≤ 4/radius n := div_le_div_of_nonneg_left (by norm_num) (radius_pos hn) hW
    _ ≤ 4*((t⁻¹)^112) := by
      rw [div_eq_mul_inv,← one_div (radius n)]
      exact mul_le_mul_of_nonneg_left hL (by norm_num)
    _ ≤ _ := by linarith only [hK]

end
end SKSharp.UpperFlank
