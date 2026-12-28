module
public import EnergyThermalStageGrowth
public import EnergyThermalSignedRestoration
public import EnergyThermalWeightedJoin

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Spine SKSharp.Path
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

structure SignedWeightedScales where
  β : ℝ
  cutoff : ℝ
  cdfLower : ℝ
  cdfUpper : ℝ
  gap : ℝ
  longitudinal : ℝ
  score : ℝ
  variation : ℝ
  marginal : ℝ
  stem : ℝ
  stemCdf : ℝ
  moments : ℝ
  fourth : ℝ
  traceOrder : ℕ
  budgetOrder : ℕ

namespace SignedWeightedScales

def side (s : SignedWeightedScales) (k : ℕ) : ℝ :=
  (s.moments*((2*k:ℕ):ℝ)^7)^(2*k)

def eighth (s : SignedWeightedScales) (d : ℕ) : ℝ :=
  (s.moments*(8:ℝ)^7*Sides.price d 16)^8*s.β^4

def trace (s : SignedWeightedScales) (d : ℕ) : ℝ :=
  s.β^2*Sides.price d s.traceOrder

def detached (s : SignedWeightedScales) (d : ℕ) : ℝ :=
  √(s.marginal*s.longitudinal)*√((2*s.trace d+s.trace d)/2)

def stemPrice (s : SignedWeightedScales) (k : ℕ) : ℝ :=
  s.stem*√(4+4*√(s.side k))+2*s.stem*√(4320*√(s.side k)/s.stemCdf^2)

def jointHeat (s : SignedWeightedScales) : ℝ :=
  jointRemainderFactor (s.β^2) 1 6*√(rankMassBudget 2)

def ranked (s : SignedWeightedScales) (d k : ℕ) : ℝ :=
  weightedRankedChargeConstant (s.side k) (s.eighth d)
    (s.β^2*(16*(1+s.side k)+64)) (Sides.price d s.budgetOrder) s.fourth (s.β^2)
    ((2:ℝ)^(k+1)*s.β^8)

def firstPrice (k : ℕ) : ℝ := 4*(1+(k:ℝ)*2^k)

def error (s : SignedWeightedScales) (d k : ℕ) : ℝ :=
  weightedRankErrorConstant s.jointHeat (firstPrice k) (s.marginal*s.longitudinal)
    (s.marginal*s.longitudinal) (s.trace d) (√(s.side k)) (16*s.β^2)
    (s.ranked d k) (signedRestoreConstant s.β k) (s.detached d) (s.β^2)

def slope (s : SignedWeightedScales) (d k : ℕ) : ℝ :=
  weightedRankSlopeConstant s.jointHeat (firstPrice k) (s.ranked d k) (s.stemPrice k) (s.β^2)

def total (s : SignedWeightedScales) (d k : ℕ) : ℝ :=
  weightedThermalConstant s.β s.cutoff s.gap s.cdfLower s.cdfUpper (s.side k) (s.trace d)
    (Sides.price d s.budgetOrder) (s.β^2) s.variation 1 s.longitudinal s.score 1
    (s.error d k) (s.slope d k)

structure Positive (s : SignedWeightedScales) : Prop where
  cutoff : 0 < s.cutoff
  cdfLower : 0 < s.cdfLower
  cdfUpper : 0 ≤ s.cdfUpper
  gap : 0 < s.gap
  longitudinal : 0 < s.longitudinal
  score : 0 < s.score
  variation : 0 < s.variation
  marginal : 0 < s.marginal
  stem : 0 < s.stem
  stemCdf : 0 < s.stemCdf
  moments : 0 < s.moments
  fourth : 0 < s.fourth

theorem total_stageSmall (s : SignedWeightedScales) (h : s.Positive) (J : ℕ) :
    StageSmall J s.total := by
  have hCut := h.cutoff
  have hCDF := h.cdfLower
  have hC := h.cdfUpper
  have hGap := h.gap
  have hQ := h.longitudinal
  have hS := h.score
  have hK := h.variation
  have hD := h.marginal
  have hStem := h.stem
  have hSC := h.stemCdf
  have hM := h.moments
  have hFour := h.fourth
  obtain ⟨G,hG⟩ := StageSmall.moment_order (2*J) hM.le
  have hSide : StageSmall J (fun _ k => s.side k) := by
    refine ⟨G,fun d k hk => hG d (2*k) ?_⟩
    linarith only [Nat.mul_le_mul_left 2 hk]
  have hTrace : StageSmall J (fun d _ => s.trace d) :=
    (StageSmall.price J s.traceOrder).const_mul (sq_nonneg _)
  have hEight : StageSmall J (fun d _ => s.eighth d) := by
    unfold eighth
    exact (((StageSmall.price J 16).const_mul (by positivity)).pow 8).mul_const (by positivity)
  have hDet : StageSmall J (fun d _ => s.detached d) := by
    unfold detached
    exact (((hTrace.const_mul (by norm_num : (0:ℝ) ≤ 2)).add hTrace).div_const
      (by norm_num : (0:ℝ) ≤ 2)).sqrt.const_mul (Real.sqrt_nonneg _)
  have hStem' : StageSmall J (fun _ k => s.stemPrice k) := by
    unfold stemPrice
    exact (((StageSmall.const J (by norm_num : (0:ℝ) ≤ 4)).add (hSide.sqrt.const_mul
      (by norm_num : (0:ℝ) ≤ 4))).sqrt.const_mul hStem.le).add
      (((hSide.sqrt.const_mul (by norm_num : (0:ℝ) ≤ 4320)).div_const
        (by positivity : 0 ≤ s.stemCdf^2)).sqrt.const_mul (by positivity))
  have hPow : StageSmall J (fun _ k => (2:ℝ)^k) := StageSmall.two_pow_order J
  have hFirst : StageSmall J (fun _ k => firstPrice k) := by
    unfold firstPrice
    exact ((StageSmall.const J zero_le_one).add ((StageSmall.order J).mul hPow)).const_mul (by norm_num)
  have hRestore : StageSmall J (fun _ k => signedRestoreConstant s.β k) := by
    unfold signedRestoreConstant
    exact ((((StageSmall.order J).const_mul (by norm_num : (0:ℝ) ≤ 4)).mul hPow).add
      (StageSmall.const J (by positivity))).const_mul (by unfold restorationFactor; positivity)
  have hRank : StageSmall J s.ranked := by
    unfold ranked weightedRankedChargeConstant
    have hL : StageSmall J (fun d k => 4*(√(s.side k)*√(s.eighth d)+s.β^2*(16*(1+s.side k)+64))) := by
      have hError := (((StageSmall.const J zero_le_one).add hSide).const_mul (by norm_num : (0:ℝ) ≤ 16)).add
        (StageSmall.const J (by norm_num : (0:ℝ) ≤ 64))
      exact ((hSide.sqrt.mul hEight.sqrt).add (hError.const_mul (sq_nonneg _))).const_mul (by norm_num)
    have hR : StageSmall J (fun d _ => 20*(Sides.price d s.budgetOrder*s.fourth+16*s.β^2)) := by
      exact (((StageSmall.price J s.budgetOrder).mul_const hFour.le).add
        (StageSmall.const J (by positivity))).const_mul (by norm_num)
    have hB : StageSmall J (fun _ k => (2:ℝ)^(k+1)*s.β^8) := by
      simpa only [pow_succ] using (hPow.mul_const (by norm_num : (0:ℝ) ≤ 2)).mul_const
        (by positivity : 0 ≤ s.β^8)
    exact (hB.mul (hL.add hR)).const_mul (by norm_num)
  have hHeat : 0 ≤ s.jointHeat := by unfold jointHeat jointRemainderFactor SKRow.Schedule.partitionLoss; positivity
  have hErr : StageSmall J s.error := by
    unfold error weightedRankErrorConstant
    have hW : StageSmall J (fun d k => 2*(s.marginal*s.longitudinal+s.marginal*s.longitudinal)+
        2*s.trace d+16*s.β^2*(1+√(s.side k))) :=
      ((StageSmall.const J (by positivity)).add (hTrace.const_mul (by norm_num : (0:ℝ) ≤ 2))).add
        (((StageSmall.const J zero_le_one).add hSide.sqrt).const_mul (by positivity))
    have ha := (((hFirst.mul hW).sqrt.const_mul hHeat).mul hRank.sqrt)
    have hb := hRestore.mul ((StageSmall.const J zero_le_one).add hSide.sqrt)
    have hc := ((hDet.const_mul (by norm_num : (0:ℝ) ≤ 864)).const_mul (by norm_num : (0:ℝ) ≤ 2)).const_mul
      (by positivity : 0 ≤ 2*s.β^2)
    exact (ha.add hb).add hc
  have hSl : StageSmall J s.slope := by
    unfold slope weightedRankSlopeConstant
    exact (((hFirst.const_mul (by norm_num : (0:ℝ) ≤ 2)).sqrt.const_mul hHeat).mul hRank.sqrt).add
      (((hStem'.const_mul (by norm_num : (0:ℝ) ≤ 16)).const_mul (by norm_num : (0:ℝ) ≤ 2)).const_mul
        (by positivity : 0 ≤ 2*s.β^2))
  have hWE : StageSmall J (fun d k => weightedThermalEConstant s.β s.cutoff s.cdfLower s.cdfUpper
      (√(s.side k)) (s.trace d)) := by
    unfold weightedThermalEConstant
    exact ((((hSide.sqrt.const_mul (by norm_num : (0:ℝ) ≤ 17280)).div_const
      (sq_nonneg s.cdfLower)).const_mul (by positivity : 0 ≤ 4*s.β^2)).mul_const
      (by positivity : 0 ≤ 2*s.cdfUpper/s.cutoff)).add (hTrace.const_mul (Real.sqrt_nonneg _))
  have hWL : StageSmall J (fun d _ => weightedThermalLConstant s.β (Sides.price d s.budgetOrder)
      (s.β^2) s.variation 1 s.longitudinal s.score 1) := by
    unfold weightedThermalLConstant Moving.payment
    let hP := (StageSmall.price J s.budgetOrder).add (StageSmall.const J zero_le_one)
    have hB := ((hP.mul_const hS.le).add (StageSmall.const J (by positivity : 0 ≤ s.β^2*18))).const_mul
      (by norm_num : (0:ℝ) ≤ 100)
    have ha := (((hB.add (StageSmall.const J zero_le_one)).const_mul (by norm_num : (0:ℝ) ≤ 24)).const_mul
      (sq_nonneg s.variation)).sqrt
    have hb := (((hP.mul_const (by positivity : 0 ≤ 24*s.score)).add
      (StageSmall.const J (by positivity : 0 ≤ 16^2*s.β^2))).sqrt).const_mul (by positivity : 0 ≤ s.variation/2)
    have hc := ((hP.mul_const hQ.le).add (StageSmall.const J (by positivity : 0 ≤ 4*s.β^2))).sqrt.const_mul
      (by positivity [signedTripleConstant_nonneg s.β] : 0 ≤ 1+4*signedTripleConstant s.β)
    exact (ha.add hb).add hc
  unfold total weightedThermalConstant
  have hDen : 0 ≤ s.gap*s.cutoff^2 := by positivity
  have ha := (hErr.add (hWE.const_mul (sq_nonneg s.β))).div_const hDen
  have hb := ((hSl.add (hWL.const_mul (sq_nonneg s.β))).div_const hDen).pow 2
  exact (((ha.add hb).const_mul (by norm_num : (0:ℝ) ≤ 2)).add (StageSmall.const J zero_le_one))

end SignedWeightedScales
end
end SKSharp.Energy
