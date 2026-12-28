module
public import EnergyThermalUpperGrowth
public import EnergyThermalUpperStemRate
public import EnergyThermalSignedConstants

@[expose] public section

open Set MeasureTheory SKUpper
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Spine SKSharp.Path
open scoped ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal SKSharp.UpperFlank
set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

structure UpperWeightedScales where
  β : ℝ
  cutoffFactor : ℝ
  cdfLower : ℝ
  cdfUpper : ℝ
  gap : ℝ
  longitudinal : ℝ
  score : ℝ
  variation : ℝ
  stemWidth : ℝ
  stemDensity : ℝ
  stemPoint : ℝ
  moments : ℝ
  traceOrder : ℕ
  budgetOrder : ℕ

namespace UpperWeightedScales

def cutoff (s : UpperWeightedScales) (A : ℝ) : ℝ := (s.cutoffFactor*A^2)⁻¹
def tail (s : UpperWeightedScales) (A : ℝ) : ℝ := s.longitudinal/(s.cutoff A)^2
def scoreTail (s : UpperWeightedScales) (A : ℝ) : ℝ := s.score/s.cutoff A
def side (s : UpperWeightedScales) (k : ℕ) : ℝ := (s.moments*((2*k:ℕ):ℝ)^7)^(2*k)
def sideHigh (s : UpperWeightedScales) (k : ℕ) : ℝ := (s.moments*((10*k:ℕ):ℝ)^7)^(10*k)
def eighth (s : UpperWeightedScales) (A : ℝ) : ℝ := (s.moments*(8:ℝ)^7)^8*s.β^4*A^10
def trace (s : UpperWeightedScales) (d : ℕ) (A : ℝ) : ℝ := Sides.price d s.traceOrder*A^6
def detached (s : UpperWeightedScales) (d : ℕ) (A : ℝ) : ℝ :=
  √(s.tail A)*√((2*s.trace d A+s.trace d A)/2)
def stemPrice (s : UpperWeightedScales) (k : ℕ) (A : ℝ) : ℝ :=
  upperStemConstant s.β s.stemDensity s.stemWidth s.stemPoint (s.side k) (s.sideHigh k) (s.cdfLower*s.cutoff A)

def jointHeat (s : UpperWeightedScales) : ℝ :=
  jointRemainderFactor (s.β^2) 1 6*√(rankMassBudget 2)

def ranked (s : UpperWeightedScales) (d k : ℕ) (A : ℝ) : ℝ :=
  weightedRankedChargeConstant (s.side k) (s.eighth A)
    (s.β^2*(16*(1+s.side k)+64)) (Sides.price d s.budgetOrder) 1 (s.β^2)
    ((2:ℝ)^(k+1)*s.β^8)

def error (s : UpperWeightedScales) (d k : ℕ) (A : ℝ) : ℝ :=
  weightedRankErrorConstant s.jointHeat (SignedWeightedScales.firstPrice k) (s.tail A)
    (s.tail A) (s.trace d A) (√(s.side k)) (16*s.β^2)
    (s.ranked d k A) (signedRestoreConstant s.β k) (s.detached d A) (s.β^2)

def slope (s : UpperWeightedScales) (d k : ℕ) (A : ℝ) : ℝ :=
  weightedRankSlopeConstant s.jointHeat (SignedWeightedScales.firstPrice k) (s.ranked d k A)
    (s.stemPrice k A) (s.β^2)

def total (s : UpperWeightedScales) (d k : ℕ) (A : ℝ) : ℝ :=
  weightedThermalConstant s.β (s.cutoff A) s.gap s.cdfLower s.cdfUpper (s.side k) (s.trace d A)
    (Sides.price d s.budgetOrder) (s.β^2) s.variation (fineDensity A 1) (s.tail A) (s.scoreTail A) 1
    (s.error d k A) (s.slope d k A)

structure Positive (s : UpperWeightedScales) : Prop where
  β : 0 < s.β
  cutoffFactor : 1 ≤ s.cutoffFactor
  cdfLower : 0 < s.cdfLower
  cdfUpper : 0 ≤ s.cdfUpper
  gap : 0 < s.gap
  longitudinal : 0 < s.longitudinal
  score : 0 < s.score
  variation : 0 < s.variation
  stemWidth : 1 ≤ s.stemWidth
  stemDensity : 1 ≤ s.stemDensity
  stemPoint : 0 < s.stemPoint
  moments : 0 < s.moments

lemma cutoff_pos (s : UpperWeightedScales) (h : s.Positive) {A : ℝ} (hA : 1 ≤ A) :
    0 < s.cutoff A := by
  unfold cutoff
  positivity [h.cutoffFactor]

lemma tail_nonneg (s : UpperWeightedScales) (h : s.Positive) (A : ℝ) : 0 ≤ s.tail A := by
  unfold tail
  positivity [h.longitudinal]

theorem total_upperSmall (s : UpperWeightedScales) (h : s.Positive) (J : ℕ) :
    UpperSmall J s.total := by
  have hβ := h.β
  have hKc := h.cutoffFactor
  have hA := h.cdfLower
  have hC := h.cdfUpper
  have hGap := h.gap
  have hQ := h.longitudinal
  have hS := h.score
  have hK := h.variation
  have hWs := h.stemWidth
  have hCs := h.stemDensity
  have hBs := h.stemPoint
  have hM := h.moments
  have hInv : UpperSmall J (fun _ _ A => (s.cutoff A)⁻¹) := by
    simp only [cutoff,inv_inv]
    exact (UpperSmall.power J 2).const_mul (zero_le_one.trans hKc)
  have hQ' : UpperSmall J (fun _ _ A => s.tail A) := by
    simp only [tail,div_eq_mul_inv,← inv_pow]
    exact (hInv.pow 2).const_mul hQ.le
  have hS' : UpperSmall J (fun _ _ A => s.scoreTail A) := by
    simp only [scoreTail,div_eq_mul_inv]
    exact hInv.const_mul hS.le
  have hMom (m : ℕ) : UpperSmall J (fun _ k _ => (s.moments*((m*k:ℕ):ℝ)^7)^(m*k)) := by
    obtain ⟨C,hC⟩ := StageSmall.moment_order (m*J) hM.le
    exact UpperSmall.lift ⟨C,fun d k hk => hC d (m*k) (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left m hk)⟩
  have hSide : UpperSmall J (fun _ k _ => s.side k) := hMom 2
  have hHigh : UpperSmall J (fun _ k _ => s.sideHigh k) := hMom 10
  have hEight : UpperSmall J (fun _ _ A => s.eighth A) := by
    unfold eighth
    exact (UpperSmall.power J 10).const_mul (by positivity)
  have hTrace : UpperSmall J (fun d _ A => s.trace d A) :=
    (UpperSmall.lift (StageSmall.price J s.traceOrder)).mul (UpperSmall.power J 6)
  have hDet : UpperSmall J (fun d _ A => s.detached d A) :=
    hQ'.sqrt.mul (((hTrace.const_mul (by norm_num : (0:ℝ) ≤ 2)).add hTrace).div_const
      (by norm_num : (0:ℝ) ≤ 2)).sqrt
  have hStemInv : UpperSmall J (fun _ _ A => (s.cdfLower*s.cutoff A)⁻¹) := by
    simp only [mul_inv]
    exact hInv.const_mul (inv_nonneg.mpr hA.le)
  have hStem : UpperSmall J (fun _ k A => s.stemPrice k A) := by
    simp only [stemPrice,upperStemConstant,div_eq_mul_inv,← inv_pow]
    have ha := ((hStemInv.const_mul (Real.sqrt_nonneg s.stemPoint)).add
      (hHigh.sqrt.const_mul (by positivity : 0 ≤ 2*s.β))).const_mul (by positivity : 0 ≤ 3*s.stemDensity*s.stemWidth)
    have hb := ((hSide.sqrt.const_mul (by norm_num : (0:ℝ) ≤ 4320)).mul (hStemInv.pow 2)).sqrt.const_mul
      (by positivity : 0 ≤ 2*(3*s.stemDensity))
    exact ha.add hb
  have hPow : UpperSmall J (fun _ k _ => (2:ℝ)^k) := .lift (StageSmall.two_pow_order J)
  have hFirst : UpperSmall J (fun _ k _ => SignedWeightedScales.firstPrice k) := by
    unfold SignedWeightedScales.firstPrice
    exact ((UpperSmall.const J zero_le_one).add ((UpperSmall.lift (StageSmall.order J)).mul hPow)).const_mul (by norm_num)
  have hRestore : UpperSmall J (fun _ k _ => signedRestoreConstant s.β k) := by
    unfold signedRestoreConstant
    exact ((((UpperSmall.lift (StageSmall.order J)).const_mul (by norm_num : (0:ℝ) ≤ 4)).mul hPow).add
      (UpperSmall.const J (by positivity))).const_mul (by unfold restorationFactor; positivity)
  have hRank : UpperSmall J s.ranked := by
    unfold ranked weightedRankedChargeConstant
    have hR := (((UpperSmall.const J zero_le_one).add hSide).const_mul (by norm_num : (0:ℝ) ≤ 16)).add
      (UpperSmall.const J (by norm_num : (0:ℝ) ≤ 64))
    have hLeft := ((hSide.sqrt.mul hEight.sqrt).add (hR.const_mul (sq_nonneg s.β))).const_mul
      (by norm_num : (0:ℝ) ≤ 4)
    have hRight : UpperSmall J (fun d _ _ => 20*(Sides.price d s.budgetOrder*1+16*s.β^2)) :=
      (((UpperSmall.lift (StageSmall.price J s.budgetOrder)).mul_const (by norm_num : (0:ℝ) ≤ 1)).add
        (UpperSmall.const J (by positivity))).const_mul (by norm_num)
    have hB : UpperSmall J (fun _ k _ => (2:ℝ)^(k+1)*s.β^8) := by
      simpa only [pow_succ] using (hPow.mul_const (by norm_num : (0:ℝ) ≤ 2)).mul_const
        (by positivity : 0 ≤ s.β^8)
    exact (hB.mul (hLeft.add hRight)).const_mul (by norm_num)
  have hHeat : 0 ≤ s.jointHeat := by unfold jointHeat jointRemainderFactor SKRow.Schedule.partitionLoss; positivity
  have hErr : UpperSmall J s.error := by
    unfold error weightedRankErrorConstant
    have hW := (((hQ'.add hQ').const_mul (by norm_num : (0:ℝ) ≤ 2)).add
      (hTrace.const_mul (by norm_num : (0:ℝ) ≤ 2))).add
      (((UpperSmall.const J zero_le_one).add hSide.sqrt).const_mul (by positivity : 0 ≤ 16*s.β^2))
    have ha := (((hFirst.mul hW).sqrt.const_mul hHeat).mul hRank.sqrt)
    have hb := hRestore.mul ((UpperSmall.const J zero_le_one).add hSide.sqrt)
    have hc := ((hDet.const_mul (by norm_num : (0:ℝ) ≤ 864)).const_mul (by norm_num : (0:ℝ) ≤ 2)).const_mul
      (by positivity : 0 ≤ 2*s.β^2)
    exact (ha.add hb).add hc
  have hSl : UpperSmall J s.slope := by
    unfold slope weightedRankSlopeConstant
    exact (((hFirst.const_mul (by norm_num : (0:ℝ) ≤ 2)).sqrt.const_mul hHeat).mul hRank.sqrt).add
      (((hStem.const_mul (by norm_num : (0:ℝ) ≤ 16)).const_mul (by norm_num : (0:ℝ) ≤ 2)).const_mul
        (by positivity : 0 ≤ 2*s.β^2))
  have hWE : UpperSmall J (fun d k A => weightedThermalEConstant s.β (s.cutoff A) s.cdfLower s.cdfUpper
      (√(s.side k)) (s.trace d A)) := by
    unfold weightedThermalEConstant
    simp only [div_eq_mul_inv]
    have ha := (((hSide.sqrt.const_mul (by norm_num : (0:ℝ) ≤ 17280)).mul_const
      (by positivity : 0 ≤ (s.cdfLower^2)⁻¹)).const_mul (by positivity : 0 ≤ 4*s.β^2)).mul
      (hInv.const_mul (by positivity : 0 ≤ 2*s.cdfUpper))
    exact ha.add (hTrace.const_mul (Real.sqrt_nonneg _))
  have hMarg : UpperSmall J (fun _ _ A => fineDensity A 1) := by
    refine ⟨⌈(4:ℝ)⌉₊,2,fun _ _ _ A hA' => ?_⟩
    simp only [fineDensity,Real.sqrt_one,mul_one]
    have hPow' : A^(51/50:ℝ) ≤ A^2 := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hA' (by norm_num)
    exact ⟨by positivity, mul_le_mul (Sides.Small.fixed _ (by norm_num : (0:ℝ) ≤ 4)).2 hPow'
      (Real.rpow_nonneg (zero_le_one.trans hA') _) (Sides.price_pos _ _).le⟩
  have hWL : UpperSmall J (fun d _ A => weightedThermalLConstant s.β (Sides.price d s.budgetOrder)
      (s.β^2) s.variation (fineDensity A 1) (s.tail A) (s.scoreTail A) 1) := by
    unfold weightedThermalLConstant Moving.payment
    let hP := (UpperSmall.lift (StageSmall.price J s.budgetOrder)).add (UpperSmall.const J zero_le_one)
    have hB := (((((UpperSmall.lift (StageSmall.price J s.budgetOrder)).add hMarg).mul hS').add
      (UpperSmall.const J (by positivity : 0 ≤ s.β^2*18))).const_mul (by norm_num : (0:ℝ) ≤ 100))
    have ha := (((hB.add (UpperSmall.const J zero_le_one)).const_mul (by norm_num : (0:ℝ) ≤ 24)).const_mul
      (sq_nonneg s.variation)).sqrt
    have hb := (((hP.mul (hS'.const_mul (by norm_num : (0:ℝ) ≤ 24))).add
      (UpperSmall.const J (by positivity : 0 ≤ 16^2*s.β^2))).sqrt).const_mul (by positivity : 0 ≤ s.variation/2)
    have hc := ((hP.mul hQ').add (UpperSmall.const J (by positivity : 0 ≤ 4*s.β^2))).sqrt.const_mul
      (by positivity [signedTripleConstant_nonneg s.β] : 0 ≤ 1+4*signedTripleConstant s.β)
    exact (ha.add hb).add hc
  unfold total weightedThermalConstant
  have hDen : UpperSmall J (fun _ _ A => (s.gap*(s.cutoff A)^2)⁻¹) := by
    rw [show (fun _ _ A => (s.gap*(s.cutoff A)^2)⁻¹) =
      (fun (_ _ : ℕ) A => s.gap⁻¹*((s.cutoff A)⁻¹)^2) by funext d k A; rw [mul_inv,inv_pow]]
    exact (hInv.pow 2).const_mul (inv_nonneg.mpr hGap.le)
  have ha := (hErr.add (hWE.const_mul (sq_nonneg s.β))).divide_of_inverse hDen
  have hb := ((hSl.add (hWL.const_mul (sq_nonneg s.β))).divide_of_inverse hDen).pow 2
  exact (((ha.add hb).const_mul (by norm_num : (0:ℝ) ≤ 2)).add (UpperSmall.const J zero_le_one))

end UpperWeightedScales
end
end SKSharp.Energy
