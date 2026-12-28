module
public import UShortHistoryMarks
public import UShortResponseDepth
public import UEarlyLongRows
public import UShortSelectedBand
import all LowBands
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

open private bandMass from LowBands

def shortPairCountConstant (Q far Cv : ℝ) : ℝ := 2*Q+4*far+3+4*Cv

def ShortSelectedResponse (D : Trial) (η : Measure Level) (A G : ℝ) (d p : ℕ)
    (π : Measure (Level×Level)) : Prop :=
  let r := radius D.N
  let H := rankWidth r A
  let B := r*A^(49/50:ℝ)
  let M := clockMass D.N D.β D.ρ
  let χ := selectedPairList π (pairRank η) η r A d 0
  (∫ z,shortCovarianceDifference D H (multiplierGap D) z ∂χ) ≤ G*(1+Real.log A)^p*
    (H*r^3*A^(-(1/100:ℝ))+r^4*A^(-(3/100:ℝ))+B*H*integratedVariance D η+H/M)

set_option maxHeartbeats 2450000 in
theorem actual_short_band_of_rows (D : Trial) (hD : MomentTrial D) (hN : 3 ≤ D.N)
    (hStart : hardStart D.N ≤ D.ρ) (ht : D.ρ ≤ 1/2) (hInv : (D.N:ℝ)⁻¹ ≤ D.ρ/4)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {Q far Cv top C Δ G : ℝ} (hQ : 0 ≤ Q) (hFar : 0 ≤ far) (hCv : 0 < Cv)
    (F : CDFControls D top C Δ) (i : ℕ) (hv₁ : bandValue D.s i ≤ 1) (hΔ : Δ ≤ bandValue D.s i)
    (hNear : ScalarNearBandOn D i far Cv)
    (S : Set Level) (hS : MeasurableSet S) (hSub : S ⊆ (hardNear D i far ∩ freeSupport D) ∩ physicalInterior)
    (hPhys : ∀ q ∈ S, (q:ℝ) ≤ Q*bandValue D.s i)
    (hKeep : ∀ q ∈ S, varianceMap D q ∉ curvatureSelection D (scalarNearBand D i far) (nativeNearHeight D))
    (hClose : ∀ q ∈ S, |imageMultiplier D (varianceMap D q)-1| ≤ D.ρ/4)
    (η : Measure Level) [IsFiniteMeasure η] (hη : η ≤ (freeMeasure D).restrict (cdfBand D i))
    (hηS : ∀ᵐ q ∂η, q ∈ S)
    (d p : ℕ) (hG : 4+24*C ≤ G) :
    let r := radius D.N
    let A := D.ρ/hardStart D.N
    let v := bandValue D.s i
    let H := rankWidth r A
    let W := width r A
    let L := shortPairCountConstant Q far Cv
    let cells := actualCurvaturePairCell D i S Q far Cv H W (nativeNearHeight D)
    H ≤ v → 2*upperRankShift r A d ≤ v/upperGrowth A 0 →
    (∀ᵐ q ∂η, q ∈ closedBand D top A v) →
    η ≤ ENNReal.ofReal (fineDensity A v) • levelLength →
    (∫ q,physicalThermalSquare D q ∂η) ≤ G*r^2*A^(-(1001/1000:ℝ)) →
    (∫ q,clipTailAt D H q ∂η) ≤ G*r^2*A^(-(1001/1000:ℝ)) →
    survivorConstant G L*shortLogConstant (p+1)*A^(-(3/200:ℝ)) ≤ 1/4 →
    (∀ j < recoveryDepth A, let π := orderedGeneration η cells j
      ActualOrderedGeometry D η S H W (nativeNearHeight D) π →
      SelectedHistoryGeometry η π (selectedPairList π (pairRank η) η r A d 0) r A W d 0 →
      ShortSelectedResponse D η A G d p π) →
    D.ρ*integratedVariance D η ≤
      4*survivorConstant G L*(1+3*shortLogConstant (p+1))*r^4*A^(-(1/1000:ℝ)) := by
  intro r A v H W L cells hWidth hEnd hBand hDensity hThermal hTail hAbs hRows
  have hr := radius_pos D.positiveSize
  have hA := (one_le_div (sq_pos_of_pos hr)).mpr hStart
  have hA₀ := zero_lt_one.trans_le hA
  have hβ : 1 ≤ D.β := hD.2.1.le
  have hR := hD.2.2.1
  have hv := Geometry.bandValue_pos D i
  have hH : 0 < H := by unfold H rankWidth; positivity
  have hW : 0 < W := by unfold W width; positivity
  have hB : 0 < nativeNearHeight D := by unfold nativeNearHeight; positivity
  have hHW : H ≤ W :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hr.le
  have hHB : H ≤ nativeNearHeight D :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hr.le
  have hκ := responseFactor_abs_le_one (by omega : 2 ≤ D.N) clock
  have hF := hη.trans Measure.restrict_le_self
  have hAtom := actualFree_atomless clock mass
  have hηAtom (q : Level) : η {q} = 0 := le_antisymm ((hF _).trans_eq (hAtom q)) bot_le
  have hTime : D.ρ = r^2*A := by
    change D.ρ = r^2*(D.ρ/r^2)
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
  have hM : clockMass D.N D.β D.ρ = D.β^2*A/r^3 := physical_clockMass D.positiveSize rfl
  obtain ⟨_,hGeo,hAll⟩ := actualOrderedBand (by omega : 2 ≤ D.N) ht clock mass i
    hQ hFar hCv hH hW hB S hS (fun _ hq => (hSub hq).1) hPhys hNear hκ hKeep η hF hηS
  obtain ⟨hCells,hDisjoint,hCover,hCount,_⟩ := actualPairCells_withCurvature (by omega : 2 ≤ D.N) ht
    clock i hQ hFar hCv hH hW hB S hS (fun _ hq => (hSub hq).1) hPhys hNear
  have hCover' : ∀ᵐ q ∂η, q ∈ ⋃ a, cells a := hCover.symm ▸ hηS
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  have hMass : η.real univ ≤ 2*v :=
    (ENNReal.toReal_mono (measure_ne_top ((freeMeasure D).restrict (cdfBand D i)) univ)
      (hη univ)).trans (bandMass D i)
  have hCarr : ∀ᵐ q ∂η, q ∈ pinCarrier D v := hηS.mono fun q hq => by
    obtain ⟨⟨hqN,hqS⟩,hqI⟩ := hSub hq
    exact ⟨hqS,hqI,hqN.1.2.1⟩
  have hWeight : ∀ᵐ z ∂orderedPairs η cells (recoveryDepth A),
      D.ρ/2 ≤ multiplierGap D z.2 ∧ multiplierGap D z.2 ≤ 2*D.ρ ∧ |multiplierGap D z.1| ≤ 2*D.ρ := by
    filter_upwards [(hAll (recoveryDepth A)).1.pair] with z hz
    have h₁ := actualNearWeight hN hR hInv _ (hClose _ hz.2.1)
    have h₂ := actualNearWeight hN hR hInv _ (hClose _ hz.2.2.1)
    exact ⟨h₂.1,h₂.2,(abs_of_nonneg ((half_pos hR).le.trans h₁.1)).trans_le h₁.2⟩
  have hL : 1 ≤ L := by
    unfold L shortPairCountConstant
    linarith only [hQ,hFar,hCv]
  have hCount' :
      (Fintype.card (Fin (actualCurvaturePairCount Q far v Cv H W (nativeNearHeight D))):ℝ) ≤ L*(1+v/H) := by
    rw [Fintype.card_fin]
    refine hCount.trans ?_
    have h₁ := div_le_div_of_nonneg_left (mul_nonneg hQ hv.le) hH hHW
    have h₂ := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*Cv*v) hH hHB
    have hcoef : (2*Q+4*far+2+4*Cv) ≤ L := by unfold L shortPairCountConstant; linarith
    calc
      _ ≤ 1+(Q+4*far+2)*v/H+Q*v/H+4*Cv*v/H := add_le_add (add_le_add le_rfl h₁) h₂
      _ = 1+(2*Q+4*far+2+4*Cv)*(v/H) := by ring
      _ ≤ L+L*(v/H) := add_le_add hL (mul_le_mul_of_nonneg_right hcoef (by positivity))
      _ = _ := by ring
  have hEnd' : 0 ≤ 2*upperRankShift r A d := mul_nonneg (by norm_num) (upperRankShift_pos hr hA₀ d).le
  refine short_selected_band_survivor D hD F hr hA hβ hv hv₁ (zero_le_one.trans F.constant) hΔ hWidth hTime hM
    (longGap_measurable D clock) hF hCarr hBand hDensity hCells hDisjoint hCover' hMass hWeight hG
    (zero_le_one.trans hL) hCount' d 0 p hEnd hThermal hTail hAbs ?_
  dsimp only
  intro j hj
  have hBin := orderedGeneration_WIndex (by omega : 2 ≤ D.N) clock i hCv hH.le hW.le hB.le
    (fun _ hq => (hSub hq).1) hNear hηAtom hCells j
  have g := selected_history_geometry (i:=0) (by unfold fineDensity; positivity) hDensity
    (hGeo j).earlier (hGeo j).later hEnd' hBin
  exact hRows j hj (hGeo j) g

end
end SKSharp.UpperFlank
