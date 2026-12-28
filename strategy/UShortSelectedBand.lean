module
public import USelectedRows
public import USelectedHistory
public import UEarlyTail
public import UShortClipRecoverBase
public import UHighNearSum

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

theorem short_selected_band_survivor {ι : Type*} [Fintype ι]
    (D : Trial) (hD : MomentTrial D) {r A v top C₀ Δ : ℝ}
    (F : CDFControls D top C₀ Δ) (hr : 0 < r) (hA : 1 ≤ A) (hβ : 1 ≤ D.β) (hv : 0 < v) (hv₁ : v ≤ 1)
    (hC₀ : 0 ≤ C₀) (hΔ : Δ ≤ v) (hWidth : rankWidth r A ≤ v) (hρ : D.ρ = r^2*A)
    (hM : clockMass D.N D.β D.ρ = D.β^2*A/r^3) {w : Level → ℝ} (hw : Measurable w)
    {η : Measure Level} [IsFiniteMeasure η] (hη : η ≤ freeMeasure D)
    (hPin : ∀ᵐ q ∂η, q ∈ pinCarrier D v) (hBand : ∀ᵐ q ∂η, q ∈ closedBand D top A v)
    (hDensity : η ≤ ENNReal.ofReal (fineDensity A v) • levelLength)
    {C : ι → Set Level} (hC : ∀ i, MeasurableSet (C i)) (hd : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hCover : ∀ᵐ q ∂η, q ∈ ⋃ i, C i) (hMass : η.real univ ≤ 2*v)
    (hWeight : ∀ᵐ z ∂orderedPairs η C (recoveryDepth A), D.ρ/2 ≤ w z.2 ∧ w z.2 ≤ 2*D.ρ ∧ |w z.1| ≤ 2*D.ρ)
    {G K : ℝ} (hG : 4+24*C₀ ≤ G) (hK : 0 ≤ K) (hCount : (Fintype.card ι:ℝ) ≤ K*(1+v/rankWidth r A))
    (d i p : ℕ) (hEnd : 2*upperRankShift r A d ≤ v/upperGrowth A i)
    (hT : (∫ q, physicalThermalSquare D q ∂η) ≤ G*r^2*A^(-(1001/1000:ℝ)))
    (hU : (∫ q, clipTailAt D (rankWidth r A) q ∂η) ≤ G*r^2*A^(-(1001/1000:ℝ)))
    (hAbs : survivorConstant G K*shortLogConstant (p+1)*A^(-(3/200:ℝ)) ≤ 1/4)
    (hRows : let H := rankWidth r A
      let V := integratedVariance D η
      let B := r*A^(49/50:ℝ)
      let M := clockMass D.N D.β D.ρ
      let f := shortCovarianceDifference D H w
      ∀ j < recoveryDepth A,
        (∫ z,f z ∂selectedPairList (orderedGeneration η C j) (pairRank η) η r A d i) ≤ G*(1+Real.log A)^p*
          (H*r^3*A^(-(1/100:ℝ))+r^4*A^(-(3/100:ℝ))+B*H*V+H/M)) :
    D.ρ*integratedVariance D η ≤
      4*survivorConstant G K*(1+3*shortLogConstant (p+1))*r^4*A^(-(1/1000:ℝ)) := by
  have hG₀ : 0 ≤ G := (by positivity : 0 ≤ 4+24*C₀).trans hG
  have hKf : 0 ≤ fineDensity A v := by unfold fineDensity; positivity
  obtain ⟨hx,hRank,_⟩ := baseRank_projection measurable_fst hKf hDensity
    (orderedPairs_marginals hC hd hCover (recoveryDepth A)).2
  have hRows' := selected_short_rows D hD F hr hA hv hv₁ hC₀ hΔ hρ hw hη hBand hC hd hCover
    hWeight hx hRank d i p hEnd hG hU hRows
  exact ordered_short_survivor D hD hr hA hβ hv hv₁ hWidth hρ hM hw hη hPin hC hd hCover hMass
    hWeight hG₀ hK hCount p hT hU hAbs hRows'

theorem early_near_band_from_survivor (O D : Trial) (hρ : 0 < D.ρ) {r A top G L E F X : ℝ}
    (hr : 0 < r) (hA : 1 ≤ A) (hρA : D.ρ = r^2*A)
    (b : ℕ) (far : ℝ) (U : Finset (ℝ×ℝ)) {S : Set Level} (hS : MeasurableSet S)
    (hBase : let ν := baseBand O D top A b
      D.ρ*integratedVariance D ((freeMeasure D).restrict (hardNear D b far)) ≤ D.ρ*integratedVariance D ν+E)
    (hGeom : let H := rankWidth r A
      let ν := baseBand O D top A b
      let ζ := coarseRetainedBand O D top A (width r A) b U
      (∫ q, clippedPhysicalVarianceAt D (H^2) q ∂ν) ≤
        (∫ q, clippedPhysicalVarianceAt D (H^2) q ∂ζ)+L*r^2*A^(-(1001/1000:ℝ)))
    (hTail : (∫ q, clipTailAt D (rankWidth r A) q ∂baseBand O D top A b) ≤ G*r^2*A^(-(1001/1000:ℝ)))
    (hMask : D.ρ*integratedVariance D ((coarseRetainedBand O D top A (width r A) b U).restrict Sᶜ) ≤ F)
    (hSurvivor : D.ρ*integratedVariance D ((coarseRetainedBand O D top A (width r A) b U).restrict S) ≤
      X*r^4*A^(-(1/1000:ℝ))) :
    D.ρ*integratedVariance D ((freeMeasure D).restrict (hardNear D b far)) ≤
      (X+L+G)*r^4*A^(-(1/1000:ℝ))+(E+F) := by
  let ν := baseBand O D top A b
  let ζ := coarseRetainedBand O D top A (width r A) b U
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure ν := isFiniteMeasure_of_le (freeMeasure D)
    ((baseBand_le O D top A b).2.trans Measure.restrict_le_self)
  let _ : IsFiniteMeasure ζ := isFiniteMeasure_of_le ν
    (coarseRetainedBand_le.trans Measure.restrict_le_self)
  have hH : 0 ≤ rankWidth r A := by unfold rankWidth; positivity
  have h := recover_base_variance D hρ hH ν ζ hS hGeom hTail hMask
  have hTherm : D.ρ*(L*r^2*A^(-(1001/1000:ℝ))) ≤ L*r^4*A^(-(1/1000:ℝ)) := by
    rw [hρA]
    exact ordered_tail_scale hr hA le_rfl
  have hTail' : D.ρ*(G*r^2*A^(-(1001/1000:ℝ))) ≤ G*r^4*A^(-(1/1000:ℝ)) := by
    rw [hρA]
    exact ordered_tail_scale hr hA le_rfl
  linarith only [hBase,h,hSurvivor,hTherm,hTail']

end
end SKSharp.UpperFlank
