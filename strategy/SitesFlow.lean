module
public import EnergySpineVector
public import QuantitativePaper.VectorMeasureSitePermutationLaw
public import QuantitativePaper.VectorNoiseStatePathUniqueness

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

def state (z : VectorState n) : VectorState n :=
  (siteDisorderPermutation π z.1,siteFieldPermutation π z.2)

lemma state_meas : Measurable (state π) :=
  ((siteDisorderPermutation π).measurable.comp measurable_fst).prodMk
    ((siteFieldPermutation π).continuous.measurable.comp measurable_snd)

def shifts : VectorWienerPath n ≃ᵐ VectorWienerPath n :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n => C(Paper.Overlap,ℝ)) π.symm

lemma shifts_preserving : MeasurePreserving (shifts π) (vectorWienerMeasure n) (vectorWienerMeasure n) :=
  measurePreserving_piCongrLeft (fun _ : Fin n => Paper.canonicalWienerMeasure) π.symm

lemma noise (W : VectorWienerPath n) (s : ℝ) :
    vectorContinuousNoise (shifts π W) s = siteFieldPermutation π (vectorContinuousNoise W s) := by
  ext i
  simp [vectorContinuousNoise,shifts,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft]

theorem restart (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) (q : Level)
    (z : VectorState n) (W : VectorWienerPath n) (σ r : ℝ) (hr : r ∈ Icc (0:ℝ) (vectorRestartHorizon q)) :
    vectorNoiseRestartStatePath (vectorMeasureDriftData μ β t ht) σ q (state π z,shifts π W) r =
      siteFieldPermutation π (vectorNoiseRestartStatePath (vectorMeasureDriftData μ β t ht) σ q (z,W) r) := by
  let P := siteFieldPermutation π
  let d := vectorTimeShiftDriftData (vectorMeasureDriftData (n := n) μ β t ht) (q:ℝ).toNNReal
  let T := vectorRestartHorizon q
  let X := vectorNoiseStatePath d σ T (z,W)
  refine ((vectorNoiseStatePath_unique d σ T (state π z,shifts π W) (fun u => P (X u))
    (P.continuous.comp (continuous_vectorNoiseStatePath _ _ _ _)) ?_) r hr).symm
  intro u hu
  change P (X u) = P z.2 + σ • vectorContinuousNoise (shifts π W) u +
    ∫ s in 0..u, d.drift s.toNNReal (siteDisorderPermutation π z.1) (P (X s))
  have h : P (∫ s in 0..u, d.drift s.toNNReal z.1 (X s)) =
      ∫ s in 0..u, P (d.drift s.toNNReal z.1 (X s)) :=
    (P.toLinearIsometry.intervalIntegral_comp_comm _).symm
  have he : X u = z.2+σ • vectorContinuousNoise W u +
      ∫ s in 0..u, d.drift s.toNNReal z.1 (X s) := vectorNoiseStatePath_equation d σ T (z,W) u hu
  rw [he,map_add,map_add,map_smul,h,noise]
  congr 2
  funext s
  exact (vectorMeasureDrift_site_permutation μ π β t ht _ _ _).symm

theorem advance (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) {q p : Level}
    (h : q ≤ p) (z : VectorState n) (W : VectorWienerPath n) :
    vectorObserveAdvance μ β t ht q p (state π z,shifts π W) =
      state π (vectorObserveAdvance μ β t ht q p (z,W)) := by
  have hr : (p:ℝ)-(q:ℝ) ∈ Icc (0:ℝ) (vectorRestartHorizon q) := by
    rw [vectorRestartHorizon,Real.coe_toNNReal _ (sub_nonneg.mpr q.property.2)]
    exact ⟨sub_nonneg.mpr h,sub_le_sub_right p.property.2 _⟩
  exact Prod.ext rfl (restart π μ β t ht q z W _ _ hr)

end
end SKSharp.Heat.Sites
