module
public import HeatFarReadout
public import LowerGlobalFourth

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter SKUpper
open scoped Classical Topology BigOperators ENNReal

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup SKSharp.Path SKSharp.Moving

variable {Y : Type*} [MeasurableSpace Y] {χ : Measure Y} [IsFiniteMeasure χ]

theorem far_fourth_integral {D : Trial} {t : Y → Level} {b : Budget} (d : b.Valid D χ t)
    {u : ℝ} (hu : 0<u) {ν : Measure Level} [IsFiniteMeasure ν] (hν : ν≤freeMeasure D)
    (F : Level → Y → ℝ)
    (hF : ∀ᵐ q ∂ν, 0≤ᵐ[χ] F q)
    (he : ∀ᵐ q ∂ν, ∃ (p : Level) (G : Y → Point D → ℝ), ∀ᵐ x ∂χ, Readout D b (t x) p (G x) ∧
      F q x ≤ ∫ ω, G x ω*fixedPairPower D q 4 ω ∂law D) :
    (∫ q, ∫ x, F q x ∂χ ∂ν) ≤
      primary b u*(∫ q, ∫ z, centeredOverlap D q z^4 ∂replicaLaw D q ∂freeMeasure D)+16*secondary b u := by
  let J (q : Level) := ∫ y, centeredOverlap D q y^4 ∂replicaLaw D q
  let a := primary b u
  let e := secondary b u*(2:ℝ)^4
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  have hφ : Cost (law D) χ (fun x => oneLeaf D (t x) b.w (b.j+1)) (primary b u) (secondary b u) :=
    cost_cut d hu 0 (.of_forall fun _ => Or.inl (ae_eq_refl _))
  have he₀ : 0≤e := mul_nonneg hφ.error (by positivity)
  have hi := centered_replicaMoment_integrable D d.localEstimates.ht 4
  have hi' : Integrable J ν := hi.mono_measure hν
  have hPoint : ∀ᵐ q ∂ν, (∫ x, F q x ∂χ) ≤ a*J q+e := by
    filter_upwards [he,hF] with q ⟨p,G,hG⟩ hFq
    have hg := fixedPairPower_majorant d hu q p 4 G (hG.mono fun _ h => h.1)
    have h := (hg.mono (hG.mono fun _ h => h.2)).bound hFq
    have heq (z : ForkSample D) : |centeredOverlap D q z|^4 = centeredOverlap D q z^4 := by
      rw [← abs_pow,abs_of_nonneg (by positivity)]
    simpa only [J,a,e,heq] using h
  have hMass : ν.real univ ≤ 1 := by
    have hFree : (freeMeasure D).real univ ≤ 1 := by
      unfold freeMeasure
      rw [measureReal_def,parisiFreeMeasure_univ,ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
      linarith only [D.floorRange.1]
    exact (ENNReal.toReal_mono (measure_ne_top (freeMeasure D) _) (hν Set.univ)).trans hFree
  have hj (q : Level) : 0≤J q := integral_nonneg fun _ => by positivity
  calc
    _ ≤ ∫ q, a*J q+e ∂ν := integral_mono_of_nonneg
      (hF.mono fun q hq => integral_nonneg_of_ae hq) ((hi'.const_mul a).add (integrable_const e)) hPoint
    _ = a*(∫ q, J q∂ν)+ν.real univ*e := by
      rw [integral_add (hi'.const_mul a) (integrable_const e),integral_const_mul,integral_const,smul_eq_mul]
    _ ≤ a*(∫ q, J q∂freeMeasure D)+e := by
      exact add_le_add (mul_le_mul_of_nonneg_left (integral_mono_measure hν (.of_forall hj) hi) hφ.main)
        ((mul_le_mul_of_nonneg_right hMass he₀).trans_eq (one_mul e))
    _ = _ := by unfold J a e; norm_num; ring

end
end SKSharp.Heat
