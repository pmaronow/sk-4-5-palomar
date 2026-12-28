module
public import UQSiblingWeights
public import UShortClip

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar CompactShape
open scoped Classical

namespace SKSharp.UpperFlank
noncomputable section

variable {X : Type}

set_option backward.isDefEq.respectTransparency false

def clippedExteriorWeight (D : Trial) (H : ℝ) (q : Level) : Sample D × Configuration D.N → ℝ :=
  siblingExteriorWeight D (exteriorTreeKernel D q (.leaf (X := Unit) 0) ())
    (fun z => centeredPairClipAt D H q z.1.2 z.2)

set_option maxHeartbeats 800000 in
theorem clippedExteriorWeight_measurable (D : Trial) (H : ℝ) (q : Level) :
    Measurable (clippedExteriorWeight D H q) := by
  let K : Kernel (Sample D) (Configuration D.N) := exteriorTreeKernel D q (.leaf (X := Unit) 0) ()
  let _ : IsMarkovKernel K := exteriorTreeKernel_markov D q (.leaf (X := Unit) 0) ()
  let f (z : Configuration D.N × Configuration D.N) : ℝ := centeredPairClipAt D H q z.1 z.2
  let g (z : (Sample D × Configuration D.N) × Configuration D.N) := (z.1.2,z.2)
  have hf : Measurable f := measurable_of_finite f
  have hg : Measurable g := measurable_fst.snd.prodMk measurable_snd
  have he : Measurable (siblingExteriorWeight D K (f ∘ g)) :=
    siblingExteriorWeight_measurable D K (hf.comp hg)
  exact he

theorem centeredPairClipAt_bound (D : Trial) {H : ℝ} (hH : 0 ≤ H) (q : Level)
    (σ τ : Configuration D.N) :
    |centeredPairClipAt D H q σ τ| ≤ 2*H := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hMean : |clipMeanAt D H q| ≤ H := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact pairClipAt_abs_le D hH q z)).trans_eq (by rw [probReal_univ,mul_one])
  unfold centeredPairClipAt
  exact (abs_sub _ _).trans ((add_le_add (Sites.clip_abs_bound hH) hMean).trans_eq (by ring))

theorem clippedExteriorWeight_bound (D : Trial) {H : ℝ} (hH : 0 ≤ H) (q : Level)
    (z : Sample D × Configuration D.N) :
    |clippedExteriorWeight D H q z| ≤ 2*H := by
  let K : Kernel (Sample D) (Configuration D.N) := exteriorTreeKernel D q (.leaf (X := Unit) 0) ()
  let _ : IsMarkovKernel K := exteriorTreeKernel_markov D q (.leaf (X := Unit) 0) ()
  exact siblingExteriorWeight_bound D K (fun w => centeredPairClipAt_bound D hH q w.1.2 w.2) z

theorem clippedExteriorWeight_adapted (D : Trial) (H : ℝ) (q : Level) (σ : Configuration D.N) :
    Measurable[brownianPast D q] (fun z : Sample D => clippedExteriorWeight D H q (z,σ)) := by
  let K : Kernel (Sample D) (Configuration D.N) := exteriorTreeKernel D q (.leaf (X := Unit) 0) ()
  let _ : IsMarkovKernel K := exteriorTreeKernel_markov D q (.leaf (X := Unit) 0) ()
  have hK : Measurable[brownianPast D q] (fun z => K z) :=
    exteriorTreeKernel_adapted D q (.leaf (X := Unit) 0) ()
  let _ : MeasurableSpace (Sample D) := brownianPast D q
  have he (z : Sample D) : clippedExteriorWeight D H q (z,σ) =
      ∑ τ, (K z).real {τ} * centeredPairClipAt D H q σ τ := by
    change (∫ τ, centeredPairClipAt D H q σ τ ∂K z) = _
    rw [integral_fintype Integrable.of_finite]
    rfl
  simp_rw [he]
  exact Finset.measurable_sum _ (fun τ _ =>
    (((Measure.measurable_coe (measurableSet_singleton τ)).comp hK).ennreal_toReal).mul_const _)

set_option maxHeartbeats 1000000 in
theorem same_exterior_child_clipped_price (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (atomless : ∀ p : Level, freeMeasure D {p} = 0)
    {q p b : Level} {u v H L : ℝ} (hqp : q ≤ p) (hqb : q < b) (hu : 0 < u) (hv : 0 < v)
    (hSince : u ≤ (b:ℝ)-q) (hCDF : v ≤ cdf D q)
    (hWidth : expectedSelfOverlap D p-expectedSelfOverlap D q ≤ H) (hL : 0 ≤ L)
    (old x y : X) (keep : X → Bool) (hOld : keep old = false) (hx : keep x = true) (hy : keep y = true)
    (z : ℝ) :
    let R := (4320*H)/(clockMass D.N D.β D.ρ*v^2*u)
    let T := 8*physicalThermalSquare D q+2*R
    let S (U : CompactTree X) := maskedScalarTree D.β (imageProfile D) (varianceMap D q) keep
      (U.retimeClocks (varianceMap D)) z
    |(CompactTree.twig old).run (.ofFree D.s (freeMeasure D)) q [x,y]
      (fun U => sameChildPhysical D q p b old x y (clippedExteriorWeight D L q) U*S U)| ≤
      (2*L)*(T*(cdf D q+40000*(freeMeasure D).real (Ioc q b))+20000*Real.sqrt R*Real.sqrt T) :=
  same_exterior_child_raw_price D hN hρ clock mass atomless hqp hqb hu hv hSince hCDF hWidth
    old x y keep hOld hx hy z (clippedExteriorWeight_measurable D L q) (by positivity)
    (clippedExteriorWeight_bound D hL q)

end
end SKSharp.UpperFlank
