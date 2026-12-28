module
public import UActualClock
public import SKUpper.Assemblies.III.TaggedTransportV2
public import SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.Assemblies.III.TaggedTransportV2
import all SKUpper.Assemblies.III.TaggedLaterV3
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory SKUpper
open scoped Classical

namespace SKSharp
noncomputable section

open private curvatureAtInterior from SKUpper.Assemblies.III.TaggedTransportV2
open private eitherChildTrace_eq_curvature scalarTransition_at_levels
  from SKUpper.Assemblies.III.TaggedLaterV3
open SKUpper.TaggedLaterV3 (twoChildTrace taggedCurvature_eq_transition)

theorem actualTaggedCurvatureIntegral_eq {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {p : Level} (hp : p ∈ physicalInterior) :
    4*rightCurvature D (varianceMap D p)/scalarSpeed D^2 = taggedScalarCurvatureIntegral D p := by
  have hp' : p < 1 := hp.2
  have hMap : (varianceMap D p:ℝ) < 1 :=
    (clock.2.2.2.2.1 hp').trans_eq clock.2.2.2.2.2.2.1
  unfold taggedScalarCurvatureIntegral
  rw [curvatureAtInterior D clock.2.2.1 (varianceMap D p) hMap,
    show Paper.parisiCDF (imageProfile D) (varianceMap D p) = cdf D p from (mass.1 p).1]

theorem actualTaggedChildTrace_eq (flow : PhysicalColumnScalarFlowProductStatement)
    {D : Trial} (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (p : Level) :
    scalarColumnTransition D 0 (varianceMap D p) (twoChildTrace D p) 0 =
      taggedScalarCurvatureIntegral D p := by
  have curve := taggedCurvature_eq_transition D clock.2.2.1 p
  let a := (varianceMap D p : ℝ)
  let u := scalarColumnGradient D a
  let F := fun x => deriv (deriv u) x^2-2*cdf D p*deriv u x^3
  have h₂ : twoChildTrace D p = fun x => 4*F x :=
    funext fun x => (eitherChildTrace_eq_curvature flow hN ⟨clock,mass⟩ p x).1
  have hTrans : scalarColumnTransition D 0 a (fun x => 4*F x) 0 =
      4*scalarColumnTransition D 0 a F 0 := by
    change scalarColumnTransition D (0:Level) (varianceMap D p) (fun x => 4*F x) 0 =
      4*scalarColumnTransition D (0:Level) (varianceMap D p) F 0
    rw [scalarTransition_at_levels D 0 (varianceMap D p) (varianceMap D p).property.1,
      scalarTransition_at_levels D 0 (varianceMap D p) (varianceMap D p).property.1]
    exact integral_const_mul 4 _
  rw [h₂,hTrans]
  exact curve.symm

end
end SKSharp
