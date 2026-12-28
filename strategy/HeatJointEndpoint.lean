module
public import HeatNativeScalar
public import HeatNamedReadout
public import HeatGridLabels

@[expose] public section

open Multiset MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon QuantitativeFollowup QuantitativePaper SpinGlass.Targets CompactShape GridTree Signed

namespace Cascade

variable {X S T I : Type} [Fintype S] [Fintype T] [Fintype I] [Nonempty S] [Nonempty T]

theorem jointMoment_restate (d : Cascade S I X) (e : S ≃ T) (L : Finset X) (F : Assignment S L → ℝ)
    (h : ℕ) (u : ℝ) (A : Signed.Tree X h) (H : FiniteStateField S) :
    (d.restate e).jointMoment L (fun a => F (fun x => e.symm (a x))) h u A (fieldIsoMap e H) =
      d.jointMoment L F h u A H := by
  let E : Assignment S L ≃ Assignment T L := Equiv.piCongrRight (fun _ => e)
  unfold jointMoment
  rw [← E.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  change F (fun x => e.symm (e (a x))) * _ = F a * _
  simp only [Equiv.symm_apply_apply]
  congr 1
  have hI : indicatorObs (d.restate e).observation L (E a) =
      fun x τ => indicatorObs d.observation L a x (e.symm τ) := by
    funext x τ
    by_cases hx : x ∈ L
    · simp only [indicatorObs,dite_eq_left hx,Cascade.stateIndicator]
      change (if τ = e (a ⟨x,hx⟩) then 1 else 0) =
        (if e.symm τ = a ⟨x,hx⟩ then 1 else 0)
      rw [e.symm_apply_eq]
    · simp [indicatorObs,hx,restate]
  rw [hI]
  exact (d.observe (indicatorObs d.observation L a)).restate_value e h u A H

end Cascade

namespace NativeScheme

variable {X I : Type} [Fintype I] {n k : ℕ}
variable {d : Cascade (Configuration n) I X} {D : AnisotropicSpinModel n} {s : RSBScheme k}
variable (M : NativeScheme d D s)

include M in
theorem observe (f : X → Configuration n → ℝ) : NativeScheme (d.observe f) D s where
  first_zero := M.first_zero
  energy_zero := M.energy_zero
  virtual_edge := M.virtual_edge
  mass_eq := M.mass_eq
  field_covariance := M.field_covariance

include M in
theorem root_joint_moment (hroot : finiteStateGaussianRawKernel (anisotropicRootEnergyMap D) 0 =
    finiteStateGaussianRawKernel (d.edge (k+2)) 0) (t : GridTree X (k+2))
    (L : Finset X) (F : Assignment (Configuration n) L → ℝ)
    (h1 : d.observation = fun _ _ => 1) (ht : ∀ x ∈ L, (Signed.labels (k+2) t.expand).count x=1) :
    d.jointMoment L F (k+3) (d.mass (k+2)) (t.expand ::ₘ 0) 0 =
      d.rootNormalizer (k+2) * ∫ z, F (readNames L (shape t) z) ∂
        spinLaw D (Paper.parisiSchemeMeasure s) (d.mass (k+2)) (shape t) (clockTuple (schemeClock s) t) := by
  let μ := spinLaw D (Paper.parisiSchemeMeasure s) (d.mass (k+2)) (shape t) (clockTuple (schemeClock s) t)
  let _ : IsProbabilityMeasure μ := spinLaw_probability D _ _ _ _
  have hcount : ∀ x ∈ L, (shapeLabels (shape t)).count x = 1 := by
    rw [← labels_realize (shape t) (clockTuple (schemeClock s) t),realize_clockTuple,labels_compact]
    exact ht
  have hI := joint_integral L F (shape t) μ hcount
  unfold Cascade.jointMoment
  have hm (a : Assignment (Configuration n) L) :
      (d.observe (indicatorObs d.observation L a)).value (k+3) (d.mass (k+2)) (t.expand ::ₘ 0) 0 =
        d.rootNormalizer (k+2) * ∫ z, tensor (indicatorObs (fun _ _ => 1) L a) (shape t) z ∂μ := by
    rw [← h1]
    exact (M.observe (indicatorObs d.observation L a)).root_spin_moment_raw hroot t
  simp_rw [hm,mul_left_comm _ (d.rootNormalizer (k+2)),← Finset.mul_sum,hI]
  rfl

end NativeScheme

namespace SKRow.Schedule

variable {n k : ℕ} (P : Schedule n k) {X : Type}

theorem actualCascade_observe (obs f : X → Configuration (n+1) → ℝ) (ζ : ℝ) :
    (P.actualCascade obs ζ).observe f = P.actualCascade f ζ := rfl

theorem jointValue_eq_jointMoment (obs : X → Configuration (n+1) → ℝ) (M : Finset X)
    (F : Assignment (Configuration (n+1)) M → ℝ) (ζ : ℝ)
    (A : Signed.Tree X P.rootIndex) (H : FiniteStateField (Configuration (n+1))) :
    P.jointValue obs M F ζ A H =
      (P.actualCascade obs ζ).jointMoment M F P.depth (P.mass P.rootIndex) (A ::ₘ 0) H := rfl

theorem full_joint_endpoint (hβ : P.beta ≠ 0) (ht : P.oldTime < 1)
    (t : GridTree X (k+2)) (M : Finset X) (F : Assignment (Configuration (n+1)) M → ℝ)
    (hc : ∀ x ∈ M, (Signed.labels (k+2) t.expand).count x = 1) :
    P.jointValue (fun _ _ => 1) M F 1 t.expand 0 =
      (P.actualCascade (X := X) (fun _ _ => 1) 1).rootNormalizer (k+2) *
        ∫ z, F (readNames M (shape t) z) ∂
          spinLaw (P.nativeFull hβ ht) (Paper.parisiSchemeMeasure P.scheme) P.floor
            (shape t) (clockTuple (schemeClock P.scheme) t) := by
  have h := (P.nativeFullScheme (fun (_ : X) _ => 1) hβ ht).root_joint_moment
    (P.nativeFull_root_raw _ hβ ht) t M F rfl hc
  have hmass : P.mass (k+2) = P.floor := by
    change vectorRootInterpolationMass P.scheme P.floor (k+1) = P.floor
    simp [vectorRootInterpolationMass]
  have hmass' : (P.actualCascade (X := X) (fun _ _ => 1) 1).mass (k+2) = P.floor := hmass
  rw [hmass'] at h
  rw [P.jointValue_eq_jointMoment,show P.mass P.rootIndex=P.floor from hmass]
  exact h

theorem scalar_joint_endpoint (hc : 0 < P.scalarRate)
    (t : GridTree X (k+2)) (M : Finset X) (F : Assignment Bool M → ℝ)
    (hM : ∀ x ∈ M, (Signed.labels (k+2) t.expand).count x=1) :
    (P.scalarCascade (fun _ _ => 1)).jointMoment M F (k+3) (P.mass (k+2)) (t.expand ::ₘ 0) 0 =
      (P.scalarCascade (X := X) (fun _ _ => 1)).rootNormalizer (k+2) *
        ∫ z, F (fun x => oneSpin.symm (readNames M (shape t) z x)) ∂
          spinLaw (P.nativeScalar hc) ((Paper.parisiSchemeMeasure P.scheme).map P.scalarClock) P.floor
            (shape t) (mapClocks P.scalarClock (shape t) (clockTuple (schemeClock P.scheme) t)) := by
  let d := P.scalarCascade (X := X) (fun _ _ => 1)
  have h := (P.nativeScalarScheme (fun (_ : X) _ => 1) hc).root_joint_moment
    (P.nativeScalar_root_raw _ hc) t M (fun a => F (fun x => oneSpin.symm (a x))) rfl hM
  rw [P.scalarScheme_profile,P.scalarScheme_clock,← map_clockTuple] at h
  have he := d.jointMoment_restate oneSpin M F (k+3) (P.mass (k+2)) (t.expand ::ₘ 0) 0
  have hzero : fieldIsoMap oneSpin (0 : FiniteStateField Bool) = 0 := map_zero _
  rw [hzero] at he
  have hn : (P.scalarAsConfig (X := X) (fun _ _ => 1)).rootNormalizer (k+2) = d.rootNormalizer (k+2) := by
    unfold Cascade.rootNormalizer
    change Real.exp (P.mass (k+2)*(d.restate oneSpin).potential (k+2+1) 0) =
      Real.exp (P.mass (k+2)*d.potential (k+2+1) 0)
    rw [← hzero,d.restate_potential]
  rw [← he]
  have hm : (P.scalarAsConfig (X := X) (fun _ _ => 1)).mass (k+2) = P.floor := by
    change vectorRootInterpolationMass P.scheme P.floor (k+1) = P.floor
    simp [vectorRootInterpolationMass]
  rw [hn,hm] at h
  rw [show P.mass (k+2) = P.floor from hm]
  exact h

end SKRow.Schedule
end
end SKSharp.Heat
