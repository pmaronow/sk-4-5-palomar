module
public import SKUpper.Assemblies.VI.ReservedCanonicalConnectedTransportV9
public import SKUpper.Assemblies.Infrastructure.ReservedClassPhysicalRelabel

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper.Marked

theorem reservedCanonicalReadoutLawV4 {D : Trial} (A B : ConnectedAppends D 4)
    (R : ReservedSkeletonRelabelV7 A.base.skeleton B.base.skeleton) (oldNames : ∀ i, R.spin i = i)
    (u : A.FirstChoice) (hu : ReservedMoveLegalV4 D A.base u)
    (v : A.SecondChoice u) (hv : ReservedMoveLegalV4 D (u.apply A.first).after v) :
    let first := reservedCanonicalFirstRelabelV9 A B R u hu
    let final := reservedCanonicalSecondRelabelV9 A B R u hu v hv
    let u' := (R.moveTransport (D := D)).move u
    let v' := (first.geometry.moveTransport (D := D)).move v
    (physicalSummandLaw D (B.summand u' v') 2 3).map (reservedObservedRelabelV6 final.geometry.spin) =
      physicalSummandLaw D (A.summand u v) 2 3 := by
  intro first final u' v'
  obtain ⟨names,firstPair,secondPair,meets⟩ := reservedCanonicalSummand_namesAndMeetsV9 A B R oldNames u hu v hv
  exact physicalSummandLaw_map_relabel_of_sameMeetsV6 _ _ _ names firstPair secondPair meets

theorem reservedCanonicalTestLaws_of_originsV4 {D : Trial} (A B : ConnectedAppends D 4)
    (R : ReservedSkeletonRelabelV7 A.base.skeleton B.base.skeleton) (oldNames : ∀ i, R.spin i = i)
    (strict : Bool) (c : Fin 13)
    (origins : ∀ (u : A.FirstChoice) (hu : ReservedMoveLegalV4 D A.base u)
      (v : A.SecondChoice u), ReservedMoveLegalV4 D (u.apply A.first).after v →
      let first := reservedCanonicalFirstRelabelV9 A B R u hu
      let X := A.summand u v
      let Y := B.summand ((R.moveTransport (D := D)).move u) ((first.geometry.moveTransport (D := D)).move v)
      X.history.testedOrigin X.first = Y.history.testedOrigin Y.first ∧
      X.history.testedOrigin X.second = Y.history.testedOrigin Y.second) :
    ReservedCanonicalConnectedTestLawsV9 A B R strict c := by
  intro u hu v hv first final u' v' X Y e
  obtain ⟨h₁,h₂⟩ := origins u hu v hv
  refine ⟨?_, reservedCanonicalReadoutLawV4 A B R oldNames u hu v hv⟩
  intro p q r
  change X.history.testedOrigin X.first = Y.history.testedOrigin Y.first at h₁
  change X.history.testedOrigin X.second = Y.history.testedOrigin Y.second at h₂
  rw [h₁,h₂]

end SKUpper.Marked
