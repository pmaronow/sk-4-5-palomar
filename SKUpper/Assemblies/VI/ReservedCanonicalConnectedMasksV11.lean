module
public import SKUpper.Assemblies.VI.ReservedProtectedInitialMarkMatchV11
public import SKUpper.Assemblies.VI.ReservedCanonicalAppendMarksV11
public import SKUpper.Assemblies.VI.ReservedCanonicalPhysicalObservationV10
public import SKUpper.Assemblies.VI.ReservedProtectedTiedSkeletonV8

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

theorem reservedCanonicalConnectedTestLaws_of_marksV11 {D : Trial} (A B : ConnectedAppends D 4)
    (R : ReservedSkeletonRelabelV7 A.base.skeleton B.base.skeleton) (names : ∀ i, R.spin i = i)
    (strict : Bool) (c : Fin 13) (base : ReservedMatchedMarksV11 strict R)
    (creation : A.base.nextMark = B.base.nextMark) :
    ReservedCanonicalConnectedTestLawsV9 A B R strict c := by
  apply reservedCanonicalConnectedTestLaws_of_masksV10 A B R names strict c
  intro u hu v hv
  let first := reservedCanonicalFirstRelabelV9 A B R u hu
  let last := reservedCanonicalSecondRelabelV9 A B R u hu v hv
  let u' := (R.moveTransport (D := D)).move u
  let v' := (first.geometry.moveTransport (D := D)).move v
  let X := A.summand u v
  let Y := B.summand u' v'
  let E : ReservedSkeletonRelabelV7 X.history.skeleton Y.history.skeleton := last.geometry
  have paired := reservedCanonicalSummand_namesAndMeetsV9 A B R names u hu v hv
  have initial := reservedCanonicalAppendMarksV11 R A.first B.first A.firstGeometry B.firstGeometry
    strict base creation u hu first
  have final := reservedCanonicalAppendMarksV11 first.geometry (A.second u) (B.second u')
    (A.secondGeometry u) (B.secondGeometry u') strict initial.1 initial.2 v hv last
  have ce {a : Fin X.arity × Fin X.arity} {b : Fin Y.arity × Fin Y.arity}
      (same : (E.spin a.1,E.spin a.2) = b) :
      reservedOriginCodeV11 strict (X.history.testedOrigin a) =
      reservedOriginCodeV11 strict (Y.history.testedOrigin b) := by
    rw [reservedTestedOrigin_codeV11,reservedTestedOrigin_codeV11]
    have marks : ReservedMatchedMarksV11 strict E := final.1
    have vtx : E.vertex (X.history.testedVertex a) = Y.history.testedVertex b := by
      rw [← same]
      exact E.testedVertex_eq a.1 a.2
    exact congrArg (fun o => o.getD .unmarked)
      ((marks (X.history.testedVertex a)).trans
        (congrArg (reservedMarkFindV11 strict Y.history.marks) vtx))
  have f : (E.spin X.first.1,E.spin X.first.2) = Y.first := paired.2.1
  have s : (E.spin X.second.1,E.spin X.second.2) = Y.second := paired.2.2.1
  change ∀ a b r,
    (componentClass strict (X.history.testedOrigin X.first) (X.history.testedOrigin X.second) a b r = some c) ↔
    (componentClass strict (Y.history.testedOrigin Y.first) (Y.history.testedOrigin Y.second) a b r = some c)
  intro a b r
  have same :
      componentClass strict (X.history.testedOrigin X.first) (X.history.testedOrigin X.second) a b r =
      componentClass strict (Y.history.testedOrigin Y.first) (Y.history.testedOrigin Y.second) a b r := by
    rw [← reservedComponentClass_originCodeV11 strict (X.history.testedOrigin X.first)
      (X.history.testedOrigin X.second) a b r, ce f, ce s, reservedComponentClass_originCodeV11]
  rw [same]

theorem reservedProtectedConnectedTestLawsV11 {D : Trial} {p q : Level}
    (A B : protectedAppendsChoice D p q)
    (R : ReservedSkeletonRelabelV7 A.val.base.skeleton B.val.base.skeleton) (names : ∀ i, R.spin i = i)
    (strict : Bool) (sep : strict = true → q < p) (c : Fin 13) :
    ReservedCanonicalConnectedTestLawsV9 A.val B.val R strict c := by
  obtain ⟨marks,creation⟩ := reservedProtectedInitialMarkMatchV11 A B R names strict sep
  exact reservedCanonicalConnectedTestLaws_of_marksV11 A.val B.val R names strict c marks creation

theorem reservedProtectedTiedChoiceSpan_of_borelV11 {D : Trial} {q : Level}
    (hq : 0 < q) (h1 : q < 1) (A B : protectedAppendsChoice D q q) (c : Fin 13)
    (borel : ReservedConnectedClassBorelV6 B.val q false c) :
    Nonempty (ReservedClassChoiceSpanV6 q false c A.val B.val) := by
  obtain ⟨R,names⟩ := reservedProtectedTiedSkeletonRelabelV8 hq h1 A B
  obtain ⟨Q,ids⟩ := reservedProtectedTiedSkeletonRelabelV8 hq h1 B B
  have tied : false = true → q < q := fun h => (Bool.false_ne_true h).elim
  exact ⟨⟨B.val,
    reservedConnectedMoveTransport_of_canonicalV9 A.val B.val R names false c
      (reservedProtectedConnectedTestLawsV11 A B R names false tied c),
    reservedConnectedMoveTransport_of_canonicalV9 B.val B.val Q ids false c
      (reservedProtectedConnectedTestLawsV11 B B Q ids false tied c),borel⟩⟩

end SKUpper
