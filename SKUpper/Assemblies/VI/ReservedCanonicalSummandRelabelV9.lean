module
public import SKUpper.Assemblies.VI.ReservedCanonicalMoveRelabelV9
public import SKUpper.Joint.ContractedMeets

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace SKUpper

namespace ReservedSkeletonRelabelV7

variable {u v k l : ℕ} {T : MarkedSkeleton u k} {U : MarkedSkeleton v l}
  (R : ReservedSkeletonRelabelV7 T U)

theorem addressMeet_eq (a b : TreeAddress u) :
    addressMeet U (R.address a) (R.address b) = addressMeet T a b := by
  have common :
      {r : ℝ | ∃ i, onAncestry U i (R.vertex a.1) ∧ onAncestry U i (R.vertex b.1) ∧ r = (U.level i : ℝ)} =
        {r : ℝ | ∃ i, onAncestry T i a.1 ∧ onAncestry T i b.1 ∧ r = (T.level i : ℝ)} := by
    ext r
    constructor
    · rintro ⟨j,ha,hb,hj⟩
      obtain ⟨i,rfl⟩ := R.vertex.surjective j
      exact ⟨i,(R.ancestry_iff _ _).1 ha,(R.ancestry_iff _ _).1 hb,by rwa [R.level]⟩
    · rintro ⟨i,ha,hb,hi⟩
      exact ⟨R.vertex i,(R.ancestry_iff _ _).2 ha,(R.ancestry_iff _ _).2 hb,by rwa [← R.level]⟩
  simp only [addressMeet, ReservedSkeletonRelabelV7.address, Equiv.apply_eq_iff_eq,
    R.ancestry_iff, common]

end ReservedSkeletonRelabelV7

def reservedCanonicalFirstRelabelV9 {D : Trial} (A B : ConnectedAppends D 4)
    (R : ReservedSkeletonRelabelV7 A.base.skeleton B.base.skeleton)
    (u : A.FirstChoice) (hu : ReservedMoveLegalV4 D A.base u) :
    ReservedAppendRelabelV8 R (u.apply A.first)
      (((R.moveTransport (D := D)).move u).apply B.first) :=
  reservedCanonicalMoveRelabelV9 R A.first B.first A.firstGeometry B.firstGeometry u hu

def reservedCanonicalSecondRelabelV9 {D : Trial} (A B : ConnectedAppends D 4)
    (R : ReservedSkeletonRelabelV7 A.base.skeleton B.base.skeleton)
    (u : A.FirstChoice) (hu : ReservedMoveLegalV4 D A.base u)
    (v : A.SecondChoice u) (hv : ReservedMoveLegalV4 D (u.apply A.first).after v) :=
  reservedCanonicalMoveRelabelV9 (reservedCanonicalFirstRelabelV9 A B R u hu).geometry
    (A.second u) (B.second ((R.moveTransport (D := D)).move u))
    (A.secondGeometry u) (B.secondGeometry ((R.moveTransport (D := D)).move u)) v hv

theorem reservedCanonicalSummand_namesAndMeetsV9 {D : Trial} (A B : ConnectedAppends D 4)
    (R : ReservedSkeletonRelabelV7 A.base.skeleton B.base.skeleton) (oldNames : ∀ i, R.spin i = i)
    (u : A.FirstChoice) (hu : ReservedMoveLegalV4 D A.base u)
    (v : A.SecondChoice u) (hv : ReservedMoveLegalV4 D (u.apply A.first).after v) :
    let first := reservedCanonicalFirstRelabelV9 A B R u hu
    let final := reservedCanonicalSecondRelabelV9 A B R u hu v hv
    let u' := (R.moveTransport (D := D)).move u
    let v' := (first.geometry.moveTransport (D := D)).move v
    let X := A.summand u v
    let Y := B.summand u' v'
    let e := final.geometry.spin
    (∀ i, e (X.original i) = Y.original i) ∧
      (e X.first.1,e X.first.2) = Y.first ∧ (e X.second.1,e X.second.2) = Y.second ∧
      ∀ i j, pairMeet X.history.original (i,j) = pairMeet Y.history.original (e i,e j) := by
  intro first final u' v' X Y e
  constructor
  · intro i
    change e ((v.apply (A.second u)).keep.spin ((u.apply A.first).keep.spin i)) =
      (v'.apply (B.second u')).keep.spin ((u'.apply B.first).keep.spin i)
    rw [show e = final.geometry.spin from rfl, final.keepSpin, first.keepSpin, oldNames]
    rfl
  constructor
  · exact Prod.ext
      ((final.keepSpin (u.apply A.first).first).trans
        (congrArg (v'.apply (B.second u')).keep.spin first.first))
      ((final.keepSpin (u.apply A.first).second).trans
        (congrArg (v'.apply (B.second u')).keep.spin first.second))
  constructor
  · exact Prod.ext final.first final.second
  · intro i j
    have oldMeet := sameOriginalTerminal_of_contraction X.history.vertices X.arity X.history.skeleton
      X.history.original ⟨X.history.contraction⟩ i j
    have newMeet := sameOriginalTerminal_of_contraction Y.history.vertices Y.arity Y.history.skeleton
      Y.history.original ⟨Y.history.contraction⟩ (e i) (e j)
    have same := final.geometry.addressMeet_eq (X.history.skeleton.terminal i,1)
      (X.history.skeleton.terminal j,1)
    change addressMeet Y.history.skeleton (final.geometry.vertex (X.history.skeleton.terminal i),1)
      (final.geometry.vertex (X.history.skeleton.terminal j),1) =
        addressMeet X.history.skeleton (X.history.skeleton.terminal i,1) (X.history.skeleton.terminal j,1) at same
    have nameTerminal (s : Fin X.arity) : final.geometry.vertex (X.history.skeleton.terminal s) =
        Y.history.skeleton.terminal (e s) := final.geometry.terminal s
    rw [nameTerminal, nameTerminal] at same
    exact oldMeet.trans (same.symm.trans newMeet.symm)

end SKUpper
