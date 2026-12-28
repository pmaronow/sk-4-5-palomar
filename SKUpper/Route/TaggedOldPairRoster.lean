module
public import SKUpper.Route.TaggedFourOldPrice
public import SKUpper.Assemblies.III.RouteTiedTaggedSame
public import SKUpper.Assemblies.VI.ReservedAppendOldPairRelabelV8

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper
open scoped Classical BigOperators
namespace SKUpper.Route

def isTaggedOldPair {v k : ℕ} : WithinMove v k → Bool
  | .oldPair _ _ _ => true
  | _ => false

def taggedWithoutDoubleOld {D : Trial} {k : ℕ} (C : ConnectedAppends D k)
    (F : (u : C.FirstChoice) → C.SecondChoice u → ℝ) : ℝ :=
  C.integral (fun u v => if isTaggedOldPair u && isTaggedOldPair v then 0 else F u v)

def TaggedFourOldNativeRosterV1Statement : Prop :=
  ∀ (D : Trial) (C : ConnectedAppends D 4) (F : (u : C.FirstChoice) → C.SecondChoice u → ℝ),
    C.integral F - taggedWithoutDoubleOld C F =
      ∑ i : FourOldPair, ∑ j : FourOldPair,
        let u : C.FirstChoice := .oldPair i.val.1 i.val.2 i.property
        F u (taggedSecondOldPair C u j.val.1 j.val.2 j.property)

def TaggedDoubleOldOnTieV1Statement : Prop :=
  ∀ (D : Trial) (p : Level), p ∈ physicalInterior →
    ∀ (A : protectedAppendsChoice D p p) (i j : FourOldPair),
      let u : A.val.FirstChoice := .oldPair i.val.1 i.val.2 i.property
      let v := taggedSecondOldPair A.val u j.val.1 j.val.2 j.property
      let X := A.val.summand u v
      atOriginalTag X.history X.first p ∧ atOriginalTag X.history X.second p

def taggedTieRawRead {D : Trial} {p : Level} (A : protectedAppendsChoice D p p)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u) : ℝ :=
  let X := A.val.summand u v
  if atOriginalTag X.history X.first p ∧ atOriginalTag X.history X.second p then
    scalarPairMoment D X 0 1 {0,1,2} else 0

theorem restrictedTiedMoment_removeDoubleOld {D : Trial} {p : Level}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (hp : p ∈ physicalInterior) (A : protectedAppendsChoice D p p)
    (roster : TaggedFourOldNativeRosterV1Statement) (marks : TaggedDoubleOldOnTieV1Statement)
    (parity : TaggedFourIndependentParityV1Statement) (table : TaggedFourOldParityTableV1Statement) :
    let R := responseScalarRow D
    let a := varianceMap D p
    let T := Marked.rowTerminalFromV3 R a
    let μ := Marked.rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
    let m := fun x => ∫ s, Paper.spinSign (s 0) ∂T x
    restrictedScalarJointMoment D A.val 0 1 p p =
      taggedWithoutDoubleOld A.val (taggedTieRawRead A) + ∫ x, 16 + 112 * m x ^ 2 + 16 * m x ^ 4 ∂μ := by
  have h := roster D A.val (taggedTieRawRead A)
  have he : A.val.integral (taggedTieRawRead A) - taggedWithoutDoubleOld A.val (taggedTieRawRead A) =
      tiedFourOldContribution A := by
    rw [h]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact ite_eq_left (marks D p hp A i j)
  rw [tiedFourOldContribution_eq clock A parity table] at he
  change A.val.integral (taggedTieRawRead A) = _
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

end SKUpper.Route
