module
public import SKUpper.Assemblies.III.RouteProjectedSpinLaw
public import SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition
public import SKUpper.Route.BothFreshFingerprint
import all SKUpper.Route.BothFreshFingerprint
import all SKUpper.Assemblies.III.RouteSingleForkScalarProduct
import all SKUpper.Assemblies.III.TaggedLaterV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open scoped Classical BigOperators
namespace SKUpper.Route
open Marked
open private pairMeet_keep from SKUpper.Route.BothFreshFingerprint
open private imageOriginal from SKUpper.Assemblies.III.RouteSingleForkScalarProduct
open private responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedLaterV3

def taggedOriginalSpinLaw {k : ℕ} (D : Trial) (G : OriginalTree k) : Measure (Fin k → Configuration 1) :=
  (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree).map
    (fun (z : RawSample 1 G.tree) (i : Fin k) => spinAt (G.labels i) z.2)

theorem scalarLaw_twoAppends_originals {D : Trial} {k : ℕ}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (C : ConnectedAppends D k) (hk : 0 < k) (u : C.FirstChoice) (v : C.SecondChoice u) :
    let X := C.summand u v
    let G := X.history.original
    (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree).map
      (fun (z : RawSample 1 G.tree) (i : Fin k) => spinAt (G.labels (X.original i)) z.2) =
      taggedOriginalSpinLaw D C.base.original := by
  let U := u.apply C.first
  let V := v.apply (C.second u)
  let retime {n : ℕ} (G : OriginalTree n) := imageOriginal D G clock.1.2.2.2.2.1.monotone
    clock.1.2.2.2.2.2.1 clock.1.2.2.2.2.2.2.1
  exact selectedTerminalLaw_eq_of_meets (responseScalarRow D) (responseScalarRow_admissible D clock)
    (retime V.after.original) (retime C.base.original) (V.keep.spin ∘ U.keep.spin) id hk
    (fun i j => (V.keep.spin_injective.comp U.keep.spin_injective).eq_iff) (fun i j =>
      congrArg (varianceMap D) ((pairMeet_keep V _ _).trans (pairMeet_keep U i j)))

def taggedSecondOldPair {D : Trial} {k : ℕ} (C : ConnectedAppends D k) (u : C.FirstChoice)
    (i j : Fin k) (h : i ≠ j) : C.SecondChoice u :=
  let U := u.apply C.first
  .oldPair (U.keep.spin i) (U.keep.spin j) (fun e => h (U.keep.spin_injective e))

def signedOldLabels {k : ℕ} (left right i j l m : Fin k) (s : Fin k → Configuration 1) : ℝ :=
  (Paper.spinSign (s left 0) * Paper.spinSign (s right 0)) *
    ((Paper.spinSign (s i 0) * Paper.spinSign (s j 0)) *
      (Paper.spinSign (s l 0) * Paper.spinSign (s m 0)))

theorem scalarMoment_twoOldPairs {D : Trial} {k : ℕ}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (C : ConnectedAppends D k) (left right i j l m : Fin k) (hij : i ≠ j) (hlm : l ≠ m) :
    let u : C.FirstChoice := .oldPair i j hij
    let v := taggedSecondOldPair C u l m hlm
    scalarPairMoment D (C.summand u v) left right {0,1,2} =
      ∫ s, signedOldLabels left right i j l m s ∂taggedOriginalSpinLaw D C.base.original := by
  let u : C.FirstChoice := .oldPair i j hij
  let U := u.apply C.first
  let v := taggedSecondOldPair C u l m hlm
  let V := v.apply (C.second u)
  let X := C.summand u v
  let G := X.history.original
  have hU := C.firstGeometry.1 i j hij
  have hV := (C.secondGeometry u).1 (U.keep.spin l) (U.keep.spin m)
    (fun e => hlm (U.keep.spin_injective e))
  have fk : X.first = (X.original i,X.original j) :=
    Prod.ext (congrArg V.keep.spin hU.1) (congrArg V.keep.spin hU.2.1)
  have sk : X.second = (X.original l,X.original m) := Prod.ext hV.1 hV.2.1
  have mapLaw := scalarLaw_twoAppends_originals clock C (Nat.zero_lt_of_lt left.isLt) u v
  dsimp only at mapLaw ⊢
  rw [← mapLaw]
  have hm : Measurable (fun (z : RawSample 1 G.tree) (a : Fin k) =>
      spinAt (G.labels (X.original a)) z.2) :=
    Measurable.of_eval fun a => (measurable_observationLeafSpin G.tree _).comp measurable_snd
  rw [integral_map hm.aemeasurable (measurable_of_finite (signedOldLabels left right i j l m)).aestronglyMeasurable]
  unfold scalarPairMoment
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  let get := fun a : Fin X.arity => spinAt (G.labels a) z.2
  change (∏ b ∈ ({0,1,2} : Finset (Fin 3)), Paper.spinSign (get (X.pair left right b).1 0) *
    Paper.spinSign (get (X.pair left right b).2 0)) =
    signedOldLabels left right i j l m (get ∘ X.original)
  rw [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1,2} : Finset (Fin 3))),
    Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
  simp only [ConnectedSummand.pair, signedOldLabels, Function.comp_apply, fk, sk]

end SKUpper.Route
