module
public import SKUpper.Route.TaggedFourSpin
import all SKUpper.Route.TaggedFourSpin
public import SKUpper.Assemblies.III.TaggedEarlierV3

@[expose] public section
noncomputable section
open MeasureTheory FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped BigOperators Classical

namespace SKUpper.Route

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

theorem taggedSingleOldFresh_eq_fourSpin {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (i j : Fin 2) (hne : i ≠ j) (b : AddressChoice A.val.base.vertices)
    (hb : legalChoice D A.val.base.skeleton b) :
    let u : A.val.FirstChoice := .oldFresh i b
    let U := u.apply A.val.first
    TaggedEarlierV3.restrictedSecondMoment A.val 0 1 p u =
      TaggedEarlierV3.oldAndCurrentIntegral (D := D) U.after (fun v =>
        taggedSecondFourSpin D (v.apply (A.val.second u)) (U.keep.spin j) U.second p) := by
  intro u U
  obtain ⟨_,_,hfirst,_,_,_⟩ := A.val.firstGeometry.2.1 i b hb
  have hU : U.first = U.keep.spin i := hfirst
  unfold TaggedEarlierV3.restrictedSecondMoment
  congr 1
  funext v
  let V := v.apply (A.val.second u)
  let X := A.val.summand u v
  change (if atOriginalTag V.after (V.first,V.second) p then scalarPairMoment D X 0 1 {0,1,2} else 0) = _
  unfold taggedSecondFourSpin
  split_ifs <;> try rfl
  unfold scalarPairMoment taggedScalarSpinMoment
  dsimp only
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  dsimp only
  rw [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1,2} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),Finset.prod_singleton]
  let s (l : Fin V.arity) := Paper.spinSign (spinAt (V.after.original.labels l) z.2 0)
  let c := s V.first * s V.second
  let old := fun l : Fin 2 => s (V.keep.spin (U.keep.spin l))
  let fresh := s (V.keep.spin U.second)
  change (old 0 * old 1) * ((s (V.keep.spin U.first) * fresh) * c) = (old j * fresh) * c
  rw [hU]
  change (old 0 * old 1) * ((old i * fresh) * c) = (old j * fresh) * c
  have hp : old 0 * old 1 = old j * old i := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact mul_comm _ _
    · rfl
    · exact (hne rfl).elim
  have hs : old i * old i = 1 := by
    unfold old s
    cases spinAt (V.after.original.labels (V.keep.spin (U.keep.spin i))) z.2 0 <;> norm_num [Paper.spinSign]
  rw [hp]
  calc
    _ = (old j * fresh) * (old i * old i) * c := by ring
    _ = _ := by rw [hs,mul_one]

end SKUpper.Route
