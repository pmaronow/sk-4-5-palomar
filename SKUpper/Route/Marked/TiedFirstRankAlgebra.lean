module
public import SKUpper.Assemblies.III.TaggedLaterV3

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators Classical

namespace SKUpper.Route.TiedFirstRank

open TaggedLaterV3

def originalChildJet (raw : ℝ × ℝ) (i : Fin 4) : ℝ × ℝ :=
  if i = 0 ∨ i = 1 then raw else (1, 0)

def selectedChildJet (tested introduced : ℝ × ℝ) (i : Fin 4) : ℝ × ℝ :=
  if i = 0 ∨ i = 1 then tested else introduced

def firstRows (m : ℝ) (raw tested introduced : ℝ × ℝ) : ℝ :=
    let original := originalChildJet raw
    let selected := selectedChildJet tested introduced
    let localPair := fun i j : Fin 4 => childPairCoefficient (List.ofFn fun k : Fin 4 =>
      if k = i ∨ k = j then selected k else original k)
    let oneNew := fun i : Fin 4 => childPairCoefficient
      (List.ofFn (fun k : Fin 4 => if k = i then selected k else original k) ++ [raw])
    let twoNew := childPairCoefficient (List.ofFn original ++ [raw, raw])
    (∑ i, ∑ j, if i = j then 0 else localPair i j) -
      2 * (3 * m) * (∑ i, oneNew i) + ((3 * m) ^ 2 + m * (3 * m)) * twoNew

private theorem firstRows_count (m : ℝ) (raw tested introduced : ℝ × ℝ) :
    firstRows m raw tested introduced =
      2 * childPairCoefficient [tested, tested, (1, 0), (1, 0)] +
      8 * childPairCoefficient [tested, raw, introduced, (1, 0)] +
      2 * childPairCoefficient [raw, raw, introduced, introduced] -
      12 * m * (childPairCoefficient [tested, raw, (1, 0), (1, 0), raw] +
        childPairCoefficient [raw, raw, introduced, (1, 0), raw]) +
      12 * m ^ 2 * childPairCoefficient [raw, raw, (1, 0), (1, 0), raw, raw] := by
  rcases raw with ⟨a, da⟩
  rcases tested with ⟨b, db⟩
  rcases introduced with ⟨c, dc⟩
  simp only [firstRows, Fin.sum_univ_succ, Fin.sum_univ_zero, List.ofFn_succ, List.ofFn_zero, List.cons_append,
    List.nil_append, originalChildJet, selectedChildJet]
  norm_num [childPairCoefficient, childProductCoefficients]
  ring

def firstRowsOnRanks (D : Trial) (p : Level) (x : ℝ) : ℝ :=
  firstRows (cdf D p) (childJetAt (scalarColumnGradient D (varianceMap D p)) x)
    (childJetAt (testedChildOnRanks D p) x) (childJetAt (unusedChildOnRanks D p) x)

theorem firstRowsOnRanks_eq (D : Trial) (p : Level) :
    firstRowsOnRanks D p = fourChildTrace D p :=
  funext fun _ => firstRows_count _ _ _ _

def slotWeight (base : Fin 4 → ℝ × ℝ) (i : Fin 4)
    (extra : List (ℝ × ℝ)) (jet : ℝ × ℝ) : ℝ :=
  childPairCoefficient (List.ofFn (fun k : Fin 4 => if k = i then jet else base k) ++ extra)

theorem coefficient_update (base : Fin 4 → ℝ × ℝ) (i : Fin 4)
    (extra : List (ℝ × ℝ)) (jet : ℝ × ℝ) :
    childPairCoefficient (List.ofFn (fun k : Fin 4 =>
      if k = i then jet else base k) ++ extra) =
    jet.1 * slotWeight base i extra (1,0) + jet.2 * slotWeight base i extra (0,1) := by
  rcases jet with ⟨u,du⟩
  fin_cases i <;>
    simp only [List.ofFn_succ,List.ofFn_zero,Fin.succ_zero_eq_one,List.cons_append,List.nil_append] <;>
    norm_num [slotWeight,childPairCoefficient,childProductCoefficients] <;> ring

theorem integral_coefficient_update {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {jet : X → ℝ × ℝ} (hv : Integrable (fun x => (jet x).1) ν)
    (hs : Integrable (fun x => (jet x).2) ν) (base : Fin 4 → ℝ × ℝ) (i : Fin 4)
    (extra : List (ℝ × ℝ)) :
    (∫ x, childPairCoefficient (List.ofFn (fun k : Fin 4 =>
      if k = i then jet x else base k) ++ extra) ∂ν) =
      childPairCoefficient (List.ofFn (fun k : Fin 4 =>
        if k = i then ((∫ x, (jet x).1 ∂ν), (∫ x, (jet x).2 ∂ν)) else base k) ++ extra) := by
  simp_rw [coefficient_update]
  rw [integral_add (hv.mul_const _) (hs.mul_const _),integral_mul_const,integral_mul_const]

theorem integrable_coefficient_update {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {jet : X → ℝ × ℝ} (hv : Integrable (fun x => (jet x).1) ν)
    (hs : Integrable (fun x => (jet x).2) ν) (base : Fin 4 → ℝ × ℝ) (i : Fin 4)
    (extra : List (ℝ × ℝ)) :
    Integrable (fun x => childPairCoefficient (List.ofFn (fun k : Fin 4 =>
      if k = i then jet x else base k) ++ extra)) ν := by
  simp_rw [coefficient_update]
  exact (hv.mul_const _).add (hs.mul_const _)

theorem coefficient_update_sub (base : Fin 4 → ℝ × ℝ) (i : Fin 4)
    (extra : List (ℝ × ℝ)) (u v : ℝ × ℝ) :
    childPairCoefficient (List.ofFn (fun k : Fin 4 =>
      if k = i then (u.1 - v.1,u.2 - v.2) else base k) ++ extra) =
    childPairCoefficient (List.ofFn (fun k : Fin 4 => if k = i then u else base k) ++ extra) -
    childPairCoefficient (List.ofFn (fun k : Fin 4 => if k = i then v else base k) ++ extra) := by
  simp_rw [coefficient_update]
  ring

end SKUpper.Route.TiedFirstRank
