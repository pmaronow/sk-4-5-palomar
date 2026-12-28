module
public import SKUpper.Assemblies.VI.ReservedScalarPaidForkBlockV1
public import SKUpper.Assemblies.VI.ReservedScalarSeparatedMomentV5
import all SKUpper.Assemblies.VI.ReservedScalarSeparatedMomentV5

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon
open scoped Classical

namespace SKUpper

def reservedScalarPairOccurrences {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (left right : Fin k) (B : Finset (Fin 3)) :
    List (SpinAddress X.history.original.tree) :=
  (B.toList.map fun b =>
    let p := X.pair left right b
    (X.history.original.labels p.1,X.history.original.labels p.2)).flatMap
      (fun p => [p.1,p.2])

theorem reservedScalarPairOccurrences_length {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (left right : Fin k) (B : Finset (Fin 3)) :
    (reservedScalarPairOccurrences X left right B).length = 2 * B.card := by
  change (pairLeaves (B.toList.map fun b =>
    let p := X.pair left right b
    (X.history.original.labels p.1,X.history.original.labels p.2))).length = 2 * B.card
  simp [pairLeaves_length]

theorem scalarPairMoment_eq_nativeOccurrenceValue
    (rows : RowKernelStatement) (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (left right : Fin k) (B : Finset (Fin 3)) :
    scalarPairMoment D X left right B =
      reservedScalarTreeValueV5 D 0 (varianceMap D ∘ X.history.original.level)
        X.history.original.tree (reservedScalarPairOccurrences X left right B) 0 := by
  let G := X.history.original
  let Q := varianceMap D ∘ G.level
  have htop : Q 0 = 1 := by
    change varianceMap D (G.level 0) = 1
    rw [G.schedule.2.1,clock.2.2.2.2.2.2.1]
  have hmono : Antitone Q := clock.2.2.2.2.1.monotone.comp_antitone G.schedule.1
  have hbot : Q G.depth = 0 := by
    change varianceMap D (G.level G.depth) = 0
    rw [G.schedule.2.2,clock.2.2.2.2.2.1]
  by_cases live : B.Nonempty
  · obtain ⟨j,hj⟩ := live
    let A := fun b : Fin 3 => let p := X.pair left right b; (G.labels p.1,G.labels p.2)
    change scalarPairMoment D X left right B =
      reservedScalarTreeValueV5 D 0 Q G.tree (pairLeaves (B.toList.map A)) 0
    rw [scalarPairMoment_treeValueV5 rows D clock mass X left right B j hj]
    unfold reservedScalarTreeValueV5
    apply integral_congr_ae
    exact .of_forall fun z => by
      let f := fun i : Fin 3 => Paper.spinSign ((spinAt (A i).1 z : Configuration 1) 0) *
        Paper.spinSign ((spinAt (A i).2 z : Configuration 1) 0)
      change reservedScalarSpinProductV5 G.tree (pairLeaves (A j :: (B.erase j).toList.map A)) z =
        reservedScalarSpinProductV5 G.tree (pairLeaves (B.toList.map A)) z
      rw [spinProduct_pairs,spinProduct_pairs]
      simp only [List.map_cons,List.map_map,List.prod_cons]
      change f j * ((B.erase j).toList.map f).prod = (B.toList.map f).prod
      rw [← List.prod_toFinset f (Finset.nodup_toList _), Finset.toList_toFinset,
        ← List.prod_toFinset f (Finset.nodup_toList _), Finset.toList_toFinset]
      exact Finset.mul_prod_erase _ _ hj
  · have he := Finset.not_nonempty_iff_eq_empty.mp live
    subst B
    let _ : IsProbabilityMeasure (rawLaw (responseScalarRow D) Q G.tree) :=
      (rows 1 (responseScalarRow D) (responseScalarRow_admissibleV5 D clock mass)).2.2.2.2.2.2.2
        G.depth Q G.tree htop hmono hbot
    have hval := Route.reservedScalarTreeValue_nil rows D clock mass 0 Q htop hmono G.tree 0
    rw [show reservedScalarPairOccurrences X left right ∅ = [] by simp [reservedScalarPairOccurrences],hval]
    simp [scalarPairMoment, G, Q]

theorem scalarPairMoment_eq_occupiedForkTree
    (rows : RowKernelStatement) (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (left right : Fin k) (B : Finset (Fin 3)) :
    let G := X.history.original
    let L := reservedScalarPairOccurrences X left right B
    scalarPairMoment D X left right B =
      (Route.scalarOccupiedForkTree G.tree L).eval D 0 (varianceMap D ∘ G.level) 0 0 := by
  intro G L
  have mono := clock.2.2.2.2.1
  have zero := clock.2.2.2.2.2.1
  have one := clock.2.2.2.2.2.2.1
  have htop : (varianceMap D ∘ G.level) 0 = 1 := by simp [G.schedule.2.1,one]
  have hmono : Antitone (varianceMap D ∘ G.level) := mono.monotone.comp_antitone G.schedule.1
  have hbot : (varianceMap D ∘ G.level) G.depth = 0 := by simp [G.schedule.2.2,zero]
  rw [scalarPairMoment_eq_nativeOccurrenceValue rows D clock mass]
  exact (Route.reservedScalarTreeValue_eq_occupiedForkTree rows D clock mass 0 _ htop hmono
    G.tree L 0).trans (congrArg (fun t =>
      (Route.scalarOccupiedForkTree G.tree L).eval D 0 (varianceMap D ∘ G.level) t 0) hbot)

theorem scalarPairMoment_paidFactors_card_le_six {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (left right : Fin k) (B : Finset (Fin 3)) (paid : ℕ → Bool) :
    (((Route.scalarOccupiedForkTree X.history.original.tree
      (reservedScalarPairOccurrences X left right B)).simultaneousFactors paid).length) ≤ 6 := by
  have h := Route.scalarOccupiedForkTree_simultaneousFactors_length paid X.history.original.tree
    (reservedScalarPairOccurrences X left right B)
  rw [reservedScalarPairOccurrences_length] at h
  have hcard : B.card ≤ 3 := by simpa using Finset.card_le_univ B
  omega

end SKUpper
