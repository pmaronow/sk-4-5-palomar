module
public import UActualSplit
public import SKUpper.Assemblies.III.ActiveRowConnectedCornerV3
import all SKUpper.Marked.ComparisonJetCorner
import all SKUpper.Marked.HeatAssembly
import all UActualSplit
import all SKUpper.Assemblies.III.ActiveRowRawJet
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set Filter MeasureTheory FourPapersCommon QuantitativePaper SKUpper SKUpper.Marked
open scoped Topology NNReal

namespace SKSharp
noncomputable section

open private exists_rawTestsBounded sourceSquare_axis from SKUpper.Marked.ComparisonJetCorner
open private unitSegment square_axis corner_eq from SKUpper.Marked.HeatAssembly
open private local_sourceJet_deriv_face_zero local_sourceJet_deriv_face_one from UActualSplit
open private singleForkProbe protectedProbe protectedClip probeTest_singleFork probeTest_protected
  from SKUpper.Assemblies.III.ActiveRowRawJet

set_option maxHeartbeats 1000000

theorem actualCornerContinuity {D : Trial} (clock : VarianceClockGeometry D)
    (jets : ActualRepeatedSourceJetOn D) (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (factors : List (RawTreeTest D)) (hf : ∀ X ∈ factors, 0 < X.arity) (i j : Fin 2) :
    ContinuousWithinAt (fun z : ℝ × ℝ => sourceJet A (squareParameters z.1 z.2) [i,j] factors)
      (Icc 0 1 ×ˢ Icc 0 1) (0,0) := by
  obtain ⟨B, hB1, hB⟩ := exists_rawTestsBounded factors hf
  let I : Set ℝ := Icc 0 1
  let L := rawTestArity factors
  let M := sourceJetEnvelope D 3 L B
  have hM : 0 ≤ M := sourceJetEnvelope_nonneg D 3 L (by linarith)
  have hbound (ζ : SourceParameters) (c : Fin 2) :
      |sourceJet A ζ [i,j,c] factors| ≤ M := by
    have hprob (k : ℕ) (H : HistoryTree k) := (Marked.normalizedRowLawsV3.1 _ _ ((rows_of_clockGeometry D clock).1 ζ)).2.2.2.2.2.2.2
      H.original.depth H.original.level H.original.tree H.original.schedule.2.1
      H.original.schedule.1 H.original.schedule.2.2
    exact abs_sourceJet_le A ζ [i,j,c] factors L B hB1 le_rfl hB hprob
  let f := fun x y => sourceJet A (squareParameters x y) [i,j] factors
  have h₀ (x : ℝ) (hx : x ∈ I) (y : ℝ) :
      HasDerivWithinAt (fun s => f s y)
        (sourceJet A (squareParameters x y) [i,j,0] factors) I x := by
    have h := (jets A hA factors hf [i,j] (squareParameters x y) 0 (by simp)).2.2
    simp only [sourceSquare_axis, ite_true] at h
    have coord : ((squareParameters x y 0 : Level) : ℝ) = x := by
      simp [squareParameters, sourceParameter, projIcc_of_mem _ hx]
    simpa only [f, coord, List.cons_append, List.nil_append] using h
  have h₁ (x y : ℝ) (hy : y ∈ I) :
      HasDerivWithinAt (f x)
        (sourceJet A (squareParameters x y) [i,j,1] factors) I y := by
    have h := (jets A hA factors hf [i,j] (squareParameters x y) 1 (by simp)).2.2
    simp only [sourceSquare_axis, show (1 : Fin 2) ≠ 0 by decide, ite_false] at h
    have coord : ((squareParameters x y 1 : Level) : ℝ) = y := by
      simp [squareParameters, sourceParameter, projIcc_of_mem _ hy]
    simpa only [f, coord, List.cons_append, List.nil_append] using h
  have hx (x x' : ℝ) (hx : x ∈ I) (hx' : x' ∈ I) (y : ℝ) :
      |f x' y - f x y| ≤ M * |x'-x| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => h₀ s hs y) (fun s _ => by
        simpa only [Real.norm_eq_abs] using (hbound (squareParameters s y) 0)) (convex_Icc 0 1) hx hx'
  have hy (x y y' : ℝ) (hy : y ∈ I) (hy' : y' ∈ I) :
      |f x y' - f x y| ≤ M * |y'-y| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => h₁ x s hs) (fun s _ => by
        simpa only [Real.norm_eq_abs] using (hbound (squareParameters x s) 1)) (convex_Icc 0 1) hy hy'
  have hLip : LipschitzOnWith ⟨2*M, by positivity⟩ (Function.uncurry f) (I ×ˢ I) := by
    apply lipschitzOnWith_iff_dist_le_mul.2
    intro u hu v hv
    change dist (f u.1 u.2) (f v.1 v.2) ≤ (2*M) * max (dist u.1 v.1) (dist u.2 v.2)
    have hfirst := hx v.1 u.1 hv.1 hu.1 u.2
    have hsecond := hy v.1 v.2 u.2 hv.2 hu.2
    calc
      _ ≤ dist (f u.1 u.2) (f v.1 u.2) + dist (f v.1 u.2) (f v.1 v.2) :=
        dist_triangle _ _ _
      _ ≤ M * dist u.1 v.1 + M * dist u.2 v.2 := by
        simpa only [Real.dist_eq] using add_le_add hfirst hsecond
      _ ≤ _ := by
        have hleft := mul_le_mul_of_nonneg_left (le_max_left (dist u.1 v.1) (dist u.2 v.2)) hM
        have hright := mul_le_mul_of_nonneg_left (le_max_right (dist u.1 v.1) (dist u.2 v.2)) hM
        linarith
  have hzero : (0,0) ∈ I ×ˢ I := by simp [I]
  exact hLip.continuousOn _ hzero

theorem actualMixedSourceCorner {D : Trial} (clock : VarianceClockGeometry D)
    (jets : ActualRepeatedSourceJetOn D) (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (factors : List (RawTreeTest D)) (hf : ∀ X ∈ factors, 0 < X.arity) :
    sourceJet A (squareParameters 0 0) [0,1] factors =
      sourceJet A (squareParameters 0 0) [1,0] factors := by
  let v := fun (moves : List (Fin 2)) (x y : ℝ) => sourceJet A (squareParameters x y) moves factors
  have h₀ (moves : List (Fin 2)) (hm : moves.length ≤ 1) (x : ℝ) (hx : x ∈ unitSegment) (y : ℝ) :
      HasDerivWithinAt (fun s => v moves s y) (v (moves++[0]) x y) unitSegment x := by
    have h := (jets A hA factors hf moves (squareParameters x y) 0 (by omega)).2.2
    simp only [square_axis, ite_true] at h
    have coord : ((squareParameters x y 0 : Level) : ℝ) = x := by
      simp [squareParameters, sourceParameter, projIcc_of_mem _ hx]
    simpa only [v, coord] using h
  have h₁ (moves : List (Fin 2)) (hm : moves.length ≤ 1) (x y : ℝ) (hy : y ∈ unitSegment) :
      HasDerivWithinAt (v moves x) (v (moves++[1]) x y) unitSegment y := by
    have h := (jets A hA factors hf moves (squareParameters x y) 1 (by omega)).2.2
    simp only [square_axis, show (1 : Fin 2) ≠ 0 by decide, ite_false] at h
    have coord : ((squareParameters x y 1 : Level) : ℝ) = y := by
      simp [squareParameters, sourceParameter, projIcc_of_mem _ hy]
    simpa only [v, coord] using h
  exact corner_eq v h₀ h₁ (actualCornerContinuity clock jets A hA factors hf 0 1)
    (actualCornerContinuity clock jets A hA factors hf 1 0)

private abbrev unitInterval : Set ℝ := Icc 0 1

theorem actualCornerDerivativesOfRawJets
    {D : Trial} (clock : VarianceClockGeometry D) (jets : ActualRepeatedSourceJetOn D) {A : SourceChoices D}
    (hA : RealizedSourceChoices D A)
    {tag : MarkedTest} {p q : Level} {factors subtracted : List (RawTreeTest D)}
    (hf : ∀ X ∈ factors, 0 < X.arity) (hg : ∀ X ∈ subtracted, 0 < X.arity)
    (hval : ∀ x y, activeRowValue D tag p q x y = activeRowRawJet A x y factors subtracted []) :
    iteratedDerivWithin 2 (activePureRow D tag p q) unitInterval 0 =
        activeRowRawJet A 0 0 factors subtracted [0, 0] ∧
      derivWithin (activeMixedRow D tag p q) unitInterval 0 =
        activeRowRawJet A 0 0 factors subtracted [0, 1] ∧
      activeRowRawJet A 0 0 factors subtracted [0, 1] =
        activeRowRawJet A 0 0 factors subtracted [1, 0] := by
  have hI : UniqueDiffOn ℝ unitInterval := uniqueDiffOn_Icc zero_lt_one
  have hzero : (0 : ℝ) ∈ unitInterval := by simp [unitInterval]
  let J := fun moves x y => activeRowRawJet A x y factors subtracted moves
  have hd₀ (moves : List (Fin 2)) (hlen : moves.length < 4) (x y : ℝ) (hx : x ∈ unitInterval) :
      HasDerivWithinAt (fun a => J moves a y) (J (moves ++ [0]) x y) unitInterval x :=
    (local_sourceJet_deriv_face_zero jets hA factors hf moves hlen hx).sub
      (local_sourceJet_deriv_face_zero jets hA subtracted hg moves hlen hx)
  have hfirst (x y : ℝ) (hx : x ∈ unitInterval) :
      derivWithin (fun a => activeRowValue D tag p q a y) unitInterval x = J [0] x y := by
    rw [show (fun a => activeRowValue D tag p q a y) = fun a => J [] a y from
      funext (fun a => hval a y)]
    exact (hd₀ [] (by decide) x y hx).derivWithin (hI x hx)
  have hpure : EqOn (derivWithin (activePureRow D tag p q) unitInterval)
      (fun x => J [0] x 0) unitInterval := fun x hx => hfirst x 0 hx
  have hmix : EqOn (activeMixedRow D tag p q) (fun y => J [0] 0 y) unitInterval :=
    fun y _ => hfirst 0 y hzero
  have hmixedOrders := actualMixedSourceCorner clock jets A hA
  refine ⟨?_, ?_, ?_⟩
  · rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hpure (hpure hzero)]
    exact (hd₀ [0] (by decide) 0 0 hzero).derivWithin (hI 0 hzero)
  · rw [derivWithin_congr hmix (hmix hzero)]
    exact ((local_sourceJet_deriv_face_one jets hA factors hf [0] (by decide) hzero).sub
      (local_sourceJet_deriv_face_one jets hA subtracted hg [0] (by decide) hzero)).derivWithin
        (hI 0 hzero)
  · change sourceJet A (Marked.squareParameters 0 0) [0, 1] factors -
        sourceJet A (Marked.squareParameters 0 0) [0, 1] subtracted =
      sourceJet A (Marked.squareParameters 0 0) [1, 0] factors -
        sourceJet A (Marked.squareParameters 0 0) [1, 0] subtracted
    rw [hmixedOrders factors hf,
      hmixedOrders subtracted hg]

theorem actualCornerOneOriginalJet {D : Trial} (clock : VarianceClockGeometry D) (jets : ActualRepeatedSourceJetOn D) {A : SourceChoices D}
    (hA : RealizedSourceChoices D A) {p q : Level} (C : singleForkAppendsChoice D p) :
    let J := activeRowRawJet A 0 0 (singleProbeFactorsV3 D C.val.base)
      (singleProbeSubtractedV3 D C.val.base)
    activeRowPrefactor D .oneOriginal *
      (iteratedDerivWithin 2 (activePureRow D .oneOriginal p q) unitInterval 0 / 2 -
        derivWithin (activeMixedRow D .oneOriginal p q) unitInterval 0) =
      (J [0, 0] - J [0, 1] - J [1, 0]) / 2 := by
  have hval (x y : ℝ) : activeRowValue D .oneOriginal p q x y =
      activeRowRawJet A x y (singleProbeFactorsV3 D C.val.base) (singleProbeSubtractedV3 D C.val.base) [] := by
    rw [activeRowValue, probeTest_singleFork D p q _ _ C.property.1]
    simp [singleProbeFactorsV3, singleProbeSubtractedV3, activeRowRawJet, sourceJet,
      RawTreeTest.value, originalTestValue, singleForkProbe]
  have hpos (P : SourceTest D 2) (X : RawTreeTest D)
      (hX : X ∈ [⟨2, C.val.base, P⟩]) : 0 < X.arity := by
    rcases List.mem_singleton.mp hX with rfl
    exact Nat.zero_lt_succ _
  obtain ⟨hp, hm, ho⟩ := actualCornerDerivativesOfRawJets clock jets hA
    (factors := singleProbeFactorsV3 D C.val.base) (subtracted := singleProbeSubtractedV3 D C.val.base)
    (hpos _) (hpos _) hval
  dsimp only
  rw [hp, hm, ← ho, activeRowPrefactor]
  ring

theorem actualCornerProtectedPairJet {D : Trial} (clock : VarianceClockGeometry D) (jets : ActualRepeatedSourceJetOn D) {A : SourceChoices D}
    (hA : RealizedSourceChoices D A) {p q : Level} (C : protectedAppendsChoice D p q) :
    let J := activeRowRawJet A 0 0 (protectedProbeFactorsV3 D C.val.base q)
      (protectedProbeSubtractedV3 D C.val.base q)
    activeRowPrefactor D .protectedPair *
      (iteratedDerivWithin 2 (activePureRow D .protectedPair p q) unitInterval 0 / 2 -
        derivWithin (activeMixedRow D .protectedPair p q) unitInterval 0) =
      activeRowPrefactor D .protectedPair * ((J [0, 0] - J [0, 1] - J [1, 0]) / 2) := by
  have hval (x y : ℝ) : activeRowValue D .protectedPair p q x y =
      activeRowRawJet A x y (protectedProbeFactorsV3 D C.val.base q)
        (protectedProbeSubtractedV3 D C.val.base q) [] := by
    rw [activeRowValue, probeTest_protected D p q _ _ C.property.1]
    simp [protectedProbeFactorsV3, protectedProbeSubtractedV3, activeRowRawJet, sourceJet,
      RawTreeTest.value, protectedProbe, protectedClip]
    rfl
  have hf (X : RawTreeTest D) (hX : X ∈ protectedProbeFactorsV3 D C.val.base q) : 0 < X.arity := by
    rcases List.mem_singleton.mp hX with rfl
    exact Nat.zero_lt_succ _
  have hg (X : RawTreeTest D) (hX : X ∈ protectedProbeSubtractedV3 D C.val.base q) :
      0 < X.arity := by
    simp only [protectedProbeSubtractedV3, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl <;> exact Nat.zero_lt_succ _
  obtain ⟨hp, hm, ho⟩ := actualCornerDerivativesOfRawJets clock jets hA hf hg hval
  dsimp only
  rw [hp, hm, ← ho]
  ring

end
end SKSharp
