module
public import SX.Short.Statements.Readout

namespace SKSharp.Short.Proofs

open MeasureTheory Filter Set
open SKUpper SKSharp SKSharp.UpperFlank

private theorem finRange_one : List.finRange 1 = [0] := by rfl
private theorem finRange_two : List.finRange 2 = [0, 1] := by rfl
private theorem fin_last_one : (Fin.last 1 : Fin 2) = 1 := by rfl

public theorem ShortInitial : SKSharp.ShortInitialStatement := by
  intro s n x f
  have gv1 : ∀ (t : JointTimes 1) (m : ℕ) (c : Bool) (L : ℝ) (a : Level), t.1 0 = a →
      (shortGrowthViews x.D f.ht.1 t m 1 c false x.H x.W L).1 =
        fun w => shortGrowthSlot x.D x.H x.W c a
          (QuantitativePaper.overlap x.D.N (w (some 0, false)) (w (some 0, true)) -
            expectedSelfOverlap x.D a) := by
    intro t m c L a ha
    simp only [shortGrowthViews, finRange_one, List.foldl_cons, List.foldl_nil, ha]
    funext w
    simp
  have gv2 : ∀ (t : JointTimes 2) (m : ℕ) (c : Bool) (L : ℝ) (a b : Level),
      t.1 0 = a → t.1 1 = b →
      (shortGrowthViews x.D f.ht.1 t m 2 c false x.H x.W L).1 =
        fun w => shortGrowthSlot x.D x.H x.W c a
            (QuantitativePaper.overlap x.D.N (w (some 0, false)) (w (some 0, true)) -
              expectedSelfOverlap x.D a) *
          shortGrowthSlot x.D x.H x.W false b
            (QuantitativePaper.overlap x.D.N (w (some 1, false)) (w (some 1, true)) -
              expectedSelfOverlap x.D b) := by
    intro t m c L a b ha hb
    simp only [shortGrowthViews, finRange_two, List.foldl_cons, List.foldl_nil, ha, hb]
    funext w
    simp
  refine ⟨fun ζ j => ?_, fun π hπ => ⟨?_, ?_⟩⟩
  · funext z
    unfold ShortRun.value ShortFrame.meanValue
    congr 1
    refine Prod.ext ?_ ?_
    · dsimp only
      refine Prod.ext ?_ rfl
      funext i
      fin_cases i
      rfl
    · dsimp only
      funext y
      exact (congrFun (gv1 _ _ _ _ z rfl) y).trans rfl
  · funext z
    unfold ShortRun.value ShortCase.linear shortTieLinearValue
    congr 1
    refine Prod.ext ?_ ?_
    · dsimp only
      refine Prod.ext ?_ rfl
      funext i
      fin_cases i
      rfl
    · dsimp only
      funext y
      exact (congrFun (gv1 _ _ _ _ z.2 rfl) y).trans rfl
  · have hF : ∀ z : Level × Level, (x.pairRun π true false).value f [] z =
        f.T.slope 2 ((![z.2, z.2], z.2), shortTieMixed x.D x.H x.W z.2 z.2) := by
      intro z
      unfold ShortRun.value
      congr 1
      refine Prod.ext ?_ ?_
      · dsimp only
        refine Prod.ext ?_ rfl
        funext i
        fin_cases i <;> rfl
      · dsimp only
        funext y
        refine (congrFun (gv2 _ _ _ _ z.2 z.2 rfl rfl) y).trans ?_
        simp only [shortTieMixed, shortTieChild, shortTieClip, centeredPairClipAt, shortTieEarlier,
          Function.comp, Option.map_some, Fin.castSucc_zero, fin_last_one, ShortCase.pairRun,
          shortGrowthSlot, Bool.false_eq_true, ↓reduceIte]
        ring
    have hT : ∀ z : Level × Level, rankMark x.η 0 (pairRank x.η z) = z.1 →
        (x.pairRun π true true).value f [] z =
          f.T.slope 2 ((![z.2, z.1], z.1), shortTieMixed x.D x.H x.W z.2 z.1) := by
      intro z hz
      unfold ShortRun.value
      congr 1
      refine Prod.ext ?_ ?_
      · dsimp only
        refine Prod.ext ?_ hz
        funext i
        fin_cases i
        · rfl
        · exact hz
      · dsimp only
        funext y
        refine (congrFun (gv2 _ _ _ _ z.2 z.1 rfl hz) y).trans ?_
        simp only [shortTieMixed, shortTieChild, shortTieClip, centeredPairClipAt, shortTieEarlier,
          Function.comp, Option.map_some, Fin.castSucc_zero, fin_last_one, ShortCase.pairRun,
          shortGrowthSlot, Bool.false_eq_true, ↓reduceIte]
        ring
    filter_upwards [hπ.history.latest] with z hz
    simp only [Pi.sub_apply]
    rw [hF z, hT z hz]
    rfl

end SKSharp.Short.Proofs
