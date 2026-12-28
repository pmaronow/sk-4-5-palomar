module
public import SKUpper.Route.Marked.ThirdNativeThreeColors
public import SKUpper.Route.Marked.ThirdNativeTriple
import all SKUpper.Route.BothFreshFingerprint
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
namespace SKUpper.Route.MarkedHeat.ThirdNative
open private SKUpper.Route.pairMeet_keep from SKUpper.Route.BothFreshFingerprint

def scalarSeed (D : Trial) {k : ℕ} : Option (Fin k × Fin k) → SourceTest D k
  | none => fun _ => 1
  | some p => fun σ => sourceProbeFeature D 0 (σ p.1) * sourceProbeFeature D 0 (σ p.2)

def afterThree {D : Trial} {k : ℕ} {H : HistoryTree k}
    (U : AddressedAppend H) (V : AddressedAppend U.after) (W : AddressedAppend V.after)
    (seed : Option (Fin k × Fin k)) (F : SourceTest D k) (c₁ c₂ c₃ : Fin 2) : SplitRawTreeTest D :=
  let X : SplitRawTreeTest D := ⟨k,H,scalarSeed D seed,F⟩
  ((X.insert U c₁ true).insert V c₂ true).insert W c₃ true

private def threeKeptPairs {k : ℕ} {H : HistoryTree k}
    (U : AddressedAppend H) (V : AddressedAppend U.after) (W : AddressedAppend V.after) :
    Fin 3 → Fin W.arity × Fin W.arity :=
  ![(W.keep.spin (V.keep.spin U.first),W.keep.spin (V.keep.spin U.second)),
    (W.keep.spin V.first,W.keep.spin V.second),(W.first,W.second)]

private def oldKeptPairs {k : ℕ} {H : HistoryTree k}
    (U : AddressedAppend H) (V : AddressedAppend U.after) (W : AddressedAppend V.after)
    (seed : Option (Fin k × Fin k)) (c : Fin 2) : List (Fin W.arity × Fin W.arity) :=
  if c = 0 then seed.toList.map (Prod.map (W.keep.spin ∘ V.keep.spin ∘ U.keep.spin)
    (W.keep.spin ∘ V.keep.spin ∘ U.keep.spin)) else []

private theorem scalarTest_afterThree (D : Trial) {k : ℕ} {H : HistoryTree k}
    (U : AddressedAppend H) (V : AddressedAppend U.after) (W : AddressedAppend V.after)
    (seed : Option (Fin k × Fin k)) (F : SourceTest D k) (c₁ c₂ c₃ : Fin 2) :
    let P := threeColorRoster (threeKeptPairs U V W) ![c₁,c₂,c₃] (oldKeptPairs U V W seed)
    (afterThree U V W seed F c₁ c₂ c₃).scalarTest = fun σ =>
      pairBitProduct (P 0) (fun i => σ i (probeSite D 0)) *
        pairBitProduct (P 1) (fun i => σ i (probeSite D 1)) := by
  intro P
  funext σ
  cases seed <;> fin_cases c₁ <;> fin_cases c₂ <;> fin_cases c₃ <;>
    simp [P,afterThree,SplitRawTreeTest.insert,insertedTest,sourcePairTest,scalarSeed,
      sourceProbeFeature,pairBitProduct,threeColorRoster,oldKeptPairs,threeKeptPairs,Function.comp_def] <;> first | rfl | (ring <;> simp)

theorem threeInserts_low_or_threeChildren {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (endpoint : PhysicalSourceEndpointStatement) {k : ℕ} {H : HistoryTree k}
    (U : AddressedAppend H) (V : AddressedAppend U.after) (W : AddressedAppend V.after)
    (seed : Option (Fin k × Fin k)) (F : SourceTest D k) (c₁ c₂ c₃ : Fin 2) {R : ℝ}
    (hR : 0 ≤ R) (hF : ∀ σ, |F σ| ≤ R) (z : Level)
    (h₁ : pairMeet U.after.original (U.first,U.second) = z)
    (h₂ : pairMeet V.after.original (V.first,V.second) = z)
    (h₃ : pairMeet W.after.original (W.first,W.second) = z)
    (high : ∀ p ∈ seed.toList, z < pairMeet H.original p) :
    |(afterThree U V W seed F c₁ c₂ c₃).value 1| ≤
        (cutCost D 8 * (varianceMap D z : ℝ)) * (R * momentPower D z .overlap 3) ∨
      ThreeChildrenAt W.after.original.level W.after.original.tree z := by
  let occ := threeKeptPairs U V W
  let hi := oldKeptPairs U V W seed
  let colors : Fin 3 → Fin 2 := ![c₁,c₂,c₃]
  have hd (i : Fin 3) : (occ i).1 ≠ (occ i).2 := by
    fin_cases i
    · exact W.keep.spin_injective.ne (V.keep.spin_injective.ne U.distinct)
    · exact W.keep.spin_injective.ne V.distinct
    · exact W.distinct
  have hl (i : Fin 3) : pairMeet W.after.original (occ i) = z := by
    fin_cases i
    · exact (SKUpper.Route.pairMeet_keep W _ _).trans ((SKUpper.Route.pairMeet_keep V _ _).trans h₁)
    · exact (SKUpper.Route.pairMeet_keep W _ _).trans h₂
    · exact h₃
  have hh (c : Fin 2) (p : Fin W.arity × Fin W.arity) (hp : p ∈ hi c) :
      z < pairMeet W.after.original p := by
    simp only [hi,oldKeptPairs] at hp
    split at hp
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      exact (high e he).trans_eq ((SKUpper.Route.pairMeet_keep W _ _).trans
        ((SKUpper.Route.pairMeet_keep V _ _).trans (SKUpper.Route.pairMeet_keep U _ _))).symm
    · simp at hp
  have hs (c : Fin 2) : (threeColorRoster occ colors hi c).length ≤ 4 := by
    have hb : (hi c).length ≤ 1 := by cases seed <;> simp [hi,oldKeptPairs] <;> split <;> simp
    unfold threeColorRoster
    rw [List.length_append,List.length_map]
    have hl := List.length_filter_le (fun i => decide (colors i = c)) ([0,1,2] : List (Fin 3))
    simp only [List.length_cons,List.length_nil] at hl
    omega
  rcases threeColors_or_threeChildren dom clock mass W.after occ colors hi z hd hl hh hs with h | h
  · left
    let X := afterThree U V W seed F c₁ c₂ c₃
    change |X.value 1| ≤ _
    have sc : |originalTestValue D (sourceFace 0 0) X.history.original X.scalarTest| ≤
        cutCost D 8 * (varianceMap D z : ℝ) := by
      rw [show X.scalarTest = _ from scalarTest_afterThree D U V W seed F c₁ c₂ c₃]
      exact h
    have hr := threeInserts_bound dom endpoint U V W F hR hF
    dsimp only at hr
    rw [h₁,h₂,h₃] at hr
    have hm : 0 ≤ momentPower D z .overlap 3 := MeasureTheory.integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _)
    have hpow (a : ℝ) (ha : 0 ≤ a) : a ^ (1/3:ℝ) * (a ^ (1/3:ℝ) * a ^ (1/3:ℝ)) = a := by
      rw [← pow_three,← Real.rpow_natCast,← Real.rpow_mul ha]
      norm_num
    rw [hpow _ hm] at hr
    rw [SplitRawTreeTest.value,abs_mul]
    exact mul_le_mul sc hr (abs_nonneg _) ((abs_nonneg _).trans sc)
  · exact Or.inr h

end SKUpper.Route.MarkedHeat.ThirdNative
