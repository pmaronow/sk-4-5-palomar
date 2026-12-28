module
public import SKUpper.Assemblies.III.RouteSingleForkStrictFactorPrice
import all SKUpper.Assemblies.III.SingleForkRawParityV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal

namespace SKUpper.Route
open Marked.NativeSchedule
open private sourcePrefactor_bound from SKUpper.Assemblies.III.SingleForkRawParityV4

theorem singleForkNativePrice_of_payingStrictFactors
    (endpoint : PhysicalSourceEndpointStatement) {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {choices : SourceChoices D} (g : AllGeometry choices)
    (J : Marked.NativeSchedule.RowIndex choices singleForkFamily) (occupied : J.occupied.Nonempty)
    (factors : ∀ i j, singleForkNativeRankOrigins g J i j →
      ∀ (x : Fin J.shapeKey.1.rankCount → ℝ) (y : Fin J.shapeKey.2.rankCount → ℝ)
        (a : SingleForkExterior),
      let t := reservedRankAppendV4 _ _ (x,y)
      singleForkScheduledFlatPayoff g J a.val t ≠ 0 → (∀ k, a.val ≠ freeQuantile D (t k)) →
      let w := shapeParams J.shapeKey.1 x; let v := shapeParams J.shapeKey.2 y
      let S : Set Level := Subtype.val '' singleForkScheduledClockCell J w v
      let P := singleForkNamedRankPrice D i j t
      (∀ q ∈ S, |singleForkFinalPhysicalOnLevel J w v q| ≤ P) ∧
        eVariationOn (singleForkFinalPhysicalOnLevel J w v) S ≤ ENNReal.ofReal P ∧
        (∀ q ∈ S, |singleForkFinalScalarOnLevel J w v q| ≤ 6) ∧
        eVariationOn (singleForkFinalScalarOnLevel J w v) S ≤ ENNReal.ofReal 78) :
    SingleForkNativeRankPriceOn g J (81 * (21504 * (D.β^4 / 8) + 768 * |sourcePrefactor D false|)) := by
  apply singleForkNativePrice_of_strictClockPrice endpoint domain hρ clock mass g J occupied
    (by positivity : 0 ≤ 21504 * (D.β^4 / 8))
  intro first second origins
  apply Filter.Eventually.of_forall
  intro t
  let n := J.shapeKey.1.rankCount
  let m := J.shapeKey.2.rankCount
  let x := fun i : Fin n => t (Fin.castAdd m i)
  let y := fun j : Fin m => t (Fin.natAdd n j)
  let w := shapeParams J.shapeKey.1 x
  let v := shapeParams J.shapeKey.2 y
  let S : Set Level := Subtype.val '' singleForkScheduledClockCell J w v
  let P := singleForkNamedRankPrice D first second t
  have hP := singleForkNamedRankPrice_nonneg D first second t
  have hxy : reservedRankAppendV4 n m (x,y) = t := by
    rw [reservedRankAppendV4_apply]
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [x]
    · simp [y]
  change ∀ key : Fin (n+m) → Ordering, (∀ i, key i ≠ .eq) →
    eVariationOn (fun q => singleForkScheduledFlatPayoff g J q t)
      (S ∩ rankClockCell (fun i => freeQuantile D (t i)) key) ≤
        ENNReal.ofReal (21504 * (D.β^4 / 8) * P)
  intro key hk
  let T := S ∩ rankClockCell (fun i => freeQuantile D (t i)) key
  let f := fun q => singleForkScheduledFlatPayoff g J q t
  change eVariationOn f T ≤ ENNReal.ofReal (21504 * (D.β^4 / 8) * P)
  by_cases live : ∃ q ∈ T, f q ≠ 0
  · obtain ⟨q,hq,hpay⟩ := live
    have hpay' : singleForkScheduledFlatPayoff g J q (reservedRankAppendV4 n m (x,y)) ≠ 0 := by
      rw [hxy]
      exact hpay
    have hInt : T ⊆ physicalInterior := by rintro _ ⟨⟨z,_,rfl⟩,_⟩; exact z.property
    let a : SingleForkExterior := ⟨q,hInt hq⟩
    have hs : ∀ i, a.val ≠ freeQuantile D (reservedRankAppendV4 n m (x,y) i) := by
      rw [hxy]
      exact rankClockCell_avoid _ hk hq.2
    have fb := factors first second origins x y a hpay' hs
    dsimp only at fb
    rw [hxy] at fb
    obtain ⟨bP,vP,bS,vS⟩ := fb
    have h := singleForkStrictFactorPrice g J x y T hInt hP
      ⟨fun q hq => bP q hq.1,(eVariationOn.mono _ inter_subset_left).trans vP,
        fun q hq => bS q hq.1,(eVariationOn.mono _ inter_subset_left).trans vS⟩
    rw [hxy] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sourcePrefactor_bound D) (by norm_num)) hP
  · have zero (q) (hq : q ∈ T) : f q = 0 := by
      by_contra hs
      exact live ⟨q,hq,hs⟩
    rw [(eVariationOn.eq_zero_iff _).2 (fun q hq r hr => by rw [zero q hq,zero r hr,edist_self])]
    positivity

end SKUpper.Route
