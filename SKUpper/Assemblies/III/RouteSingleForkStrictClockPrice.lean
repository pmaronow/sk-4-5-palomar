module
public import SKUpper.Assemblies.III.RouteSingleForkClockPartition
public import SKUpper.Assemblies.III.RouteSingleForkNativeRankPrices
import all SKUpper.Assemblies.III.RouteSingleForkClockCoefficient
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route
open Marked.NativeSchedule
open private clockCell_image_ordered from SKUpper.Assemblies.III.RouteSingleForkClockCoefficient

private theorem shapeCount_le_two (s : ReservedMoveShape) : s.rankCount ≤ 2 := by
  have addr (a : ReservedAddressShape) : a.rankCount ≤ 1 := by
    cases a <;> norm_num [ReservedAddressShape.rankCount]
  cases s with
  | oldPair => norm_num [ReservedMoveShape.rankCount]
  | oldFresh _ a | same a => exact (addr a).trans (by decide)
  | separate a b => exact Nat.add_le_add (addr a) (addr b)
  | branch a => exact Nat.add_le_add_right (addr a) 1

def SingleForkStrictClockPriceOn {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)
    (first second : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)) (C : ℝ) : Prop :=
  ∀ᵐ t ∂reservedRankLawV4 D (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount),
    let x := fun i : Fin J.shapeKey.1.rankCount => t (Fin.castAdd J.shapeKey.2.rankCount i)
    let y := fun j : Fin J.shapeKey.2.rankCount => t (Fin.natAdd J.shapeKey.1.rankCount j)
    let S : Set Level := Subtype.val '' singleForkScheduledClockCell J
      (shapeParams J.shapeKey.1 x) (shapeParams J.shapeKey.2 y)
    ∀ key : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → Ordering,
      (∀ i, key i ≠ .eq) →
      eVariationOn (fun q => singleForkScheduledFlatPayoff g J q t)
        (S ∩ rankClockCell (fun i => freeQuantile D (t i)) key) ≤
          ENNReal.ofReal (C * singleForkNamedRankPrice D first second t)

theorem singleForkNativePrice_of_strictClockPrice
    (endpoint : PhysicalSourceEndpointStatement) {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {choices : SourceChoices D} (g : AllGeometry choices)
    (J : Marked.NativeSchedule.RowIndex choices singleForkFamily) (occupied : J.occupied.Nonempty)
    {C : ℝ} (hC : 0 ≤ C)
    (strict : ∀ first second, singleForkNativeRankOrigins g J first second →
      SingleForkStrictClockPriceOn g J first second C) :
    SingleForkNativeRankPriceOn g J (81 * (C + 768 * |sourcePrefactor D false|)) := by
  rcases singleForkNativeFixedRankNames g J with zero | ⟨first,second,origins⟩
  · exact Or.inl zero
  refine Or.inr ⟨first,second,origins,?_⟩
  filter_upwards [strict first second origins] with t hprice
  let a := |sourcePrefactor D false|
  let P := singleForkNamedRankPrice D first second t
  let k := J.shapeKey.1.rankCount
  let l := J.shapeKey.2.rankCount
  let x := fun i : Fin k => t (Fin.castAdd l i)
  let y := fun j : Fin l => t (Fin.natAdd k j)
  let S : Set Level := Subtype.val '' singleForkScheduledClockCell J
    (shapeParams J.shapeKey.1 x) (shapeParams J.shapeKey.2 y)
  let f := fun q => singleForkScheduledFlatPayoff g J q t
  have nonneg : 0 ≤ P := singleForkNamedRankPrice_nonneg D first second t
  have amp (q : Level) : |f q| ≤ (384*a)*P :=
    singleForkNativeAmplitude endpoint domain hρ clock mass g J origins q t
  have append : reservedRankAppendV4 k l (x,y) = t := by
    rw [reservedRankAppendV4_apply]
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [x]
    · simp [y]
  have supported : S.indicator f = f := by
    have h := singleForkFlatPayoff_supported_on_clockCell g J x y
    rw [append] at h
    exact h
  have ord : S.OrdConnected := clockCell_image_ordered
    (singleForkScheduledClockCell_ordered g J occupied _ _)
  have var := variation_of_actualRankClockCells (fun i => freeQuantile D (t i)) ord f supported
    (show 0 ≤ (384*a)*P by positivity) (show 0 ≤ C*P by positivity) (fun q _ => amp q) hprice
  have n : k + l ≤ 4 := by
    dsimp [k,l]
    have h₁ := shapeCount_le_two J.shapeKey.1
    have h₂ := shapeCount_le_two J.shapeKey.2
    omega
  have card : Fintype.card (Fin (k+l) → Ordering) ≤ 81 := by
    rw [Fintype.card_fun,Fintype.card_fin]
    have hO : Fintype.card Ordering = 3 := by decide
    rw [hO]
    exact Nat.pow_le_pow_right (by norm_num) n
  have coef : 384*a ≤ 81 * (C + 768*a) := by
    have ha : 0 ≤ a := abs_nonneg _
    linarith
  refine ⟨fun q => (amp q).trans (mul_le_mul_of_nonneg_right coef nonneg),var.trans ?_⟩
  calc
    _ ≤ (81 : ℝ≥0∞) * ENNReal.ofReal (C*P + 2*((384*a)*P)) := by
      gcongr
      exact_mod_cast card
    _ = ENNReal.ofReal (81 * (C + 768*a) * P) := by
      have h81 : (81 : ℝ≥0∞) = ENNReal.ofReal (81 : ℝ) := by
        exact_mod_cast (ENNReal.ofReal_natCast 81).symm
      rw [h81,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 81)]
      congr 1
      ring

end SKUpper.Route
