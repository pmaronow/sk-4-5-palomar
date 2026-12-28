module
public import SKUpper.Assemblies.III.RouteSingleForkNativeBoundary
public import SKUpper.Assemblies.III.RouteSingleForkClockOccupancy
import all SKUpper.Assemblies.III.RouteSingleForkClockCoefficient
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set
open scoped Classical ENNReal

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route
open Marked.NativeSchedule
open private clockCell_image_ordered from SKUpper.Assemblies.III.RouteSingleForkClockCoefficient

variable {D : Trial} {choices : SourceChoices D}
  (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)

def singleForkFinalScalarReadout (w v : ℝ × ℝ) (q : SingleForkExterior) : ℝ :=
  scalarSourceCumulant D (singleForkFinalSummand J (singleForkFinalFiberAt J w v q)) 0 1

def singleForkFinalPhysicalOnLevel (w v : ℝ × ℝ) (q : Level) : ℝ :=
  if hq : q ∈ physicalInterior then singleForkFinalPhysicalReadout J w v ⟨q,hq⟩ else 0

def singleForkFinalScalarOnLevel (w v : ℝ × ℝ) (q : Level) : ℝ :=
  if hq : q ∈ physicalInterior then singleForkFinalScalarReadout J w v ⟨q,hq⟩ else 0

theorem singleForkNativeJointVariation
    (g : AllGeometry choices) (nonempty : J.occupied.Nonempty)
    (x : Fin J.shapeKey.1.rankCount → ℝ) (y : Fin J.shapeKey.2.rankCount → ℝ)
    {price : ℝ} (nonnegative : 0 ≤ price)
    (drawn : let w := shapeParams J.shapeKey.1 x; let v := shapeParams J.shapeKey.2 y
      ∀ q ∈ singleForkScheduledClockCell J w v,
        singleForkDrawnV4 (singleForkFinalSummand J (singleForkFinalFiberAt J w v q)) = true)
    (bounds : let w := shapeParams J.shapeKey.1 x; let v := shapeParams J.shapeKey.2 y
      let S : Set Level := Subtype.val '' singleForkScheduledClockCell J w v
      (∀ q ∈ S, |singleForkFinalPhysicalOnLevel J w v q| ≤ price) ∧
      eVariationOn (singleForkFinalPhysicalOnLevel J w v) S ≤ ENNReal.ofReal price ∧
      (∀ q ∈ S, |singleForkFinalScalarOnLevel J w v q| ≤ 6) ∧
      eVariationOn (singleForkFinalScalarOnLevel J w v) S ≤ ENNReal.ofReal 78) :
    eVariationOn (fun q => singleForkScheduledFlatPayoff g J q (reservedRankAppendV4 _ _ (x,y))) univ ≤
      ENNReal.ofReal (32256 * |sourcePrefactor D false| * price) := by
  let w := shapeParams J.shapeKey.1 x
  let v := shapeParams J.shapeKey.2 y
  let S : Set Level := Subtype.val '' singleForkScheduledClockCell J w v
  let p := singleForkFinalPhysicalOnLevel J w v
  let s := singleForkFinalScalarOnLevel J w v
  let W := singleForkScheduledClockWeight g J w v
  let a := sourcePrefactor D false
  let f := fun q => singleForkScheduledFlatPayoff g J q (reservedRankAppendV4 _ _ (x,y))
  change (∀ q ∈ S, |p q| ≤ price) ∧ eVariationOn p S ≤ ENNReal.ofReal price ∧
    (∀ q ∈ S, |s q| ≤ 6) ∧ eVariationOn s S ≤ ENNReal.ofReal 78 at bounds
  obtain ⟨bp,vp,bs,vs⟩ := bounds
  have bPref (q : Level) (_ : q ∈ S) : ‖a‖ₑ ≤ ENNReal.ofReal |a| := by
    rw [Real.enorm_eq_ofReal_abs]
  have bPhys (q : Level) (hq : q ∈ S) : ‖p q‖ₑ ≤ ENNReal.ofReal price := by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (bp q hq)
  have vPref : eVariationOn (fun _ : Level => a) S = 0 := by simp [eVariationOn]
  have vp' : eVariationOn (fun q => a * p q) S ≤ ENNReal.ofReal (|a| * price) := by
    have h := eVariationOn_fun_mul_le (s := S) (f := fun _ : Level => a) (g := p) bPref bPhys
    simp only [vPref,mul_zero,add_zero] at h
    exact h.trans (by rw [ENNReal.ofReal_mul (abs_nonneg a)]; gcongr)
  have bp' (q : Level) (hq : q ∈ S) : |a * p q| ≤ |a| * price := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (bp q hq) (abs_nonneg a)
  let B := |a| * price
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg _) nonnegative
  obtain ⟨bProd,vProd⟩ := singleForkWeightedCell_variation (s := S)
    (by norm_num : (0 : ℝ) ≤ 6) (by norm_num : (0 : ℝ) ≤ 78) hB bp' vp' bs vs
  have B₁ : 0 ≤ 84 * B := by positivity
  have ampProd (q : Level) (hq : q ∈ S) : |s q * (a * p q)| ≤ 84 * B :=
    (bProd q hq).trans (mul_le_mul_of_nonneg_right (by norm_num) hB)
  have varProd : eVariationOn (fun q => s q * (a * p q)) S ≤ ENNReal.ofReal (84 * B) := by
    simpa only [show (6 : ℝ) + 78 = 84 by norm_num] using vProd
  obtain ⟨bW,vW⟩ := singleForkScheduledClockWeight_variation g J w v
  have hw := singleForkWeightedCell_variation (s := S)
    (by norm_num : (0 : ℝ) ≤ 64) (by norm_num : (0 : ℝ) ≤ 192) B₁ ampProd varProd
    (fun q _ => bW q) ((eVariationOn.mono W (subset_univ S)).trans vW)
  let paid := fun q => W q * (s q * (a * p q))
  have same : EqOn f paid S := by
    rintro _ ⟨q,hq,rfl⟩
    have hq' : q.val ∈ physicalInterior := q.property
    change singleForkScheduledFlatPayoff g J q.val (reservedRankAppendV4 _ _ (x,y)) =
      W q.val * (s q.val * (a * p q.val))
    rw [singleForkScheduledFlatPayoff_eq_finalReadout]
    unfold p s singleForkFinalReadout singleForkFinalScalarOnLevel singleForkFinalPhysicalOnLevel
    simp only [dite_eq_left hq',drawn q hq,ite_true,singleForkRawTestV4,
      singleForkFinalScalarReadout,singleForkFinalPhysicalReadout]
    change W q.val * (a * (_ * _)) = W q.val * (_ * (a * _))
    ring
  have amp : ∀ q ∈ S, |f q| ≤ 64 * (84 * B) := fun q hq => (same hq).symm ▸ hw.1 q hq
  have var : eVariationOn f S ≤ ENNReal.ofReal ((64 + 192) * (84 * B)) :=
    (eVariationOn.congr same).trans_le hw.2
  have hS := clockCell_image_ordered (singleForkScheduledClockCell_ordered g J nonempty w v)
  have hpay := (singleForkOrderedCell_indicator_variation hS f (by positivity)
    (by positivity) amp var).2
  have hz : S.indicator f = f := singleForkFlatPayoff_supported_on_clockCell g J x y
  rw [hz] at hpay
  convert hpay using 2
  dsimp [B,a]
  ring

end SKUpper.Route
