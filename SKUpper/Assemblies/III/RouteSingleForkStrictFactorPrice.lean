module
public import SKUpper.Assemblies.III.RouteSingleForkNativeJointVariation
public import SKUpper.Assemblies.III.RouteSingleForkStrictClockPrice
import all SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set
open scoped Classical ENNReal

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route
open Marked.NativeSchedule
open private drawn_on_template from SKUpper.Assemblies.III.RouteSingleForkScheduledReadout

variable {D : Trial} {choices : SourceChoices D}
  (g : AllGeometry choices) (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)

theorem singleForkFinalDrawn_const (w v : ℝ × ℝ) (a b : SingleForkExterior) :
    singleForkDrawnV4 (singleForkFinalSummand J (singleForkFinalFiberAt J w v a)) =
      singleForkDrawnV4 (singleForkFinalSummand J (singleForkFinalFiberAt J w v b)) :=
  (drawn_on_template J _).trans (drawn_on_template J _).symm

theorem singleForkStrictFactorPrice
    (x : Fin J.shapeKey.1.rankCount → ℝ) (y : Fin J.shapeKey.2.rankCount → ℝ)
    (T : Set Level) (hT : T ⊆ physicalInterior) {P : ℝ} (hP : 0 ≤ P)
    (bounds : let w := shapeParams J.shapeKey.1 x; let v := shapeParams J.shapeKey.2 y
      (∀ q ∈ T, |singleForkFinalPhysicalOnLevel J w v q| ≤ P) ∧
      eVariationOn (singleForkFinalPhysicalOnLevel J w v) T ≤ ENNReal.ofReal P ∧
      (∀ q ∈ T, |singleForkFinalScalarOnLevel J w v q| ≤ 6) ∧
      eVariationOn (singleForkFinalScalarOnLevel J w v) T ≤ ENNReal.ofReal 78) :
    eVariationOn (fun q => singleForkScheduledFlatPayoff g J q (reservedRankAppendV4 _ _ (x,y))) T ≤
      ENNReal.ofReal (21504 * |sourcePrefactor D false| * P) := by
  let w := shapeParams J.shapeKey.1 x
  let v := shapeParams J.shapeKey.2 y
  let p := singleForkFinalPhysicalOnLevel J w v
  let s := singleForkFinalScalarOnLevel J w v
  let W := singleForkScheduledClockWeight g J w v
  let a := sourcePrefactor D false
  let f := fun q => singleForkScheduledFlatPayoff g J q (reservedRankAppendV4 _ _ (x,y))
  by_cases nonzero : ∃ q ∈ T, f q ≠ 0
  · obtain ⟨q,hq,hn⟩ := nonzero
    have hqI : q ∈ physicalInterior := hT hq
    have draw (t : Level) (ht : t ∈ T) : singleForkDrawnV4 (singleForkFinalSummand J
        (singleForkFinalFiberAt J w v ⟨t,hT ht⟩)) = true := by
      rw [singleForkFinalDrawn_const J w v ⟨t,hT ht⟩ ⟨q,hqI⟩]
      by_contra h
      apply hn
      change singleForkScheduledFlatPayoff g J q (reservedRankAppendV4 _ _ (x,y)) = 0
      rw [singleForkScheduledFlatPayoff_eq_finalReadout, singleForkFinalReadout,dite_eq_left hqI]
      simp only [w,v] at h
      simp [h]
    obtain ⟨bp,vp,bs,vs⟩ := bounds
    have bPref (t : Level) (_ : t ∈ T) : ‖a‖ₑ ≤ ENNReal.ofReal |a| := by
      rw [Real.enorm_eq_ofReal_abs]
    have bPhys (t : Level) (ht : t ∈ T) : ‖p t‖ₑ ≤ ENNReal.ofReal P := by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (bp t ht)
    have vPref : eVariationOn (fun _ : Level => a) T = 0 := by simp [eVariationOn]
    have scaledV : eVariationOn (fun q => a * p q) T ≤ ENNReal.ofReal (|a| * P) := by
      have hh := eVariationOn_fun_mul_le (s := T) (f := fun _ : Level => a) (g := p) bPref bPhys
      simp only [vPref,mul_zero,add_zero] at hh
      exact hh.trans (by rw [ENNReal.ofReal_mul (abs_nonneg a)]; gcongr)
    have scaledA (t : Level) (ht : t ∈ T) : |a * p t| ≤ |a| * P := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (bp t ht) (abs_nonneg a)
    let B := |a| * P
    have hB : 0 ≤ B := mul_nonneg (abs_nonneg _) hP
    obtain ⟨bProd,vProd⟩ := singleForkWeightedCell_variation (s := T)
      (by norm_num : (0 : ℝ) ≤ 6) (by norm_num : (0 : ℝ) ≤ 78) hB scaledA scaledV bs vs
    have bp' (t : Level) (ht : t ∈ T) : |s t * (a*p t)| ≤ 84*B :=
      (bProd t ht).trans (mul_le_mul_of_nonneg_right (by norm_num) hB)
    have vp' : eVariationOn (fun q => s q * (a*p q)) T ≤ ENNReal.ofReal (84*B) := by
      simpa only [show (6 : ℝ)+78 = 84 by norm_num] using vProd
    obtain ⟨bw,vw⟩ := singleForkScheduledClockWeight_variation g J w v
    have hvar := (singleForkWeightedCell_variation (s := T)
      (by norm_num : (0 : ℝ) ≤ 64) (by norm_num : (0 : ℝ) ≤ 192)
      (show 0 ≤ 84*B by positivity) bp' vp' (fun t _ => bw t)
      ((eVariationOn.mono W (subset_univ T)).trans vw)).2
    have same : EqOn f (fun t => W t * (s t * (a*p t))) T := by
      intro t ht
      have hi := hT ht
      change singleForkScheduledFlatPayoff g J t (reservedRankAppendV4 _ _ (x,y)) =
        W t * (s t * (a*p t))
      rw [singleForkScheduledFlatPayoff_eq_finalReadout]
      have drawn := draw t ht
      dsimp only [w,v] at drawn
      unfold p s singleForkFinalReadout singleForkFinalScalarOnLevel singleForkFinalPhysicalOnLevel
      simp only [dite_eq_left hi,drawn,ite_true,singleForkRawTestV4,
        singleForkFinalScalarReadout,singleForkFinalPhysicalReadout]
      change W t * (a * (_ * _)) = W t * (_ * (a * _))
      ring
    refine (eVariationOn.congr same).trans_le (hvar.trans_eq ?_)
    congr 1
    dsimp only [B,a]
    ring
  · have zero (q : Level) (hq : q ∈ T) : f q = 0 := by
      by_contra h
      exact nonzero ⟨q,hq,h⟩
    have hzero : eVariationOn f T = 0 := (eVariationOn.eq_zero_iff _).2 fun q hq r hr => by
      rw [zero q hq,zero r hr,edist_self]
    change eVariationOn f T ≤ _
    rw [hzero]
    positivity

end SKUpper.Route
