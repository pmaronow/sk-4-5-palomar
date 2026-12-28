module
public import WeakClock
public import ShortThermalPrefixUnit
public import ShortThermalCurrentLater
public import SitesInsideOrder

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

mutual
  theorem forward_sharedLevel_le {X : Type} (T : CompactTree X) (p : Level) (hT : T.forward p) (x y : X) :
      p ≤ T.sharedLevel x y := by
    cases T with
    | leaf A => exact p.property.2
    | fork q cs => exact hT.1.trans (forwardForest_level_le cs q hT.2 x y)
  theorem forwardForest_level_le {X : Type} (T : CompactForest X) (p : Level) (hT : T.forward p) (x y : X) :
      p ≤ CompactTree.sharedLevelForest x y p T := by
    cases T with
    | nil => exact le_rfl
    | cons U Us =>
      simp only [CompactTree.sharedLevelForest]
      split_ifs
      · exact forward_sharedLevel_le U p hT.1 x y
      · exact forwardForest_level_le Us p hT.2 x y
end

theorem clippedCharge_eq_of_forward (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (T : CompactTree FourNames) (hT : T.forward 0) : clippedSixNameThermalCharge D h ht T = sixNameThermalCharge D h ht T := by
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  have hR := Rearranged.restore_realize id 0 t q
  have hq : clockOrdered 0 t q := hT
  rw [clip_eq _ _ _ hq,mapClocks_id,realize_shapeOf] at hR
  unfold clippedSixNameThermalCharge sixNameThermalCharge
  rw [clippedPhysicalResponse_restore,hR]
  split_ifs
  · exact mul_zero _
  · rfl

theorem retainedGate_admissible {X : Type} {f : CompactTree X → ℝ} (hf : Sites.Admissible f)
    (p : Level) (x y : X) : Sites.Admissible (retainedSplitTest p x y f) := by
  constructor
  · intro t
    let _ : BorelSpace (clocks t) := clockBorel t
    simp only [retainedSplitTest,shareLeaf_realize]
    exact Measurable.ite ((MeasurableSet.const _).inter (measurableSet_eq_fun (continuous_sharedLevel x y t).measurable
      measurable_const)) (hf.meas t) measurable_const
  · obtain ⟨C,hC,hB⟩ := hf.bdd
    refine ⟨C,hC,fun T => ?_⟩
    unfold retainedSplitTest
    split_ifs
    · exact hB T
    · exact norm_zero.trans_le hC

theorem laterGate_admissible {X : Type} {f : CompactTree X → ℝ} (hf : Sites.Admissible f)
    (p : Level) (x y : X) : Sites.Admissible (laterSplitTest p x y (fun _ => 1) f) := by
  constructor
  · intro t
    let _ : BorelSpace (clocks t) := clockBorel t
    simp only [laterSplitTest,shareLeaf_realize,one_mul]
    have hlt : MeasurableSet {r : clocks t | p < (CompactShape.realize t r).sharedLevel x y} :=
      measurableSet_lt (f := fun _ : clocks t => p) (g := fun r => (CompactShape.realize t r).sharedLevel x y)
        measurable_const (continuous_sharedLevel x y t).measurable
    exact Measurable.ite ((MeasurableSet.const _).inter hlt) (hf.meas t) measurable_const
  · obtain ⟨C,hC,hB⟩ := hf.bdd
    refine ⟨C,hC,fun T => ?_⟩
    simp only [laterSplitTest,one_mul]
    split_ifs
    · exact hB T
    · exact norm_zero.trans_le hC

theorem admissible_run_add {X : Type} {F G : CompactTree X → ℝ} (hF : Sites.Admissible F) (hG : Sites.Admissible G)
    (s : ℝ) (ν : Measure Level) [IsFiniteMeasure ν] (p : Level) (xs : List X) (T : CompactTree X) :
    T.run (.ofFree s ν) p xs (fun U => F U+G U) = T.run (.ofFree s ν) p xs F + T.run (.ofFree s ν) p xs G := by
  have hN : Sites.Admissible (fun U => -G U) := by
    refine ⟨fun t => (hG.meas t).neg,?_⟩
    obtain ⟨C,hC,hB⟩ := hG.bdd
    exact ⟨C,hC,fun T => by simpa only [norm_neg] using hB T⟩
  have he := hF.run_sub hN s ν p xs T
  have hn := Sites.run_mul (.ofFree s ν) p xs T (-1) G
  simpa only [sub_neg_eq_add,neg_one_mul,show T.run (.ofFree s ν) p xs (fun U => -G U) =
    -T.run (.ofFree s ν) p xs G by simpa only [neg_one_mul] using hn] using he

theorem prefixUnit_run_split (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (νnoAtom : ∀ q, freeMeasure D {q} = 0) {p : Level} (hp : p < 1) :
    let w := CompactWeights.ofFree D.s (freeMeasure D)
    let A := prefixSixNameThermalCharge D h ht p (fun _ => 1)
    (observedFour p).run w p [4,5] A =
      (observedFour p).run w p [4,5] (retainedSplitTest p 4 5 A) + thermalLaterRaw D p := by
  intro w A
  let F := clippedSixNameThermalCharge D h ht
  let B := retainedSplitTest p 4 5 F
  let C := laterSplitTest p 4 5 (fun _ => 1) F
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hCharge (T : CompactForest FourNames) (hT : (CompactTree.fork p T).forward p) :
      A (.fork p T) = F (.fork p T) := by
    rw [show A (.fork p T) = sixNameThermalCharge D h ht (.fork p T) from prefixSixNameThermalCharge_one D h ht p T]
    exact (clippedCharge_eq_of_forward D h ht (.fork p T) ⟨p.property.1,hT.2⟩).symm
  have hSum : (observedFour p).run w p [4,5] A = (observedFour p).run w p [4,5] (fun U => B U+C U) := by
    apply Sites.interior_congr
    intro P hP _
    rw [hCharge P hP]
    let T := CompactTree.fork p P
    have hlev := forward_sharedLevel_le T p hP 4 5
    by_cases hsh : T.shareLeaf 4 5
    · change F T = B T+C T
      simp only [B,C,retainedSplitTest,laterSplitTest,hsh,not_true_eq_false,false_and,ite_false,add_zero]
      unfold F clippedSixNameThermalCharge
      rw [clippedPhysicalResponse_zero D ht T hsh,mul_zero]
    · change F T = B T+C T
      rcases hlev.eq_or_lt with hh | hh
      · simp [B,C,retainedSplitTest,laterSplitTest,hsh,hh]
      · simp [B,C,retainedSplitTest,laterSplitTest,hsh,hh,hh.ne']
  have hB : (observedFour p).run w p [4,5] B = (observedFour p).run w p [4,5] (retainedSplitTest p 4 5 A) := by
    apply Sites.interior_congr
    intro P hP _
    unfold B retainedSplitTest
    rw [hCharge P hP]
  rw [hSum,admissible_run_add (retainedGate_admissible (clippedSixNameThermalCharge_admissible D h ht) p 4 5)
    (laterGate_admissible (clippedSixNameThermalCharge_admissible D h ht) p 4 5),hB]
  exact congrArg ((observedFour p).run w p [4,5] (retainedSplitTest p 4 5 A) + ·)
    (run_current_later D h hN ht νnoAtom hp)

end
end SKSharp.Thermal
