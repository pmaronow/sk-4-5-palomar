module
public import HeatCompact

@[expose] public section

open MeasureTheory Set Multiset
open SKSharp.Heat

namespace SKSharp.Thermal
noncomputable section

variable {X : Type}

def twoMarks (x y : X) : CompactTree X := .leaf (x ::ₘ y ::ₘ 0)

def oldThenNew (old x y : X) (q : ClockLevel) : CompactTree X :=
  CompactTree.branchAt q y (twoMarks x old)

def newThenOld (old x y : X) (q : ClockLevel) : CompactTree X :=
  .fork q (.cons (twoMarks y old) (.cons (CompactTree.twig x) .nil))

def laterOnOld (old x y : X) (q u : ClockLevel) : CompactTree X :=
  .fork q (.cons (CompactTree.branchAt u y (CompactTree.twig old))
    (.cons (CompactTree.twig x) .nil))

def laterOnNew (old x y : X) (q u : ClockLevel) : CompactTree X :=
  .fork q (.cons (CompactTree.twig old)
    (.cons (CompactTree.branchAt u y (CompactTree.twig x)) .nil))

def newAtRetainedSplit (old x y : X) (q : ClockLevel) : CompactTree X :=
  .fork q (.cons (CompactTree.twig y)
    (.cons (CompactTree.twig old) (.cons (CompactTree.twig x) .nil)))

def earlierOnOld (old x y : X) (q u : ClockLevel) : CompactTree X :=
  CompactTree.branchAt u y (CompactTree.branchAt q x (CompactTree.twig old))

set_option maxHeartbeats 650000 in

theorem twoChoices_oneBranch (w : CompactWeights) (p : ClockLevel) (old x y : X)
    (f : CompactTree X → ℝ) (hzero : ∀ t, t.shareLeaf x y → f t = 0) :
    CompactTree.run w p [x,y] (CompactTree.twig old) f =
      -(∫ q in Ioc p 1, f (oldThenNew old x y q) ∂w.free) -
      ∫ q in Ioc p 1,
        f (newThenOld old x y q) -
          (∫ u in Ioc q 1, f (laterOnOld old x y q u) ∂w.free) -
          (∫ u in Ioc q 1, f (laterOnNew old x y q u) ∂w.free) +
          (w.left q-2*w.right q)*f (newAtRetainedSplit old x y q) -
          ∫ u in Ioo p q, f (earlierOnOld old x y q u) ∂w.free ∂w.free := by
  have h0 : f (.leaf (y ::ₘ x ::ₘ old ::ₘ 0)) = 0 :=
    hzero _ (by simp [CompactTree.shareLeaf])
  have h1 (q : ClockLevel) :
      f (.fork q (.cons (CompactTree.twig old) (.cons (twoMarks y x) .nil))) = 0 :=
    hzero _ (by simp [CompactTree.shareLeaf, CompactTree.shareLeafForest, twoMarks])
  simp only [CompactTree.run, CompactTree.choose, CompactTree.chooseChildren, CompactTree.twig,
    CompactTree.branchAt, CompactForest.length, Nat.cast_succ, Nat.cast_zero, zero_add,
    h0, zero_sub, add_zero, oldThenNew, newThenOld, laterOnOld, laterOnNew, newAtRetainedSplit,
    earlierOnOld, twoMarks]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  have hz : f (.fork q (.cons (.leaf (old ::ₘ 0)) (.cons (.leaf (y ::ₘ x ::ₘ 0)) .nil))) = 0 :=
    h1 q
  rw [hz]
  ring

theorem timeTriangle_swap {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    {f : ClockLevel → ClockLevel → ℝ}
    (hI : Integrable ({z : ClockLevel × ClockLevel | z.1 < z.2}.indicator
      (fun z => f z.1 z.2)) (ν.prod ν)) :
    (∫ q, (∫ p in Iio q, f p q ∂ν) ∂ν) =
      ∫ p, (∫ q in Ioi p, f p q ∂ν) ∂ν := by
  classical
  let F := {z : ClockLevel × ClockLevel | z.1 < z.2}.indicator (fun z => f z.1 z.2)
  calc
    _ = ∫ q, ∫ p, F (p,q) ∂ν ∂ν := by
      apply integral_congr_ae
      filter_upwards with q
      rw [← integral_indicator measurableSet_Iio]
      rfl
    _ = ∫ p, ∫ q, F (p,q) ∂ν ∂ν :=
      (integral_integral_swap (μ := ν) (ν := ν) (f := fun p q => F (p,q)) hI).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with p
      rw [← integral_indicator measurableSet_Ioi]
      rfl

theorem oldBirthOrder_swap {ν : Measure ClockLevel} [IsFiniteMeasure ν] (p : ClockLevel)
    {f : ClockLevel → ClockLevel → ℝ}
    (hI : Integrable ({z : ClockLevel × ClockLevel | z.1 < z.2}.indicator (fun z => f z.1 z.2))
      ((ν.restrict (Ioc p 1)).prod (ν.restrict (Ioc p 1)))) :
    (∫ q in Ioc p 1, ∫ u in Ioo p q, f u q ∂ν ∂ν) =
      ∫ q in Ioc p 1, ∫ u in Ioc q 1, f q u ∂ν ∂ν := by
  let J := ν.restrict (Ioc p 1)
  have hIio (q : ClockLevel) : J.restrict (Iio q) = ν.restrict (Ioo p q) := by
    rw [Measure.restrict_restrict measurableSet_Iio]
    congr 1
    ext u
    constructor
    · rintro ⟨hu,hpq⟩
      exact ⟨hpq.1,hu⟩
    · intro hu
      exact ⟨hu.2,hu.1,u.property.2⟩
  have hIoi (q : ClockLevel) (hq : q ∈ Ioc p 1) : J.restrict (Ioi q) = ν.restrict (Ioc q 1) := by
    rw [Measure.restrict_restrict measurableSet_Ioi]
    congr 1
    ext u
    constructor
    · rintro ⟨hu,hpq⟩
      exact ⟨hu,hpq.2⟩
    · intro hu
      exact ⟨hu.1,hq.1.trans hu.1,hu.2⟩
  calc
    _ = ∫ q, ∫ u in Iio q, f u q ∂J ∂J := by simp_rw [hIio]; rfl
    _ = ∫ q, ∫ u in Ioi q, f q u ∂J ∂J := timeTriangle_swap hI
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro q hq
      change (∫ u, f q u ∂J.restrict (Ioi q)) = ∫ u, f q u ∂ν.restrict (Ioc q 1)
      rw [hIoi q hq]

theorem twoChoices_oneBranch_grouped (w : CompactWeights) [IsFiniteMeasure w.free]
    (p : ClockLevel) (old x y : X) (f : CompactTree X → ℝ)
    (hzero : ∀ t, t.shareLeaf x y → f t = 0)
    (hOld : ∀ q ∈ Ioc p 1, f (newThenOld old x y q) = f (oldThenNew old x y q))
    (hSwap : ∀ q u, p < u → u < q → f (earlierOnOld old x y q u) = f (laterOnOld old x y u q))
    (hOldInt : IntegrableOn (fun q => f (newThenOld old x y q)) (Ioc p 1) w.free)
    (hLaterInt : IntegrableOn (fun q => ∫ u in Ioc q 1, f (laterOnOld old x y q u) ∂w.free)
      (Ioc p 1) w.free)
    (hEarlyInt : IntegrableOn (fun q => ∫ u in Ioo p q, f (earlierOnOld old x y q u) ∂w.free)
      (Ioc p 1) w.free)
    (hTwigInt : IntegrableOn (fun q => ∫ u in Ioc q 1, f (laterOnNew old x y q u) ∂w.free)
      (Ioc p 1) w.free)
    (hSplitInt : IntegrableOn (fun q => (w.left q-2*w.right q)*f (newAtRetainedSplit old x y q))
      (Ioc p 1) w.free)
    (hJoint : Integrable ({z : ClockLevel × ClockLevel | z.1 < z.2}.indicator
      (fun z => f (laterOnOld old x y z.1 z.2)))
        ((w.free.restrict (Ioc p 1)).prod (w.free.restrict (Ioc p 1)))) :
    CompactTree.run w p [x,y] (CompactTree.twig old) f =
      -2*(∫ q in Ioc p 1, f (oldThenNew old x y q) ∂w.free) +
      2*(∫ q in Ioc p 1, ∫ u in Ioc q 1, f (laterOnOld old x y q u) ∂w.free ∂w.free) +
      (∫ q in Ioc p 1, ∫ u in Ioc q 1, f (laterOnNew old x y q u) ∂w.free ∂w.free) +
      ∫ q in Ioc p 1, (2*w.right q-w.left q)*f (newAtRetainedSplit old x y q) ∂w.free := by
  have hE :
      (∫ q in Ioc p 1, ∫ u in Ioo p q, f (earlierOnOld old x y q u) ∂w.free ∂w.free) =
        ∫ q in Ioc p 1, ∫ u in Ioc q 1, f (laterOnOld old x y q u) ∂w.free ∂w.free := by
    refine (setIntegral_congr_fun measurableSet_Ioc (fun q _ => ?_)).trans (oldBirthOrder_swap p hJoint)
    exact setIntegral_congr_fun measurableSet_Ioo (fun u hu => hSwap q u hu.1 hu.2)
  have hO :
      (∫ q in Ioc p 1, f (newThenOld old x y q) ∂w.free) =
        ∫ q in Ioc p 1, f (oldThenNew old x y q) ∂w.free :=
    setIntegral_congr_fun measurableSet_Ioc hOld
  have hS :
      (∫ q in Ioc p 1, (2*w.right q-w.left q)*f (newAtRetainedSplit old x y q) ∂w.free) =
        -(∫ q in Ioc p 1, (w.left q-2*w.right q)*f (newAtRetainedSplit old x y q) ∂w.free) := by
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall fun _ => by ring)
  let O := fun q => f (newThenOld old x y q)
  let A := fun q => ∫ u in Ioc q 1, f (laterOnOld old x y q u) ∂w.free
  let T := fun q => ∫ u in Ioc q 1, f (laterOnNew old x y q u) ∂w.free
  let S := fun q => (w.left q-2*w.right q)*f (newAtRetainedSplit old x y q)
  let E := fun q => ∫ u in Ioo p q, f (earlierOnOld old x y q u) ∂w.free
  let J := w.free.restrict (Ioc p 1)
  have hOA : Integrable (fun q => O q-A q) J := hOldInt.sub hLaterInt
  have hOAT : Integrable (fun q => O q-A q-T q) J := hOA.sub hTwigInt
  have hOATS : Integrable (fun q => O q-A q-T q+S q) J := hOAT.add hSplitInt
  have he :
      (∫ q, O q-A q-T q+S q-E q ∂J) =
        (∫ q, O q ∂J) - (∫ q, A q ∂J) - (∫ q, T q ∂J) + (∫ q, S q ∂J) - ∫ q, E q ∂J := by
    rw [integral_sub hOATS hEarlyInt, integral_add hOAT hSplitInt,
      integral_sub hOA hTwigInt, integral_sub hOldInt hLaterInt]
  rw [twoChoices_oneBranch w p old x y f hzero]
  change -(∫ q in Ioc p 1, f (oldThenNew old x y q) ∂w.free) -
      (∫ q, O q-A q-T q+S q-E q ∂J) = _
  rw [he]
  dsimp only [O,A,T,S,E,J]
  rw [hS,hE,hO]
  ring

end
end SKSharp.Thermal
