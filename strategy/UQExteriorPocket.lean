module
public import HeatCubicWindowIgnore
public import UQScalarAssignments
public import KCompactTrialClock

@[expose] public section

open Set Filter MeasureTheory Multiset SKUpper Paper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar
open scoped Classical

namespace SKSharp.UpperFlank
noncomputable section

theorem exterior_twig_run_price {X : Type} (q : ClockLevel) (old x y : X)
    (ν : Measure ClockLevel) [IsFiniteMeasure ν] (hν : ∀ z, ν {z} = 0)
    (s : ℝ) (hs : 0 ≤ s) (hm : s+ν.real univ ≤ 1)
    (J : Set ClockLevel) (hJ : MeasurableSet J)
    (F : CompactTree X → ℝ) (hF : TreeTestMeasurable (fun _ : Unit => F))
    {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hCold : ∀ T, |F T| ≤ B)
    (hGood : ∀ T, T.windowForks J = 0 → |F T| ≤ G) :
    |(CompactTree.twig old).run (.ofFree s ν) q [x,y] F| ≤
      20000*B*ν.real J+10000*G := by
  let w := CompactWeights.ofFree s ν
  let T := CompactTree.twig old
  let E (U : CompactTree X) := if U.windowForks J = 0 then F U else 0
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  have hwL : Measurable w.left := CompactWeights.ofFree_left_measurable s ν
  have hwR : Measurable w.right := CompactWeights.ofFree_right_measurable s ν
  have hw : ∀ z, w.right z ∈ Icc (0:ℝ) 1 := CompactWeights.ofFree_cdf_range s ν hs hm
  have he : w.left = w.right := CompactWeights.ofFree_cdf_eq s ν hν
  have hfree : w.free.real univ ≤ 1 := by change ν.real univ ≤ 1; linarith
  have hwB := CompactTree.bounded_one w he hfree hw
  have hEM : TreeTestMeasurable (fun _ : Unit => E) := by
    intro S
    exact (hF S).ite (measurable_snd (measurable_window_empty J hJ S)) measurable_const
  have hE (U : CompactTree X) : |E U| ≤ G := by
    by_cases h : U.windowForks J = 0
    · simpa only [E,h,ite_true] using hGood U h
    · simpa only [E,h,ite_false,abs_zero] using hG
  have hDiff :
      (fun U => F U-E U) = (fun U => if U.windowForks J = 0 then 0 else F U) := by
    funext U
    by_cases h : U.windowForks J = 0 <;> simp [E,h]
  have hT : T.orderedForks := trivial
  have hTo : T.occupied := by simp [T,CompactTree.twig,CompactTree.occupied]
  have hSz : T.size+2*([x,y] : List X).length ≤ 5 := by
    simp [T,CompactTree.twig,CompactTree.size]
  have hDis : ∀ z∈T.forkNodes,z∉J := by simp [T,CompactTree.twig,CompactTree.forkNodes]
  have h₂ := CompactTree.run_abs_window_paid w he hfree hw q [x,y] T hT hTo 5 hSz
    J hJ hDis (fun _ => 0) (fun _ => le_rfl) (integrable_const _) hB F
    (fun U => by simpa only [CompactTree.forkPotential,Finset.sum_const_zero,add_zero] using hCold U)
  have h₁ := CompactTree.run_abs_forkPotential w he hfree hw q [x,y] T hT hTo 5 hSz
    (fun _ => 0) (fun _ => le_rfl) (integrable_const _) hG E
    (fun U => by simpa only [CompactTree.forkPotential,Finset.sum_const_zero,add_zero] using hE U)
  have hlin := T.run_static_sub w (B := G) hwB hB hwL hwR q [x,y] F E hF hEM
    (fun U => by simpa only [Real.norm_eq_abs] using hCold U)
    (fun U => by simpa only [Real.norm_eq_abs] using hE U)
  rw [hDiff] at hlin
  have h₂' : |T.run w q [x,y] F-T.run w q [x,y] E| ≤ 20000*B*ν.real J := by
    rw [← hlin]
    simp only [List.length_cons,List.length_nil,Nat.cast_ofNat,integral_zero,mul_zero,add_zero,
      CompactTree.forkPotential,Finset.sum_const_zero] at h₂
    change _ ≤ _ at h₂
    exact h₂.trans_eq (by change (4*5^2)^2*(B*(2*ν.real J)) = 20000*B*ν.real J; ring)
  have h₁' : |T.run w q [x,y] E| ≤ 10000*G := by
    norm_num [CompactTree.forkPotential] at h₁
    exact h₁
  have hSum := (abs_add_le (T.run w q [x,y] F-T.run w q [x,y] E) (T.run w q [x,y] E)).trans
    (add_le_add h₂' h₁')
  simpa only [sub_add_cancel] using hSum

theorem actual_exterior_twig_two_choices {X : Type} (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (q : Level) (keep : X → Bool) (old x y : X)
    (hOld : keep old = false) (hx : keep x = true) (hy : keep y = true) (z : ℝ) :
    (CompactTree.twig old).run (.ofFree D.s (freeMeasure D)) q [x,y]
      (fun U => maskedScalarTree D.β (imageProfile D) (varianceMap D q) keep
        (U.retimeClocks (varianceMap D)) z) ∈ Icc 0 (cdf D q) := by
  let f (U : CompactTree X) :=
    maskedScalarTree D.β (imageProfile D) (varianceMap D q) keep U z
  change (CompactTree.twig old).run (.ofFree D.s (freeMeasure D)) q [x,y]
    (fun U => f (U.retimeClocks (varianceMap D))) ∈ _
  rw [trial_signed_run_retime D clock mass q [x,y] (.twig old) trivial
    (by simp [Sites.Before,CompactTree.twig]) f]
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have h := exteriorTwig_two_choices_between D.β D.positiveBeta.ne' (imageProfile D) D.s hs
    mass.2.1 (varianceMap D q) keep old x y hOld hx hy z
  change _ ∈ Icc 0 (cdf D q)
  rw [← (mass.1 q).1]
  exact h

end
end SKSharp.UpperFlank
