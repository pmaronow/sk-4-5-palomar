module
public import KScalarLowerCutBirth

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree SKSharp.Scalar

variable {X : Type}

set_option maxHeartbeats 1200000 in
theorem CompactTree.run_pair_lower_sub_above (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m C : ℝ} (hw : w.Bounded b m) (hL : Measurable w.left) (hR : Measurable w.right)
    (T : CompactTree X) (x y : X) (hxy : x≠y) (hx : x∉T.labels) (hy : y∉T.labels)
    (a t : ClockLevel) (hat : a≤t) (hTo : T.orderedForks) (hTp : Sites.Before t T)
    (F : CompactTree X → ℝ) (hF : TreeTestMeasurable (fun _ : Unit => F)) (hC : ∀ V,‖F V‖≤C)
    (hLow : ∀ V : CompactTree X,V.sharedLevel x y≤t→F V=0)
    (hLeaf : ∀ V : CompactTree X,V.shareLeaf x y→F V=0) :
    T.run w a [x,y] F-T.run w t [x,y] F =
      ∫ r in Ioc a t,∫ z in Ioi t,F (fork₂ r T (scalarPairTree x y z)) ∂w.free ∂w.free := by
  let g (V : CompactTree X) := V.choose w y a F
  let g' (V : CompactTree X) := V.choose w y t F
  have hC₀ : 0≤C := (norm_nonneg _).trans (hC T)
  have hI (V : CompactTree X) (b : X) : Integrable (fun r => F (V.branchAt r b)) w.free :=
    (integrable_const C).mono' (measurable_branchAt_test hF b V).aestronglyMeasurable (.of_forall fun _ => hC _)
  have hSame : T.choose w x t g=T.choose w x t g' := by
    change T.run w t [x] g=T.run w t [x] g'
    apply T.run_congr_chronology_labels w t [x] hTo hTp
    intro U _ hb hUl
    have hyU : y∉U.labels := by
      rw [hUl]
      simp [hy,Ne.symm hxy]
    change U.choose w y a F=U.choose w y t F
    have hd := U.choose_lower_sub w y a t hat hb F (hI U y)
    have hz : (∫ r in Ioc a t,F (U.branchAt r y) ∂w.free)=0 := by
      refine (setIntegral_congr_fun measurableSet_Ioc (fun r hr => hLow _ ?_)).trans (by simp)
      rw [sharedLevel_branchAt_new_right r x y U hxy hyU]
      exact hr.2
    rw [hz,neg_zero] at hd
    exact sub_eq_zero.mp hd
  have hg : TreeTestMeasurable (fun _ : Unit => g) := hF.run_each w hL hR a [y]
  have hgI : Integrable (fun r => g (T.branchAt r x)) w.free := by
    let B := (1+b+m)*((T.size+2:ℕ):ℝ)^2*C
    refine (integrable_const B).mono' (measurable_branchAt_test hg x T).aestronglyMeasurable (.of_forall fun r => ?_)
    have h : (T.branchAt r x).size=T.size+2 := by
      simp [CompactTree.branchAt,CompactTree.twig,CompactTree.size,CompactForest.size]
      omega
    simpa only [g,B,h] using (T.branchAt r x).choose_bound w hw hC₀ y a F (fun V _ => hC V)
  change T.choose w x a g-T.choose w x t g'=_
  rw [←hSame,T.choose_lower_sub w x a t hat hTp g hgI,←integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  change -((T.branchAt r x).choose w y a F) = _
  rw [laterSecond_after_early_birth w T x y hxy hx hy a r t hr.2 F hF hC hLow hLeaf,neg_neg]

end
end SKSharp.Heat
