module
public import WeakClock
public import ShortThermalUnweightedStemCharge
public import ShortThermalRetainedRun
public import ShortThermalRetainedCollapse
public import KEarlierReassembly

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

theorem stemAttached_section (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p q : Level) (r m d c b k : FourNames) :
    SectionBounded (fun U => guardedThermalCharge D h ht (CompactTree.branchAt p k (Spine.attached q r m d c b U))) := by
  let f := guardedThermalCharge D h ht
  let A : CompactShape FourNames := .leaf (r ::ₘ 0)
  let B : CompactForestShape FourNames := .cons (.leaf (d ::ₘ 0)) (.cons (.leaf (c ::ₘ 0)) (.cons (.leaf (b ::ₘ 0)) .nil))
  let T := CompactShape.fork (.cons (TreeTests.birthShape A m) B)
  let η (u : Level) : clocks T := (q,TreeTests.birthClocks A m () u,(),(),(),())
  have hm : Measurable η := measurable_const.prodMk ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  let P := TreeTests.birthShape T k
  let τ (u : Level) : clocks P := TreeTests.birthClocks T k (η u) p
  have hτ : Measurable τ := measurable_const.prodMk (hm.prodMk measurable_const)
  have ht' : Measurable (fun u : Level => f (CompactShape.realize P (τ u))) :=
    ((guardedThermalCharge_admissible D h ht).meas P).comp hτ
  obtain ⟨B,hB,hfb⟩ := (guardedThermalCharge_admissible D h ht).bdd
  exact ⟨ht',B,fun U => hfb _⟩

theorem choose_stem_active_read (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p q : Level} (hpq : p ≤ q) :
    (observedFour q).choose (.ofFree D.s (freeMeasure D)) 5 q
      (fun U => guardedThermalCharge D h ht (CompactTree.branchAt p 4 U)) =
        -thermalEarlierPair D (thermalBeta D) p q := by
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let ν := (freeMeasure D).restrict (Ioi q)
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (freeMeasure D))
  let F := guardedThermalCharge D h ht
  let G (T : CompactTree FourNames) := F (CompactTree.branchAt p 4 T)
  let z (i : Fin 4) : FourNames := Fin.castLE (by decide : 4≤6) i
  have hG : Rearranged.Stable G := fun _ _ hin => guardedThermalCharge_stable D h ht (hin.branch p 4)
  have hzero (L M : CompactForest FourNames) : G (Spine.unhit q (z 0) (z 3) L M) = 0 :=
    guardedThermalCharge_unhit D h ht q L M (Spine.lb .hole 4 p)
  change (Spine.star z q).choose w 5 q G = _
  rw [Spine.choose_ends w 5 q z hG hzero]
  have htail : Ioc q (1:Level) = Ioi q := Set.ext fun k => ⟨And.left,fun hk => ⟨hk,k.property.2⟩⟩
  rw [htail]
  change signedArm ν (fun U => F (CompactTree.branchAt p 4 (Spine.attached q 0 5 3 2 1 U))) +
    signedArm ν (fun U => F (CompactTree.branchAt p 4 (Spine.attached q 3 5 0 2 1 U))) = _
  rw [← signedArm_add_section ν (stemAttached_section D h ht p q 0 5 3 2 1 4)
    (stemAttached_section D h ht p q 3 5 0 2 1 4)]
  rw [signedArm_tail_congr D q _ _ (earlierStem_activeSum D h ht hpq)]
  exact neg_eq_iff_eq_neg.mp (earlierSignedArm_read D h hN ht hpq)

theorem choose_stem_swap (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p q : Level) :
    (observedFour q).choose (.ofFree D.s (freeMeasure D)) 4 q
      (fun U => guardedThermalCharge D h ht (CompactTree.branchAt p 5 U)) =
    (observedFour q).choose (.ofFree D.s (freeMeasure D)) 5 q
      (fun U => guardedThermalCharge D h ht (CompactTree.branchAt p 4 U)) := by
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let F := guardedThermalCharge D h ht
  have he := CompactTree.choose_rename endExchange w 4 q (observedFour q)
    (fun U => F (CompactTree.branchAt p 4 U))
  change (observedFour q).choose w 5 q (fun U => F (CompactTree.branchAt p 4 U)) =
    (observedFour q).choose w 4 q (fun U => F (CompactTree.branchAt p 4 (U.rename endExchange))) at he
  have he' (U : CompactTree FourNames) : F (CompactTree.branchAt p 4 (U.rename endExchange)) = F (CompactTree.branchAt p 5 U) := by
    change guardedThermalCharge D h ht ((CompactTree.branchAt p 5 U).rename endExchange) = _
    exact guardedThermalCharge_endExchange D h ht _
  simp_rw [he'] at he
  exact he.symm

theorem choose_stem_fubini (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (q : Level) (x y : FourNames) :
    (observedFour q).choose (.ofFree D.s (freeMeasure D)) x q
      (fun U => -(∫ p in Ioo 0 q, guardedThermalCharge D h ht (CompactTree.branchAt p y U) ∂freeMeasure D)) =
        -(∫ p in Ioo 0 q, (observedFour q).choose (.ofFree D.s (freeMeasure D)) x q
          (fun U => guardedThermalCharge D h ht (CompactTree.branchAt p y U)) ∂freeMeasure D) := by
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let ν := (freeMeasure D).restrict (Ioo 0 q)
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (freeMeasure D))
  let F := guardedThermalCharge D h ht
  let G (p : Level) (T : CompactTree FourNames) := F (CompactTree.branchAt p y T)
  have hm : TreeTestMeasurable G := branchFamily_measurable (guardedThermalCharge_ready D h ht).meas y
  obtain ⟨C,hC,hb⟩ := (guardedThermalCharge_admissible D h ht).bdd
  change (observedFour q).choose w x q (fun U => -(∫ p, G p U ∂ν)) = _
  have hNeg := CompactTree.choose_mulConst w x q (observedFour q) (-1) (fun U => ∫ p, G p U ∂ν)
  rw [show (observedFour q).choose w x q (fun U => -(∫ p, G p U ∂ν)) =
      -((observedFour q).choose w x q (fun U => ∫ p, G p U ∂ν)) by simpa only [neg_one_mul] using hNeg]
  have hw := CompactWeights.ofFree_bounded D.s (freeMeasure D)
  rw [CompactTree.choose_integral ν w hw hC (CompactWeights.ofFree_left_measurable D.s (freeMeasure D))
    (CompactWeights.ofFree_right_measurable D.s (freeMeasure D)) x q (observedFour q) G hm (fun _ _ => hb _)]

theorem run_unweighted_stem_read (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (νnoAtom : ∀ p, freeMeasure D {p} = 0) (q : Level) :
    let w := CompactWeights.ofFree D.s (freeMeasure D)
    let F := guardedThermalCharge D h ht
    (observedFour q).run w 0 [4,5] F =
      (observedFour q).run w q [4,5] F +
        2*(∫ p in Ioo 0 q, thermalEarlierPair D (thermalBeta D) p q ∂freeMeasure D) := by
  intro w F
  rw [run_unweighted_split D h ht νnoAtom q,choose_stem_fubini D h ht q 4 5]
  simp_rw [choose_stem_swap D h ht _ q]
  have he : (∫ p in Ioo (0:Level) q, (observedFour q).choose w 5 q
      (fun U => F (CompactTree.branchAt p 4 U)) ∂freeMeasure D) =
        -(∫ p in Ioo (0:Level) q, thermalEarlierPair D (thermalBeta D) p q ∂freeMeasure D) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioo (fun p hp => choose_stem_active_read D h hN ht hp.2.le)
  rw [he]
  ring

end
end SKSharp.Thermal
