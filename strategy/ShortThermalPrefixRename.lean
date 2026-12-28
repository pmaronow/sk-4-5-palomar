module
public import WeakClock
public import ShortThermalPrefixStar
public import ShortThermalPrefixCongr
public import ShortThermalOppositeArm
public import HeatFarGeometry

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

theorem prefixPhysicalNamedResponse_rename (D : Trial) (ht : 0 < D.ρ) (p q : Level)
    (H : NativeMarkedSample D → ℝ) (T : CompactTree FourNames) (hn : T.labels.Nodup)
    (e : FourNames ≃ FourNames) (a : ℝ)
    (he : ∀ z : FourNames → Configuration D.N, thermalSpinTest (expectedSelfOverlap D q) (fun j => z (e.symm j)) =
      a * thermalSpinTest (expectedSelfOverlap D q) z) :
    prefixPhysicalNamedResponse D ht p q H (T.rename e) =
      a * prefixPhysicalNamedResponse D ht p q H T := by
  cases T with
  | leaf A => simp [prefixPhysicalNamedResponse, CompactTree.rename]
  | fork v T =>
    let _ : DecidableEq FourNames := Classical.decEq _
    let s := (forestShapeOf T).1
    let r := (forestShapeOf T).2
    have hT : realizeForest s r = T := realize_forestShapeOf T
    have hT' : realizeForest (renameForest e s) (renameForestClocks e s r) =
        T.rename e := by rw [realizeForest_rename,hT]
    have hcount (i) : (shapeLabels (.fork s)).count i ≤ 1 := by
      change (forestShapeLabels s).count i ≤ 1
      rw [← labels_realizeForest s r,hT]
      exact Multiset.nodup_iff_count_le_one.mp hn i
    rw [CompactTree.rename,prefixPhysicalNamedResponse,prefixPhysicalNamedResponse,← hT',
      prefixForestPhysicalResponse_realize,← hT,prefixForestPhysicalResponse_realize,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    dsimp only
    rw [mul_left_comm]
    apply congrArg (H ω * ·)
    rw [← integral_const_mul]
    let z := trialState D ht p ω
    rw [← forestKernel_rename,Kernel.map_apply _ (renameForestOutcome e s).measurable]
    let _ := forestOutcomeSingleton (S := Configuration D.N) (renameForest e s)
    have hm : Measurable (fun σ : ForestOutcome (Configuration D.N) (renameForest e s) =>
        thermalSpinTest (expectedSelfOverlap D q) (readName (.fork (renameForest e s)) σ)) :=
      measurable_of_finite _
    rw [integral_map (renameForestOutcome e s).measurable.aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have hnames : readName (.fork (renameForest e s))
        ((renameForestOutcome (S := Configuration D.N) e s) σ) =
        fun j => readName (.fork s) σ (e.symm j) := by
      funext j
      have h := readName_rename e e.injective (e.symm j) (.fork s) σ (hcount _)
      rwa [Equiv.apply_symm_apply] at h
    change thermalSpinTest (expectedSelfOverlap D q)
      (readName (.fork (renameForest e s)) ((renameForestOutcome (S := Configuration D.N) e s) σ)) =
        a * thermalSpinTest (expectedSelfOverlap D q) (readName (.fork s) σ)
    rw [hnames,he]

theorem prefixPhysicalNamedResponse_endExchange (D : Trial) (ht : 0 < D.ρ) (p q : Level)
    (H : NativeMarkedSample D → ℝ) (T : CompactTree FourNames) (hn : T.labels.Nodup) :
    prefixPhysicalNamedResponse D ht p q H (T.rename endExchange) =
      prefixPhysicalNamedResponse D ht p q H T := by
  simpa only [one_mul] using prefixPhysicalNamedResponse_rename D ht p q H T hn endExchange 1
    (fun z => by simpa only [one_mul] using thermalSpinTest_endExchange (expectedSelfOverlap D q) z)

theorem prefixPhysicalNamedResponse_activeExchange (D : Trial) (ht : 0 < D.ρ) (p q : Level)
    (H : NativeMarkedSample D → ℝ) (T : CompactTree FourNames) (hn : T.labels.Nodup) :
    prefixPhysicalNamedResponse D ht p q H (T.rename activeExchange) =
      -prefixPhysicalNamedResponse D ht p q H T := by
  simpa only [neg_one_mul] using prefixPhysicalNamedResponse_rename D ht p q H T hn activeExchange (-1)
    (fun z => by simpa only [neg_one_mul] using thermalSpinTest_activeExchange (expectedSelfOverlap D q) z)

theorem prefixPhysicalNamedResponse_zero_unhit (D : Trial) (ht : 0 < D.ρ) (p q : Level)
    (H : NativeMarkedSample D → ℝ) (T : CompactForest FourNames)
    (hn : (CompactTree.forestLabels T).Nodup) (e : Rearranged (.fork p T) ((CompactTree.fork p T).rename activeExchange)) :
    prefixPhysicalNamedResponse D ht p q H (.fork p T) = 0 := by
  have he := prefixPhysicalNamedResponse_rearranged D ht p q H e hn
  change prefixPhysicalNamedResponse D ht p q H (.fork p T) =
    prefixPhysicalNamedResponse D ht p q H ((CompactTree.fork p T).rename activeExchange) at he
  rw [prefixPhysicalNamedResponse_activeExchange D ht p q H (.fork p T) hn] at he
  linarith only [he]

theorem prefixSixNameThermalCharge_rearranged (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (H : NativeMarkedSample D → ℝ) {T U : CompactForest FourNames}
    (e : Rearranged (.fork p T) (.fork p U)) (hn : (CompactTree.forestLabels T).Nodup) :
    prefixSixNameThermalCharge D h ht p H (.fork p T) = prefixSixNameThermalCharge D h ht p H (.fork p U) := by
  unfold prefixSixNameThermalCharge
  rw [e.share,e.level _ _ hn,sixNameScalarCovariance_rearranged D h e hn]
  split_ifs
  · rfl
  · rw [prefixPhysicalNamedResponse_rearranged D ht p _ H e hn]

theorem prefixSixNameThermalCharge_endExchange (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (H : NativeMarkedSample D → ℝ) (T : CompactTree FourNames) (hn : T.labels.Nodup) :
    prefixSixNameThermalCharge D h ht p H (T.rename endExchange) = prefixSixNameThermalCharge D h ht p H T := by
  have hShare := CompactTree.shareLeaf_rename endExchange endExchange.injective T 5 4
  have hLevel := CompactTree.sharedLevel_rename endExchange endExchange.injective T 5 4
  have hScalar := sixNameScalarCovariance_renamed D h T endExchange hn 0 1 5 4
  change (T.rename endExchange).shareLeaf 4 5 ↔ T.shareLeaf 5 4 at hShare
  change (T.rename endExchange).sharedLevel 4 5 = T.sharedLevel 5 4 at hLevel
  change sixNameScalarCovariance D h (T.rename endExchange) 0 1 4 5 = sixNameScalarCovariance D h T 0 1 5 4 at hScalar
  unfold prefixSixNameThermalCharge
  rw [hShare,CompactTree.shareLeaf_comm 5 4 T,hLevel,CompactTree.sharedLevel_comm 5 4 T,hScalar,
    sixNameScalarCovariance_swap_endpoints,prefixPhysicalNamedResponse_endExchange D ht _ _ H T hn]

end
end SKSharp.Thermal
