module
public import WeakClock
public import ShortThermalRankOne
public import ShortThermalWarpNames
public import SitesResponse

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape MarkedNames SKSharp.Scalar SKSharp.Cavity
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

def thermalRestDifference {n : ℕ} (z : Fin 4 → Configuration n) : ℝ :=
  overlap n (z 0) (z 2)-overlap n (z 3) (z 2)

def sixNameScalarCovariance (D : Trial) (h : WeakClock D) (T : CompactTree FourNames)
    (a b x y : FourNames) : ℝ :=
  scalarThermalCovariance (thermalBeta D) (thermalBeta_pos D h) (imageProfile D) D.s
    (Rearranged.restore (varianceMap D) 0 T) a b x y

def sixNameThermalCharge (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (T : CompactTree FourNames) : ℝ :=
  if T.shareLeaf 4 5 then 0 else
    sixNameScalarCovariance D h T 0 1 4 5 * physicalNamedResponse D ht (T.sharedLevel 4 5) T

theorem scalarCharge_eq_restore (D : Trial) (h : WeakClock D) (i : ℕ)
    (T : CompactTree ThermalMark) :
    scalarCharge D h i T =
      scalarThermalCovariance (thermalBeta D) (thermalBeta_pos D h) (imageProfile D) D.s
        (Rearranged.restore (varianceMap D) 0 T) (.inl 0) (.inl 1) (mark i false) (mark i true) := by
  dsimp only [scalarCharge]
  rw [← Rearranged.restore_realize,realize_shapeOf]

theorem scalarCharge_sixNames (D : Trial) (h : WeakClock D) (i : ℕ)
    (T : CompactTree FourNames) (hn : T.labels.Nodup) :
    scalarCharge D h i (T.rename (thermalHeatName i)) = sixNameScalarCovariance D h T 0 1 4 5 := by
  rw [scalarCharge_eq_restore,CompactTree.restore_rename]
  have he := scalarThermalCovariance_renameTree (thermalBeta D) (thermalBeta_pos D h) (imageProfile D) D.s
    (Rearranged.restore (varianceMap D) 0 T) (thermalHeatName i) (thermalHeatName_injective i)
    (by rwa [CompactTree.restore_labels]) 0 1 4 5
  exact he

theorem physicalCharge_sixNames (D : Trial) (ht : 0 < D.ρ) (i : ℕ)
    (T : CompactTree FourNames) (hn : T.labels.Nodup) :
    let U := T.rename (thermalHeatName i)
    U.namedEval (trialCompleted D ht) D.profile.val D.s
      (fun z => (overlap D.N (z (mark i false)) (z (mark i true)) -
        expectedSelfOverlap D (U.sharedLevel (mark i false) (mark i true))) *
        thermalRestDifference (fun o => z (.inl o))) =
      physicalNamedResponse D ht (T.sharedLevel 4 5) T := by
  intro U
  have he : U.sharedLevel (mark i false) (mark i true) = T.sharedLevel 4 5 :=
    CompactTree.sharedLevel_rename (thermalHeatName i) (thermalHeatName_injective i) T 4 5
  rw [he]
  exact CompactTree.namedEval_rename_on_range _ _ _ T (thermalHeatName i)
    (thermalHeatName_injective i) hn (thermalSpinTest (expectedSelfOverlap D (T.sharedLevel 4 5)))

set_option maxHeartbeats 700000 in
theorem restoredFirstOrder_sixNames (D : Trial) {n : ℕ} (hn : 0 < n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (h : WeakClock D) (w : CompactWeights)
    (i : ℕ) (p : Level) :
    let Q := CompactRow.ofTrial D hn hρ h
    CompactTree.run w 0 (tags (marks (O := Fin 4)) {i}) (actualFourFork i p)
      (fun U => if U.shareLeaf (mark i false) (mark i true) then 0 else
        Cavity.cumulant (fun b A => Q.m D.profile.val observedScalarPair b A U) {i} *
          U.namedEval (trialCompleted D hρ.1) D.profile.val D.s
            (fun z => (overlap D.N (z (mark i false)) (z (mark i true)) -
              expectedSelfOverlap D (U.sharedLevel (mark i false) (mark i true))) *
              thermalRestDifference (fun o => z (.inl o)))) =
      CompactTree.run w 0 [4,5] (observedFour p) (sixNameThermalCharge D h hρ.1) := by
  intro Q
  rw [thermal_run_rankOne]
  apply CompactTree.run_labels
  intro T hT
  have hn' : T.labels.Nodup := by
    rw [hT]
    change (4 ::ₘ 5 ::ₘ (0:FourNames) ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 0).Nodup
    simp [Multiset.nodup_cons]
  have hNamed : (T.rename (thermalHeatName i)).labels = thermalTags i := by
    rw [CompactTree.rename_labels,hT,Multiset.map_add,← CompactTree.rename_labels,← thermalTags_eq i p,
      Multiset.map_coe]
    have hnames : [4,5].map (thermalHeatName i) = tags (marks (O := Fin 4)) ({i}:Labels) := by
      simp [tags,marks,thermalHeatName]
    rw [hnames]
    rfl
  have hshare := CompactTree.shareLeaf_rename (thermalHeatName i) (thermalHeatName_injective i) T 4 5
  change (T.rename (thermalHeatName i)).shareLeaf (mark i false) (mark i true) ↔ T.shareLeaf 4 5 at hshare
  simp only [sixNameThermalCharge,hshare]
  split_ifs
  · rfl
  · rw [scalarCharge_eq_cumulant D hn hN hρ h i _ hNamed,scalarCharge_sixNames D h i T hn',
      physicalCharge_sixNames D hρ.1 i T hn']

theorem actualThermalLinearResponse_sixNames (D : Trial) {n : ℕ} (hn : 0 < n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (h : WeakClock D) (i : ℕ) (p : Level) :
    Sites.linearResponse D hρ.1 (CompactRow.ofTrial D hn hρ h) thermalRestDifference observedScalarPair
      (actualFourFork i p) i =
      CompactTree.run (.ofFree D.s (freeMeasure D)) 0 [4,5] (observedFour p) (sixNameThermalCharge D h hρ.1) := by
  simpa only [Sites.linearResponse,Sites.scalarFactor,Sites.response,Sites.atPair,Sites.old,tags,marks,
    Finset.toList_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
    restoredFirstOrder_sixNames D hn hN hρ h (.ofFree D.s (freeMeasure D)) i p

end
end SKSharp.Thermal
