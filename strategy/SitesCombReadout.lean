module
public import SitesCombExpansion
public import KSpineRetainedLocality
public import KBinaryOffEntrance
public import HeatPairTrialMarginal

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup FourPapersCommon SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section
open CompactShape CompactRow MarkedNames Cavity SKSharp.Thermal SKSharp.Scalar

variable {n : ℕ} {O : Type} [Fintype O]

omit [Fintype O] in
theorem chart_pair_geometry (a b : Name O) (hab : a≠b) (S : Spine (Name O)) (p : Level)
    (hNo : S.omitsOutside b) :
    ¬(S.pairChart a b p).shareLeaf a b ∧ (S.pairChart a b p).sharedLevel a b=p := by
  let T := scalarPairTree a b p
  have ha : a∈T.labels := by simp [T,scalarPairTree_labels]
  have hb : b∈T.labels := by simp [T,scalarPairTree_labels]
  obtain ⟨hS,hL⟩ := scalarPairTree_pair_geometry p a b hab
  exact ⟨fun h => hS ((S.shareLeaf_plug T a b hNo).mp h), (S.sharedLevel_plug T a b ha hb hNo).trans hL⟩

set_option maxHeartbeats 1800000 in
theorem comb_scalar_base (D : Trial) (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ∈Ioo (0:ℝ) 1) (clock : WeakClock D)
    (a b : O) (hab : a≠b) (T : CompactTree (Name O))
    (ho : T.orderedForks) (hNames : T.labels=(emptyNames O).val)
    (noshare : ¬T.shareLeaf (.inl a) (.inl b)) {p : Level}
    (hLevel : T.sharedLevel (.inl a) (.inl b)=p) :
    let Q := ofTrial D hn hρ clock
    scalarFactor Q D.profile.val (pair a b) ∅ T = imageGamma D (varianceMap D p) := by
  intro Q
  let φ := varianceMap D
  let V := T.retimeClocks φ
  have hβ : Real.sqrt (scalarSpeed D) ≠ 0 := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  obtain ⟨_,hφ,_,hφ₁⟩ := trialVarianceClock_properties D clock
  have hMask : siteMask a b true ∅ = keepPair (Sum.inl a) (Sum.inl b) := by
    funext z
    simp only [siteMask,siteMarkMask_empty,Bool.true_and,Bool.or_false]
  have hVNames : V.labels=(emptyNames O).val := by rw [CompactTree.retime_labels,hNames]
  have ha : (Sum.inl a : Name O) ∈ V.labels := by rw [hVNames]; exact active_original ∅ a
  have hb : (Sum.inl b : Name O) ∈ V.labels := by rw [hVNames]; exact active_original ∅ b
  have hNo : ¬V.shareLeaf (.inl a) (.inl b) := by simpa only [V,CompactTree.retime_shareLeaf] using noshare
  have hLvl : V.sharedLevel (.inl a) (.inl b)=φ p := by
    rw [show V=T.retimeClocks φ from rfl,CompactTree.retime_sharedLevel φ hφ₁,hLevel]
  unfold scalarFactor
  rw [cumulant_empty,m_pair_selected Q D.profile.val a b hab true (Finset.empty_subset (∅:Labels)) T
    (forward 0 T (Deletion.from_strict ho)) hNames,hMask]
  have hQφ : Q.levelClock=φ := ofTrial_levelClock D hn hρ clock
  have hQd : Q.scalarRate=scalarSpeed D := ofTrial_scalarRate D hn hN hρ clock
  rw [hQφ,hQd]
  change maskedScalarTree (Real.sqrt (scalarSpeed D)) (imageProfile D) 0
    (keepPair (.inl a) (.inl b)) V 0 = _
  rw [maskedScalarTree_pair_gamma _ hβ _ V (T.ordered_retime hφ ho)
    (hVNames.symm ▸ (emptyNames O).nodup) (Sum.inl_injective.ne hab) ha hb hNo,hLvl]
  rfl

end
end SKSharp.Heat.Sites
