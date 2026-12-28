module
public import WeakClock
public import SitesListRestore

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree ChoiceChart MarkedNames Cavity SKSharp.Heat.CompactRow

variable (D : Trial) {n : ℕ} {O : Type} [Fintype O]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in

theorem inserted_singleton_choice (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0) {T U V : CompactTree (Name O)}
    (hT : T.labels=(active (O := O) ∅).val) (ho : T.orderedForks)
    {a b : O} (hab : a≠b) (hO : ¬T.shareLeaf (Sum.inl a) (Sum.inl b))
    {t : Level} {ι : Type*} {E : ι → Level} (i₀ : ι) (ht : T.sharedLevel (Sum.inl a) (Sum.inl b)=t) (hLevels : ∀ p ∈ T.forkNodes, p∈range E)
    (he : E i₀=t) (hE : ∀ j, E j ∈ freeSupport D) {z s : Option Level}
    (hZ : fits (freeSupport D) z) (hS : fits (freeSupport D) s)
    {i : ℕ} (h₁ : ChoiceResult (mark i false) 0 T z U) (h₂ : ChoiceResult (mark i true) 0 U s V)
    {w : ℝ} (hw : 0<w) (m : ℕ) {P J : ℝ} (hP : replicaMoment D t w (2*m)≤P)
    (hJ : ∀ j, replicaMoment D (E j) 1 8≤J) :
    let Q := ofTrial D hn hρ clock
    ∃ j, Q.powerMoment D.profile.val (localOldRestPower Q t w m a b) {i} (singlePower i 4) V ≤
      restMultiplier D m*(pairPrice D hρ.1 t (E j) w m P J z s+weightRestError D w m P) := by
  let Q := ofTrial D hn hρ clock
  let A : Name O := .inl a
  let B : Name O := .inl b
  let X : Name O := mark i false
  let Y : Name O := mark i true
  let _ : DecidableEq (Name O) := fun a b => Classical.propDecidable (a=b)
  have hD : 2≤D.N := by rw [hN]; omega
  have hPT : 0≤P := (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _).trans hP
  by_cases hSv : V.shareLeaf X Y
  · refine ⟨i₀,?_⟩
    change Q.powerMoment D.profile.val _ {i} _ V ≤ _
    rw [singleCharge_shared_zero Q D.profile.val _ V i hSv]
    exact mul_nonneg (by positivity) (add_nonneg (pairPrice_nonneg D hD hρ.1 t (E i₀) w m P J z s)
      (weightRestError_nonneg D hw m hPT))
  have hdt : T.labels.Nodup := hT ▸ (active ∅).nodup
  obtain ⟨hdu,hvl⟩ := ChoiceResult.empty_to_singleLabels hT h₁ h₂
  have hdv : V.labels.Nodup := hvl ▸ (active {i}).nodup
  have hAt : A∈T.labels := hT ▸ active_original ∅ a
  have hBt : B∈T.labels := hT ▸ active_original ∅ b
  have hAu : A∈U.labels := by rw [h₁.labels]; exact Multiset.mem_cons_of_mem hAt
  have hBu : B∈U.labels := by rw [h₁.labels]; exact Multiset.mem_cons_of_mem hBt
  have hAxy : A≠X ∧ A≠Y := ⟨Sum.inl_ne_inr,Sum.inl_ne_inr⟩
  have hBxy : B≠X ∧ B≠Y := ⟨Sum.inl_ne_inr,Sum.inl_ne_inr⟩
  have H₁ := h₁.retained_pair Q D.profile.val D.profile.property hν ho hdt hdu hAxy.1 hBxy.1 hAt hBt
  have H₂ := h₂.retained_pair Q D.profile.val D.profile.property hν h₁.ordered hdu hdv hAxy.2 hBxy.2 hAu hBu
  have hAB : A≠B := fun h => hab (Sum.inl.inj h)
  have hXY : X≠Y := mark_distinct i
  let M : Finset (Name O) := {X,Y,A,B}
  have hMA : A∈M := by simp [M]
  have hMB : B∈M := by simp [M]
  have hMX : X∈M := by simp [M]
  have hMY : Y∈M := by simp [M]
  have hU₁ (v : Name O) (hv : v∈M) : v∈V.labels := by
    rw [hvl]
    simp only [M,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact (active_mark {i} i false).mpr (Finset.mem_singleton_self _)
    · exact (active_mark {i} i true).mpr (Finset.mem_singleton_self _)
    · exact active_original {i} _
    · exact active_original {i} _
  have hM (v : Name O) (hv : v∈M) : V.labels.count v=1 := Multiset.count_eq_one_of_mem hdv (hU₁ _ hv)
  obtain ⟨T₄,h4,h4M,h4O,h4R,h4Z⟩ := trim_selected h₂.ordered hdv M ⟨X,hMX⟩ hU₁
  have h4d : T₄.labels.Nodup := h4M ▸ M.nodup
  have h4n (v : Name O) (hv : v∈M) : T₄.labels.count v=1 := Multiset.count_eq_one_of_mem h4d (h4M ▸ hv)
  have H₃ := Q.trimmed_pair_geometry D.profile.val D.profile.property hν (fun v => v∈M) V T₄ h₂.ordered hMA hMB
    (hM _ hMA) (hM _ hMB) h4
  have H₄ := Q.trimmed_pair_geometry D.profile.val D.profile.property hν (fun v => v∈M) V T₄ h₂.ordered hMX hMY
    (hM _ hMX) (hM _ hMY) h4
  have hIo : ¬T₄.shareLeaf A B := fun h => hO (H₁.1.mpr (H₂.1.mpr (H₃.1.mpr h)))
  have hIs : ¬T₄.shareLeaf X Y := fun h => hSv (H₄.1.mpr h)
  let q := V.sharedLevel X Y
  have hRealQ : T₄.sharedLevel X Y=q := H₄.2.symm
  have hRealT : T₄.sharedLevel A B=t := ((H₁.2.trans H₂.2).trans H₃.2).symm.trans ht
  have hLV (v : Level) (hv : v∈V.forkNodes) : v∈range E ∨ v∈z ∨ v∈s := by
    have hL : V.forkNodes ⊆ (T.forkNodes ∪ addedLevels z ∪ addedLevels s) :=
      h₂.levels.trans (Finset.union_subset_union h₁.levels le_rfl)
    exact Or.imp_left (hLevels v) (fork_options (hL hv))
  have hFt : t∈freeSupport D := he ▸ hE i₀
  have hQ : q∈freeSupport D := by
    rcases hLV q (sharedLevel_mem hdv (hU₁ _ hMX) (hU₁ _ hMY) hSv) with ⟨j,hj⟩ | h | h
    · exact hj ▸ hE j
    · cases z with
      | none => simp at h
      | some z => exact (Option.mem_some.mp h) ▸ hZ
    · cases s with
      | none => simp at h
      | some s => exact (Option.mem_some.mp h) ▸ hS
  have h4l : T₄.labels=X ::ₘ Y ::ₘ A ::ₘ B ::ₘ 0 := by
    rw [h4M]
    have hX : X∉({Y,A,B}:Finset (Name O)) := by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨hXY,hAxy.1.symm,hBxy.1.symm⟩
    have hY : Y∉({A,B}:Finset (Name O)) := by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨hAxy.2.symm,hBxy.2.symm⟩
    have hA : A∉({B}:Finset (Name O)) := fun h => hAB (Finset.mem_singleton.mp h)
    change ({X,Y,A,B}:Finset (Name O)).val=_
    rw [Finset.insert_val_of_notMem hX,Finset.insert_val_of_notMem hY,Finset.insert_val_of_notMem hA]
    rfl
  change ∃ j, Q.powerMoment D.profile.val _ {i} _ V ≤
    restMultiplier D m*(pairPrice D hρ.1 t (E j) w m P J z s+weightRestError D w m P)
  rw [singleCharge_namedFour D hn hN hρ clock V a b i t w m hSv M hMA hMB hMX hMY]
  rw [trialNamedEndpoint_trim D hn hN hρ clock hν M _ V T₄ h₂.ordered hM h4]
  exact namedFour_restored_choice D hn hN hρ clock hν T₄ h4O h4R h4d h4l hAB hXY hIo hIs M hMA hMB hMX hMY h4n
    i₀ hRealT hRealQ hFt hQ z s (fun v hv => hLV v (h4Z hv)) hw m hP he hJ

end
end SKSharp.Heat.Spine
