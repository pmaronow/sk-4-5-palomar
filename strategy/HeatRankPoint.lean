module
public import WeakClock
public import HeatRankPairCost
public import HeatSingletonPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree ChoiceChart MarkedNames Cavity CompactRow

variable (D : Trial) {X : Type} {n : ℕ}

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
theorem namedFour_restored_rankPrice (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (T : CompactTree X) (ho : T.orderedForks) (hR : T.Reduced) (hd : T.labels.Nodup)
    {a b x y : X} (hl : T.labels=x ::ₘ y ::ₘ a ::ₘ b ::ₘ 0)
    (hab : a≠b) (hxy : x≠y) (hO : ¬T.shareLeaf a b) (hS : ¬T.shareLeaf x y)
    (M : Finset X) (ha : a∈M) (hb : b∈M) (hx : x∈M) (hy : y∈M) (hM : ∀ z∈M, T.labels.count z=1)
    {t p q : Level} (ht : T.sharedLevel a b=t) (hq : T.sharedLevel x y=q)
    (hFt : t∈freeSupport D) (hFq : q∈freeSupport D)
    (z s : Option Level) (hZ : T.forkNodes⊆({t,p} ∪ addedLevels z ∪ addedLevels s))
    (r : Level → ℝ) (hr₀ : ∀ q,0≤r q) (hr₁ : ∀ q,r q≤1)
    {w : ℝ} (hw : 0<w) (m : ℕ) {U J : ℝ} (hU : replicaMoment D t w (2*m)≤U)
    (hJ : ∀ v∈({t,p}:Finset Level), prescribedCharge D m v J) :
    let Q := ofTrial D hn hρ clock
    r q*namedTrialEndpoint D hρ.1 M (namedFour D M a b x y (fun σ τ => localRestPower D hN (Q.center t) w m σ *
      |Q.pairCharge q (castConfiguration hN τ.1) (castConfiguration hN τ.2)|^4)) T≤
      restMultiplier D m*(paidPairEnvelope D hρ.1 t p w m U J r z s+weightRestError D w m U) := by
  let Q := ofTrial D hn hρ clock
  let F := namedFour D M a b x y (fun σ τ => localRestPower D hN (Q.center t) w m σ *
    |Q.pairCharge q (castConfiguration hN τ.1) (castConfiguration hN τ.2)|^4)
  let G := namedFour D M a b x y (fun σ τ =>
    (localPower D t w m σ+oldRestOffset D w m)*(localPower D q 1 4 τ+chargeRestOffset D))
  let a₀ := restMultiplier D m
  change r q*namedTrialEndpoint D hρ.1 M F T≤a₀*_
  have hF (v : Assignment (Configuration D.N) M) : F v≤a₀*G v+0*G v := by
    rw [zero_mul,add_zero]
    exact rest_pair_product_power_zeroSafe D hn hN hρ clock hFt hFq hw m _ _
  have hMon := namedTrialEndpoint_mono_scale D hρ.1 T M F G G a₀ 0 hF
  simp only [zero_mul,add_zero] at hMon
  have hL (x : X) (hx : x∈M) : x∈T.labels := Multiset.count_pos.mp (by rw [hM x hx]; decide)
  let J₀ := namedTrialEndpoint D hρ.1 M (productPairPayoff D t q w m 4 a b x y M) T
  let E₀ := weightRestError D w m U
  have hOffset := namedPairPower_offset D (x := x) (y := y) hn hN hρ clock hν T ho hd hab (hL _ ha) (hL _ hb) hO M ha hb t q ht w m hU
    (oldRestOffset_nonneg D w hw m) (by positivity : 0≤chargeRestOffset D)
  have hJoint : namedTrialEndpoint D hρ.1 M G T≤J₀+E₀ := hOffset.trans_eq (by unfold E₀ J₀ weightRestError productPairPayoff namedFour; ring)
  have hPay : r q*J₀≤paidPairEnvelope D hρ.1 t p w m U J r z s :=
    namedFour_paidPairEnvelope D hn hN hρ clock hν T ho hR hd hl hab hxy hO hS M ha hb hx hy hM ht hq z s hZ
      r hr₀ hr₁ w m hU hJ
  have hU₀ : 0≤U := (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _).trans hU
  have hE₀ : 0≤E₀ := weightRestError_nonneg D hw m hU₀
  calc
    _ ≤ r q*(a₀*namedTrialEndpoint D hρ.1 M G T) := mul_le_mul_of_nonneg_left hMon (hr₀ q)
    _ = a₀*(r q*namedTrialEndpoint D hρ.1 M G T) := by ring
    _ ≤ a₀*(r q*(J₀+E₀)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJoint (hr₀ q)) (by unfold a₀; positivity)
    _ ≤ a₀*(paidPairEnvelope D hρ.1 t p w m U J r z s+E₀) := by
      rw [mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add hPay ((mul_le_mul_of_nonneg_right (hr₁ q) hE₀).trans_eq (one_mul _)))
        (by unfold a₀; positivity)

variable {O : Type} [Fintype O]

private theorem fits_mem {t p q : Level} {z s : Option Level} (ht : t∈freeSupport D) (hp : p∈freeSupport D)
    (hZ : fits (freeSupport D) z) (hS : fits (freeSupport D) s)
    (hq : q∈({t,p} ∪ addedLevels z ∪ addedLevels s : Finset Level)) :
    q∈freeSupport D := by
  rcases Finset.mem_union.mp hq with hq|hq
  · rcases Finset.mem_union.mp hq with hq|hq
    · rcases Finset.mem_insert.mp hq with rfl|hq
      · exact ht
      · exact Finset.mem_singleton.mp hq ▸ hp
    · cases z with
      | none => exact False.elim (Finset.notMem_empty q hq)
      | some z => exact Finset.mem_singleton.mp hq ▸ hZ
  · cases s with
    | none => exact False.elim (Finset.notMem_empty q hq)
    | some s => exact Finset.mem_singleton.mp hq ▸ hS

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in

theorem inserted_singleton_rank_price (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0) {T U V : CompactTree (Name O)}
    (hT : T.labels=(active (O := O) ∅).val) (ho : T.orderedForks)
    {a b : O} (hab : a≠b) (hO : ¬T.shareLeaf (Sum.inl a) (Sum.inl b))
    {t p : Level} (ht : T.sharedLevel (Sum.inl a) (Sum.inl b)=t) (hLevels : T.forkNodes⊆({t,p}:Finset Level))
    (hFt : t∈freeSupport D) (hFp : p∈freeSupport D) {z s : Option Level}
    (hZ : fits (freeSupport D) z) (hS : fits (freeSupport D) s)
    {i : ℕ} (h₁ : ChoiceResult (mark i false) 0 T z U) (h₂ : ChoiceResult (mark i true) 0 U s V)
    (r : Level → ℝ) (hr₀ : ∀ q,0≤r q) (hr₁ : ∀ q,r q≤1)
    {w : ℝ} (hw : 0<w) (m : ℕ) {P J : ℝ} (hP : replicaMoment D t w (2*m)≤P)
    (hJ : ∀ v∈({t,p}:Finset Level), prescribedCharge D m v J) :
    let Q := ofTrial D hn hρ clock
    r (V.sharedLevel (mark i false) (mark i true))*Q.powerMoment D.profile.val (localOldRestPower Q t w m a b) {i} (singlePower i 4) V ≤
      restMultiplier D m*(paidPairEnvelope D hρ.1 t p w m P J r z s+weightRestError D w m P) := by
  let Q := ofTrial D hn hρ clock
  let A : Name O := .inl a
  let B : Name O := .inl b
  let X : Name O := mark i false
  let Y : Name O := mark i true
  let _ : DecidableEq (Name O) := fun a b => Classical.propDecidable (a=b)
  have hD : 2≤D.N := by rw [hN]; omega
  have hPT : 0≤P := (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _).trans hP
  by_cases hSv : V.shareLeaf X Y
  · change r (V.sharedLevel X Y)*Q.powerMoment D.profile.val _ {i} _ V ≤ _
    rw [singleCharge_shared_zero Q D.profile.val _ V i hSv,mul_zero]
    exact mul_nonneg (by positivity) (add_nonneg (paidPairEnvelope_nonneg D hD hρ.1 t p w m P J r hr₀ z s)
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
  have hLV : V.forkNodes⊆({t,p} ∪ addedLevels z ∪ addedLevels s : Finset Level) :=
    h₂.levels.trans (Finset.union_subset_union (h₁.levels.trans (Finset.union_subset_union hLevels le_rfl)) le_rfl)
  have hQ : q∈freeSupport D := fits_mem D hFt hFp hZ hS (hLV (sharedLevel_mem hdv (hU₁ _ hMX) (hU₁ _ hMY) hSv))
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
  change r q*Q.powerMoment D.profile.val _ {i} _ V ≤ _
  rw [singleCharge_namedFour D hn hN hρ clock V a b i t w m hSv M hMA hMB hMX hMY]
  rw [trialNamedEndpoint_trim D hn hN hρ clock hν M _ V T₄ h₂.ordered hM h4]
  exact namedFour_restored_rankPrice D hn hN hρ clock hν T₄ h4O h4R h4d h4l hAB hXY hIo hIs M hMA hMB hMX hMY h4n
    hRealT hRealQ hFt hQ z s (h4Z.trans hLV) r hr₀ hr₁ hw m hP hJ

end
end SKSharp.Heat.Spine
