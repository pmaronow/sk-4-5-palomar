module
public import SX.Long.Statements.ExteriorMotion

open MeasureTheory Set Filter SKUpper
open scoped Classical BigOperators

namespace SKSharp.Long.Proofs

open SKSharp.Long.Exterior
open Heat Heat.Sites Heat.Placement Heat.MarkedNames Heat.Cubic Cavity UpperFlank LongTwig
open SKSharp.Path
open CompactTree

private theorem replicaMoment_variance (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    replicaMoment D q 1 2 = replicaVariance D q := by
  rw [show (2:ℕ) = 2*1 by norm_num, replicaMoment_even_eq]
  unfold evenReplicaCharge
  simpa only [Nat.mul_one] using replica_centered_second D hρ q

private theorem replicaVariance_eq_even (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    replicaVariance D q = evenReplicaCharge D 1 q := by
  exact (replicaMoment_variance D hρ q).symm.trans (replicaMoment_even_eq D 1 q)

private theorem replicaVariance_slot_regular (D : Trial) (hρ : 0 < D.ρ) (q : ClockLevel) :
    Regular (fun σ : Times => replicaVariance D (σ q)) := by
  have hEq : (fun σ : Times => replicaVariance D (σ q)) =
      (fun σ => evenReplicaCharge D 1 (σ q)) := funext fun σ => replicaVariance_eq_even D hρ _
  rw [hEq]
  refine ⟨(evenReplicaCharge_measurable D hρ 1).comp (measurable_pi_apply q), ?_⟩
  refine ⟨4,by norm_num,fun σ => ?_⟩
  simpa only [Real.norm_eq_abs] using
    (evenReplicaCharge_bound D 1 (σ q)).trans (by norm_num)

private theorem exterior_charge_regular (d : Row) (w : Job)
    (z : LongList) (hρ : 0 < d.D.ρ) :
    Regular (fun σ : Times => Job.charge w d z σ) := by
  unfold Job.charge
  refine regular_finsetSum _ _ (fun k hk => ?_)
  let v := w.r.tree.sharedLevel (markLeft k) (markRight k)
  by_cases hv : v ∈ w.r.freeSlots
  · simpa only [v, ite_eq_left hv] using replicaVariance_slot_regular d.D hρ v
  · simpa only [v, ite_eq_right (fun h => hv h)] using regular_const (replicaVariance d.D z.2)

private theorem charge_nonneg (d : Row) (w : Job) (z : LongList) (σ : Times) :
    0 ≤ Job.charge w d z σ := by
  unfold Job.charge
  apply Finset.sum_nonneg
  intro k _
  dsimp only
  split_ifs <;>
    (rw [replicaVariance_eq_even d.D d.ht.1]; exact evenReplicaCharge_nonneg d.D 1 _)

private theorem routeResidual_regular (d : Row) (f : Panel) (r : Route X)
    (z : LongList) (hR : r ∈ f.all) :
    Regular (routeResidual d.D d.ht.1 d.Q a b (oldClip d z) r f.i f.j f.pivot z.1) := by
  change r ∈ routes 0 f.slots f.base at hR
  let ν := freeMeasure d.D
  let w := CompactWeights.ofFree d.D.s ν
  have hν : IsFiniteMeasure ν := by unfold ν freeMeasure; infer_instance
  let G := oldClip d z
  have hGfin := finite_bound G
  obtain ⟨C,hC,hG⟩ := hGfin
  have hf : TreeTestMeasurable (fun _ : Unit => pairTest d.D d.ht.1 d.Q a b G f.i f.j) :=
    pairTest_meas d.D d.ht.1 d.Q a b (g := fun _ : Unit => G) (fun _ => measurable_const) f.i f.j
  have hb : ∀ V, ‖pairTest d.D d.ht.1 d.Q a b G f.i f.j V‖ ≤
      cumulantBound ({f.i,f.j}:Labels)*(C*2^({f.i,f.j}:Labels).card) :=
    pairTest_bound d.D d.ht.1 d.Q a b hC (fun x => hG x) f.i f.j
  have hPanel : Regular (r.panel w (pairTest d.D d.ht.1 d.Q a b G f.i f.j)) := by
    apply r.regular_panel (CompactWeights.ofFree_bounded d.D.s ν)
      (CompactWeights.ofFree_left_measurable d.D.s ν)
      (CompactWeights.ofFree_right_measurable d.D.s ν) hf
    · have hcb : 0 ≤ cumulantBound ({f.i,f.j}:Labels)*(C*2^({f.i,f.j}:Labels).card) := by
        unfold cumulantBound
        positivity
      exact hcb
    · exact hb
    · exact hR
  have hMove : Regular (pairMovement d.D d.ht.1 d.Q a b G r f.i f.j f.pivot z.1) :=
    pairMovement_regular d.D d.ht.1 d.Q a b G hR f.i f.j f.pivot z.1
  change Regular (fun σ =>
    (r.panel w (pairTest d.D d.ht.1 d.Q a b G f.i f.j) (Function.update σ f.pivot z.1) -
      r.panel w (pairTest d.D d.ht.1 d.Q a b G f.i f.j) σ) -
        pairMovement d.D d.ht.1 d.Q a b G r f.i f.j f.pivot z.1 σ)
  exact regular_sub (regular_sub (regular_update hPanel f.pivot z.1) hPanel) hMove

private theorem productMoment_charge_bound (d : Row) (t : ℝ) (hd : Data d t)
    (w : Job) (hR : w.r ∈ w.f.all) (z : LongList)
    (hOff : w.f.off w.r) (σ γ : Times) (hTop : γ 1 = 1)
    (hOld : γ w.f.old = z.2) (hFree : ∀ q ∈ w.r.freeSlots, γ q = σ q)
    (ho : (w.r.tree.retimeClocks γ).orderedForks) :
    |productMoment d.D d.ht.1 (oldClip d z) ({w.f.i,w.f.j}:Labels)
      (w.r.tree.retimeClocks γ)| ≤ 2*d.H*Job.charge w d z σ := by
  let f := w.f
  let r := w.r
  change r ∈ routes 0 f.slots f.base at hR
  have hA : ({f.i,f.j}:Labels).card = 2 := by simp [f.ne]
  have hNames : r.tree.labels = (active (O := O) {f.i,f.j}).val :=
    f.comb.route_labels (R := r) hR
  have hAN : ({f.i,f.j}:Labels).Nonempty := Finset.card_pos.mp (by rw [hA]; norm_num)
  have hH : 0 ≤ 2*d.H := mul_nonneg (by norm_num) (hd.scale.pos.2.2.1.le)
  have hG : ∀ x, |oldClip d z x| ≤ 2*d.H := by
    intro x
    simpa [oldClip,LongTwig.seed] using
      centeredPairClipAt_bound d.D hd.scale.pos.2.2.1.le z.2
        (x (side false)) (x (side true))
  have hProd := productMoment_abs_le_replicaPowers d.D d.hm d.size d.ht d.hc
    (fun q => actualFree_atomless d.geo.clock d.geo.mass q)
    (oldClip d z) hH hG (r.tree.retimeClocks γ) ho
    (by simpa only [CompactTree.retime_labels] using hNames) hAN
  have hPair (k : ℕ) (hk : k ∈ ({f.i,f.j}:Labels)) :
      productReplicaPower d.D ({f.i,f.j}:Labels).card (r.tree.retimeClocks γ) k =
        if r.tree.sharedLevel (markLeft k) (markRight k) ∈ r.freeSlots then
          replicaVariance d.D (σ (r.tree.sharedLevel (markLeft k) (markRight k)))
        else replicaVariance d.D z.2 := by
    let q := r.tree.sharedLevel (markLeft k) (markRight k)
    have hOffk := hOff k hk
    have hNoshare : ¬r.tree.shareLeaf (markLeft k) (markRight k) := hOffk.1
    have hNoshare' : ¬(r.tree.retimeClocks γ).shareLeaf (markLeft k) (markRight k) := by
      intro hs
      exact hNoshare ((retime_shareLeaf γ _ _ _).mp hs)
    have hqFork : q ∈ r.tree.forkNodes :=
      CompactTree.sharedLevel_mem
        (hNames.symm ▸ (active ({f.i,f.j}:Labels)).nodup)
        (by rw [hNames]; exact Finset.mem_val.mpr ((active_mark ({f.i,f.j}:Labels) k false).mpr hk))
        (by rw [hNames]; exact Finset.mem_val.mpr ((active_mark ({f.i,f.j}:Labels) k true).mpr hk))
        hNoshare
    have hqPivot : q ≠ f.pivot := hOffk.2
    have hqOld : q ∉ r.freeSlots → q = f.old := by
      intro hqfree
      have hqBase : q ∈ f.base.forkNodes :=
        (route_has_slot hR q).mp hqFork |>.resolve_left hqfree
      have hfq := (comb_forks (x := Sum.inl a) (y := Sum.inl b)
        (p := f.pivot) (b := history f.old) q).mp hqBase
      simp at hfq
      rcases hfq with h | h
      · exact h
      · exact (hqPivot h).elim
    have hqTime : γ q = if q ∈ r.freeSlots then σ q else z.2 := by
      by_cases hqfree : q ∈ r.freeSlots
      · simp only [ite_eq_left hqfree]
        exact hFree q hqfree
      · simp only [ite_eq_right (fun h => hqfree h)]
        rw [hqOld hqfree, hOld]
    unfold productReplicaPower
    rw [ite_eq_right (fun hs => hNoshare' hs)]
    rw [show ({f.i,f.j}:Labels).card=2 from hA,
      retime_sharedLevel γ hTop, replicaMoment_variance d.D d.ht.1, hqTime]
    by_cases hqfree : q ∈ r.freeSlots <;> simp [q, hqfree]
  have hSum : (∑ k∈({f.i,f.j}:Labels),
      productReplicaPower d.D ({f.i,f.j}:Labels).card (r.tree.retimeClocks γ) k) =
      Job.charge w d z σ := by
    unfold Job.charge
    apply Finset.sum_congr rfl
    intro k hk
    rw [hPair k hk]
  rw [hSum] at hProd
  simpa only [hA] using hProd

private theorem slots_const_mul (ν : Measure ClockLevel) (c : ℝ) (G : Times → ℝ)
    (l : List ClockLevel) (σ : Times) :
    integrateSlots ν (fun τ => c * G τ) l σ = c * integrateSlots ν G l σ :=
  integrateSlots_factor ν l (fun _ => c) G (fun _ _ _ _ => rfl) σ

private theorem slots_base (ν : Measure ClockLevel) (G : Times → ℝ) (S : List ClockLevel)
    (hG : ∀ σ τ : Times, (∀ q ∈ S, σ q = τ q) → G σ = G τ) :
    ∀ (l : List ClockLevel) (σ τ : Times), (∀ q ∈ S, q ∉ l → σ q = τ q) →
      integrateSlots ν G l σ = integrateSlots ν G l τ := by
  intro l
  induction l with
  | nil => intro σ τ h; exact hG σ τ (fun q hq => h q hq (by simp))
  | cons u l ih =>
    intro σ τ h
    simp only [integrateSlots]
    congr 1
    funext r
    apply ih
    intro q hq hql
    by_cases hqu : q = u
    · subst hqu; simp
    · rw [Function.update_of_ne hqu, Function.update_of_ne hqu]
      exact h q hq (by simp [hqu, hql])

private theorem slots_mono_on (ν : Measure ClockLevel) [IsFiniteMeasure ν] (S : List ClockLevel)
    (σ₀ : Times) (F G : Times → ℝ) (hF : ∀ σ, 0 ≤ F σ) (hG : Regular G)
    (h : ∀ σ : Times, (∀ q, q ∉ S → σ q = σ₀ q) → F σ ≤ G σ) :
    ∀ (l : List ClockLevel) (σ : Times), (∀ q ∈ l, q ∈ S) → (∀ q, q ∉ S → σ q = σ₀ q) →
      integrateSlots ν F l σ ≤ integrateSlots ν G l σ := by
  intro l
  induction l with
  | nil => intro σ _ hσ; exact h σ hσ
  | cons u l ih =>
    intro σ hl hσ
    have hu : u ∈ S := hl u (by simp)
    apply integral_mono_of_nonneg
      (.of_forall fun r => integrateSlots_nonneg ν l F hF (Function.update σ u r))
      ((hG.integrateSlots ν l).integrable σ u)
    refine .of_forall fun r => ih _ (fun q hq => hl q (by simp [hq])) ?_
    intro q hq
    rw [Function.update_of_ne (fun e => hq (by rw [e]; exact hu))]
    exact hσ q hq

private theorem near_meas (w : Job) (z : LongList) :
    MeasurableSet {σ : Times | w.near z σ} := by
  have e : {σ : Times | w.near z σ} =
      ⋃ v ∈ w.r.freeSlots.toFinset, (fun σ : Times => σ v) ⁻¹' Icc z.2 z.1 := by
    ext σ
    simp only [Job.near, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, List.mem_toFinset,
      exists_prop]
  rw [e]
  exact Finset.measurableSet_biUnion _ fun v _ => measurableSet_Icc.preimage (measurable_pi_apply v)

private theorem weight_regular (d : Row) (w : Job) (z : LongList) :
    Regular (fun σ : Times => d.H + if w.near z σ then (1:ℝ) else 0) := by
  refine ⟨measurable_const.add (Measurable.ite (near_meas w z) measurable_const measurable_const),
    |d.H| + 1, by positivity, fun σ => ?_⟩
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  split_ifs <;> simp

private theorem base_strict (f : Panel) (γ : Times) (h₀ : 0 < γ f.old)
    (h₁ : γ f.old < γ f.pivot) : StrictAt 0 (f.base.retimeClocks γ) := by
  simp [Panel.base, tree, historyTree, comb_cons, comb_empty, Scalar.scalarPairTree,
    CompactTree.retimeClocks, CompactForest.retimeClocks, strict_fork, twig,
    orderedForest, CompactTree.orderedForks, h₀, h₁]

private theorem panel_value (d : Row) (w : Job) (z : LongList)
    (γ : Times) (hγ : γ 0 = 0) (hb : StrictAt 0 (w.f.base.retimeClocks γ)) :
    w.r.panel (CompactWeights.ofFree d.D.s (freeMeasure d.D))
        (pairTest d.D d.ht.1 d.Q a b (oldClip d z) w.f.i w.f.j) γ =
      if StrictAt 0 (w.r.tree.retimeClocks γ) then
        coefficient d w.f w.r γ *
          productMoment d.D d.ht.1 (oldClip d z) {w.f.i,w.f.j} (w.r.tree.retimeClocks γ)
      else 0 := by
  have : IsFiniteMeasure (freeMeasure d.D) := by unfold freeMeasure; infer_instance
  have hR : w.r ∈ routes 0 w.f.slots w.f.base := List.mem_of_mem_filter w.mem
  rw [panel_eq _ _ hR γ (by rw [hγ]; exact hb), hγ]
  split_ifs with h
  · simp only [pairTest, endpointCubicTest,
      endpointProductMoment_ordered d.D d.ht.1 id (oldClip d z) _ _ h.2, coefficient, panelCoefficient,
      productMoment, id_eq]
    ring
  · rfl

set_option maxHeartbeats 1000000 in
private theorem point_bound (d : Row) (t : ℝ) (hd : Data d t) (w : Job) (z : LongList)
    (hz : Good d z) (σ : Times)
    (hσ : ∀ q, q ∉ w.r.freeSlots → σ q = w.f.atPair (bottom w.l z) q) :
    |routeResidual d.D d.ht.1 d.Q a b (oldClip d z) w.r w.f.i w.f.j w.f.pivot z.1 σ| ≤
      4*t*d.H * ((d.H + if w.near z σ then 1 else 0) * w.charge d z σ) := by
  obtain ⟨h0, h21, _⟩ := hz.1
  obtain ⟨hl1, hl2⟩ := w.lower.2 z hz.1
  have hRall : w.r ∈ w.f.all := List.mem_of_mem_filter w.mem
  have hR : w.r ∈ routes 0 w.f.slots w.f.base := hRall
  have hoff : w.f.off w.r := (of_decide_eq_true (List.mem_filter.mp w.mem).2).1
  have hne : w.f.pivot ≠ w.f.old := by
    have := w.f.comb.unique
    simpa using this
  have hpiv : w.f.pivot ∈ w.f.base.forkNodes := history_pivot
  have hold : w.f.old ∈ w.f.base.forkNodes := (comb_forks _).mpr (Or.inl (by simp))
  have hforks : ∀ q ∈ insert (0:ClockLevel) w.f.base.forkNodes,
      q = 0 ∨ q = w.f.old ∨ q = w.f.pivot := by
    intro q hq
    rcases Finset.mem_insert.mp hq with h | h
    · exact Or.inl h
    · have := (comb_forks (x := Sum.inl a) (y := Sum.inl b)
        (p := w.f.pivot) (b := history w.f.old) q).mp h
      simp at this
      exact Or.inr this
  have nf : ∀ q ∈ insert (0:ClockLevel) w.f.base.forkNodes, q ∉ w.r.freeSlots :=
    fun q hq h => freeSlots_disjoint w.f.comb.fresh hR h hq
  have hp0 : w.f.pivot ≠ 0 := fun e => w.f.comb.root (e ▸ hpiv)
  have hp1 : w.f.pivot ≠ 1 := fun e => w.f.comb.top (e ▸ hpiv)

  have v0 : σ 0 = 0 := by
    rw [hσ 0 (nf 0 (Finset.mem_insert_self ..))]
    unfold Panel.atPair rootPanelAt
    rw [panelAt_of_nmem w.f.base _ _ (q := 0) w.f.comb.root, Function.update_of_ne w.f.comb.root_top]
    simp
  have vold : σ w.f.old = z.2 := by
    rw [hσ _ (nf _ (Finset.mem_insert_of_mem hold))]
    unfold Panel.atPair rootPanelAt
    rw [panelAt_of_mem w.f.base _ _ hold]
    simp [Panel.clocks, bottom, Function.update_of_ne hne.symm]
  have vpiv : σ w.f.pivot = w.l z := by
    rw [hσ _ (nf _ (Finset.mem_insert_of_mem hpiv))]
    unfold Panel.atPair rootPanelAt
    rw [panelAt_of_mem w.f.base _ _ hpiv]
    simp [Panel.clocks, bottom]
  have v1 : σ 1 = 1 := by
    rw [hσ 1 (w.f.comb.route_top hR)]
    unfold Panel.atPair rootPanelAt
    exact panelAt_at_top w.f.base _ _ w.f.comb.top
  set σ' := Function.update σ w.f.pivot z.1 with hσ'
  have u0 : σ' 0 = 0 := by rw [hσ', Function.update_of_ne hp0.symm, v0]
  have uold : σ' w.f.old = z.2 := by rw [hσ', Function.update_of_ne hne.symm, vold]
  have upiv : σ' w.f.pivot = z.1 := by rw [hσ', Function.update_self]
  have u1 : σ' 1 = 1 := by rw [hσ', Function.update_of_ne hp1.symm, v1]
  have ufree : ∀ q ∈ w.r.freeSlots, σ' q = σ q := fun q hq => by
    rw [hσ', Function.update_of_ne (fun e => nf _ (Finset.mem_insert_of_mem (by rw [e]; exact hpiv)) hq)]

  have hb : StrictAt 0 (w.f.base.retimeClocks σ) :=
    base_strict w.f σ (vold ▸ h0) (by rw [vold, vpiv]; exact hl1)
  have hb' : StrictAt 0 (w.f.base.retimeClocks σ') :=
    base_strict w.f σ' (uold ▸ h0) (by rw [uold, upiv]; exact h21)
  set s₁ := StrictAt 0 (w.r.tree.retimeClocks σ) with hs₁
  set s₂ := StrictAt 0 (w.r.tree.retimeClocks σ') with hs₂
  set c₁ := coefficient d w.f w.r σ with hc₁
  set c₂ := coefficient d w.f w.r σ' with hc₂
  set m₁ := productMoment d.D d.ht.1 (oldClip d z) {w.f.i,w.f.j} (w.r.tree.retimeClocks σ)
    with hm₁
  set m₂ := productMoment d.D d.ht.1 (oldClip d z) {w.f.i,w.f.j} (w.r.tree.retimeClocks σ')
    with hm₂
  have e : routeResidual d.D d.ht.1 d.Q a b (oldClip d z) w.r w.f.i w.f.j w.f.pivot z.1 σ =
      (if s₂ then c₂*m₂ else 0) - (if s₁ then c₁*m₁ else 0) -
        (if s₁ ∧ s₂ then c₂*(m₂-m₁) else 0) := by
    unfold routeResidual pairMovement
    dsimp only
    rw [panel_value d w z σ' u0 hb', panel_value d w z σ v0 hb]
    rfl

  have ht : 0 ≤ t := by have := hd.scale.large; linarith
  have hH : 0 ≤ d.H := hd.scale.pos.2.2.1.le
  have hK : 0 ≤ w.charge d z σ := charge_nonneg d w z σ
  have hc : ∀ γ, |coefficient d w.f w.r γ| ≤ t := fun γ => hd.cap.uniform w.f w.r hRall γ
  have hM₁ : s₁ → |m₁| ≤ 2*d.H*w.charge d z σ := fun h =>
    productMoment_charge_bound d t hd w hRall z hoff σ σ v1 vold (fun _ _ => rfl) h.2
  have hM₂ : s₂ → |m₂| ≤ 2*d.H*w.charge d z σ := fun h =>
    productMoment_charge_bound d t hd w hRall z hoff σ σ' u1 uold ufree h.2
  have hchange : s₁ → s₂ → |c₂ - c₁| ≤ t*d.H := fun h₁ h₂ =>
    hd.cap.change w.f w.r hRall z hz σ (by rw [vpiv]; exact hl1.le) (by rw [vpiv]; exact hl2)
      h₁ h₂
  have hprod : ∀ A B C : ℝ, |A| ≤ B → |C| ≤ 2*d.H*w.charge d z σ →
      |A*C| ≤ B*(2*d.H*w.charge d z σ) := fun A B C hA hC => by
    rw [abs_mul]; exact mul_le_mul hA hC (abs_nonneg _) ((abs_nonneg _).trans hA)
  have hT : 0 ≤ t*d.H*d.H*w.charge d z σ := mul_nonneg (mul_nonneg (mul_nonneg ht hH) hH) hK
  have hT' : 0 ≤ t*d.H*w.charge d z σ := mul_nonneg (mul_nonneg ht hH) hK
  rw [e]
  by_cases hn : w.near z σ
  · rw [ite_eq_left hn]
    by_cases b₁ : s₁ <;> by_cases b₂ : s₂
    · simp only [b₁, b₂, and_self, ↓reduceIte]
      have h2 : |c₂ - c₁| ≤ 2*t := (abs_sub _ _).trans (by linarith [hc σ', hc σ])
      have := hprod _ _ _ h2 (hM₁ b₁)
      rw [show c₂*m₂ - c₁*m₁ - c₂*(m₂-m₁) = (c₂-c₁)*m₁ by ring]
      nlinarith
    · simp only [b₁, b₂, and_false, ↓reduceIte]
      have := hprod _ _ _ (hc σ) (hM₁ b₁)
      rw [show (0:ℝ) - c₁*m₁ - 0 = -(c₁*m₁) by ring, abs_neg]
      nlinarith
    · simp only [b₁, b₂, false_and, ↓reduceIte]
      have := hprod _ _ _ (hc σ') (hM₂ b₂)
      rw [show c₂*m₂ - 0 - 0 = c₂*m₂ by ring]
      nlinarith
    · simp only [b₁, b₂, and_false, ↓reduceIte, sub_zero, abs_zero]
      nlinarith
  · rw [ite_eq_right hn]

    have hord : s₁ ↔ s₂ := by
      have hso : SameOrder σ σ' (insert 0 w.f.base.forkNodes) := by
        intro p hp q hq
        rcases hforks p hp with rfl | rfl | rfl <;> rcases hforks q hq with rfl | rfl | rfl <;>
          (try simp only [v0, vold, vpiv, u0, uold, upiv]) <;>
          constructor <;> intro h <;> order
      have hout : ∀ q ∈ w.r.freeSlots, Outside (insert 0 w.f.base.forkNodes) σ σ' q := by
        intro q hq
        refine ⟨(ufree q hq).symm, fun p hp => ?_⟩
        rcases hforks p hp with rfl | rfl | rfl
        · exact Or.inl (by rw [v0, u0])
        · exact Or.inl (by rw [vold, uold])
        · rw [vpiv, upiv, ufree q hq]
          have hq' : σ q ∉ Icc z.2 z.1 := fun hm => hn ⟨q, hq, hm⟩
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hq'
          rcases hq' with h | h
          · exact Or.inr (Or.inl ⟨by order, by order⟩)
          · exact Or.inr (Or.inr ⟨by order, by order⟩)
      have := order_mask hR hso hout
      rw [v0, u0] at this
      exact this
    by_cases b₁ : s₁
    · have b₂ : s₂ := hord.mp b₁
      simp only [b₁, b₂, and_self, ↓reduceIte]
      have := hprod _ _ _ (hchange b₁ b₂) (hM₁ b₁)
      rw [show c₂*m₂ - c₁*m₁ - c₂*(m₂-m₁) = (c₂-c₁)*m₁ by ring]
      nlinarith
    · have b₂ : ¬s₂ := fun h => b₁ (hord.mpr h)
      simp only [b₁, b₂, and_false, ↓reduceIte, sub_zero, abs_zero]
      nlinarith

public theorem ExteriorErrorBound : SKSharp.Long.Exterior.ErrorBoundStatement := by
  intro d t hd w
  have : IsFiniteMeasure (freeMeasure d.D) := by unfold freeMeasure; infer_instance
  have hRall : w.r ∈ w.f.all := List.mem_of_mem_filter w.mem
  filter_upwards [hd.support.good] with z hz
  unfold Job.error Exterior.residual
  let G : Times → ℝ := fun σ => (d.H + if w.near z σ then 1 else 0) * w.charge d z σ
  have hGreg : Regular G := regular_mul (weight_regular d w z) (exterior_charge_regular d w z d.ht.1)
  have hcG : Regular (fun σ => 4*t*d.H * G σ) := regular_mul (regular_const _) hGreg
  have hreg := routeResidual_regular d w.f w.r z hRall
  refine (integrateSlots_abs_le hreg _ _).trans ?_
  calc _ ≤ integrateSlots (freeMeasure d.D) (fun σ => 4*t*d.H * G σ) w.r.freeSlots
          (w.f.atPair (bottom w.l z)) :=
        slots_mono_on (freeMeasure d.D) w.r.freeSlots (w.f.atPair (bottom w.l z)) _ _
          (fun _ => abs_nonneg _) hcG (fun σ hσ => point_bound d t hd w z hz σ hσ) _ _
          (fun q hq => hq) (fun _ _ => rfl)
    _ = 4*t*d.H * integrateSlots (freeMeasure d.D) G w.r.freeSlots
          (w.f.atPair (bottom w.l z)) := slots_const_mul _ _ _ _ _
    _ = 4*t*d.H * w.loss d z := by
        congr 1
        unfold Job.loss
        refine slots_base (freeMeasure d.D) G w.r.freeSlots ?_ w.r.freeSlots _ id
          (fun q hq hq' => absurd hq hq')
        intro σ τ h
        have hn : w.near z σ ↔ w.near z τ := by
          unfold Job.near
          exact exists_congr fun v => and_congr_right fun hv => by rw [h v hv]
        have hc : w.charge d z σ = w.charge d z τ := by
          unfold Job.charge
          apply Finset.sum_congr rfl
          intro k _
          dsimp only
          split_ifs with hv
          · rw [h _ hv]
          · rfl
        simp only [G, hn, hc]

end SKSharp.Long.Proofs
