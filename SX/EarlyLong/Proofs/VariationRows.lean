module
public import SX.EarlyLong.Statements.Variation

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set SKUpper
open scoped Classical
open SKSharp SKSharp.EL SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.Cavity
open SKSharp.Scalar

private theorem probe_atomless (s : Site) : ∀ q : Level, freeMeasure s.D {q} = 0 := by
  intro q
  have h := s.transport.2.2.2.2.2.1 (varianceMap s.D q)
  obtain ⟨e, he⟩ := s.clock.2.2.2.1
  have hc : Continuous (varianceMap s.D) := (funext he) ▸ e.continuous
  rw [imageFreeMeasure, Measure.map_apply hc.measurable (measurableSet_singleton _)] at h
  convert h using 2
  ext x
  exact ⟨fun hx => congrArg (varianceMap s.D) hx, fun hx => s.clock.2.2.2.2.1.injective hx⟩

private theorem probe_congr (ν : Measure ClockLevel) (F G : Times → ℝ)
    (P : Times → Prop) (hF : ∀ x, P x → F x = G x) (L : List ClockLevel)
    (hP : ∀ x, P x → ∀ u ∈ L, ∀ y, P (Function.update x u y)) :
    ∀ x, P x → integrateSlots ν F L x = integrateSlots ν G L x := by
  induction L with
  | nil => intro x hx; exact hF x hx
  | cons u L ih =>
    intro x hx
    simp only [integrateSlots]
    apply integral_congr_ae (.of_forall fun r => ?_)
    exact ih (fun x' hx' u' hu' y => hP x' hx' u' (List.mem_cons_of_mem _ hu') y)
      (Function.update x u r) (hP x hx u List.mem_cons_self r)

noncomputable section

private def pivotLevel : Level := ⟨1/2, ⟨by norm_num, by norm_num⟩⟩

private def stampLevel (k : ℕ) : Level :=
  ⟨1/((k:ℝ)+3), ⟨by positivity, by
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    linarith⟩⟩

private theorem pivot_val : ((pivotLevel : Level) : ℝ) = 1/2 := rfl

private theorem stamp_val (k : ℕ) : ((stampLevel k : Level) : ℝ) = 1/((k:ℝ)+3) := rfl

private theorem stamp_injective : Function.Injective stampLevel := by
  intro a b h
  have h' := congrArg (fun x : Level => (x:ℝ)) h
  simp only [stamp_val] at h'
  have ha : (0:ℝ) < (a:ℝ)+3 := by positivity
  have hb : (0:ℝ) < (b:ℝ)+3 := by positivity
  have : (a:ℝ) = (b:ℝ) := by
    field_simp at h'
    linarith
  exact_mod_cast this

private theorem pivot_ne_zero : pivotLevel ≠ (0:Level) := by
  intro h
  have h' := congrArg (fun x : Level => (x:ℝ)) h
  rw [pivot_val] at h'
  norm_num at h'

private theorem pivot_ne_one : pivotLevel ≠ (1:Level) := by
  intro h
  have h' := congrArg (fun x : Level => (x:ℝ)) h
  rw [pivot_val] at h'
  norm_num at h'

private theorem stamp_ne_zero (k : ℕ) : stampLevel k ≠ (0:Level) := by
  intro h
  have h' := congrArg (fun x : Level => (x:ℝ)) h
  rw [stamp_val] at h'
  have : (0:ℝ) < 1/((k:ℝ)+3) := by positivity
  norm_num at h'
  linarith

private theorem stamp_ne_one (k : ℕ) : stampLevel k ≠ (1:Level) := by
  intro h
  have h' := congrArg (fun x : Level => (x:ℝ)) h
  have h1 : ((1:Level):ℝ) = 1 := rfl
  rw [stamp_val, h1] at h'
  have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  rw [div_eq_iff (by positivity)] at h'
  linarith

private theorem stamp_ne_pivot (k : ℕ) : stampLevel k ≠ pivotLevel := by
  intro h
  have h' := congrArg (fun x : Level => (x:ℝ)) h
  rw [stamp_val, pivot_val] at h'
  have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  have : (k:ℝ) + 3 = 2 := by
    field_simp at h'
    linarith
  linarith

private theorem jointTree_empty (q : Level) :
    jointTree (emptyTimes q) = historyTree vLeft vRight q [] := rfl

private theorem retime_pair (x : Times) (p : ClockLevel) :
    (historyTree vLeft vRight p []).retimeClocks x =
      scalarPairTree (Sum.inl vLeft) (Sum.inl vRight) (x p) := by
  simp [historyTree, comb_empty, scalarPairTree, CompactTree.retimeClocks,
    CompactForest.retimeClocks, CompactTree.twig]

private theorem comb_strict (x : Times) (hx : 0 < (x pivotLevel : ℝ)) :
    StrictAt 0 ((historyTree vLeft vRight pivotLevel []).retimeClocks x) := by
  rw [retime_pair]
  unfold scalarPairTree
  rw [strict_fork]
  refine ⟨hx, ?_⟩
  simp [CompactTree.twig, CompactTree.orderedForest, CompactTree.orderedForks]

private noncomputable def stampList : List Level := (List.range 4).map stampLevel

private noncomputable def marksOf (i j : ℕ) : List (VName × Level) :=
  (tags (SKSharp.Heat.MarkedNames.marks (O := JointName 0)) ({i,j} : Labels)).zip stampList

private theorem tags_length (i j : ℕ) (hij : i ≠ j) :
    (tags (SKSharp.Heat.MarkedNames.marks (O := JointName 0)) ({i,j} : Labels)).length = 4 := by
  rw [tags_len (pair := SKSharp.Heat.MarkedNames.marks (O := JointName 0)) (fun _ => rfl),
    Finset.card_pair hij]

private theorem marksOf_length (i j : ℕ) (hij : i ≠ j) : (marksOf i j).length = 4 := by
  unfold marksOf
  rw [List.length_zip, tags_length i j hij]
  simp [stampList]

private theorem marksOf_fst (i j : ℕ) (hij : i ≠ j) :
    (marksOf i j).map Prod.fst =
      tags (SKSharp.Heat.MarkedNames.marks (O := JointName 0)) ({i,j} : Labels) := by
  unfold marksOf
  apply List.map_fst_zip
  rw [tags_length i j hij]
  simp [stampList]

private theorem marksOf_snd (i j : ℕ) (hij : i ≠ j) :
    (marksOf i j).map Prod.snd = stampList := by
  unfold marksOf
  apply List.map_snd_zip
  rw [tags_length i j hij]
  simp [stampList]

private theorem stampList_nodup : stampList.Nodup :=
  (List.nodup_range).map stamp_injective

private theorem stamp_of_mem {i j : ℕ} (_hij : i ≠ j) {z : VName × Level} (hz : z ∈ marksOf i j) :
    z.2 ≠ 0 ∧ z.2 ≠ 1 ∧ z.2 ≠ pivotLevel := by
  have h2 : z.2 ∈ stampList := (List.of_mem_zip hz).2
  unfold stampList at h2
  obtain ⟨k, _, hk⟩ := List.mem_map.mp h2
  rw [← hk]
  exact ⟨stamp_ne_zero k, stamp_ne_one k, stamp_ne_pivot k⟩

private theorem combPanel_ij (i j : ℕ) (hij : i ≠ j) :
    CombPanel vLeft vRight pivotLevel 0 [] (marksOf i j) ({i,j} : Labels) where
  names := by
    simp [historyTree, comb_labels, emptyNames, SKSharp.Heat.MarkedNames.active]
    decide
  unique := by simp
  root := by
    intro h
    have := (comb_forks (0:Level)).mp h
    simp only [List.map_nil, List.not_mem_nil, false_or] at this
    exact pivot_ne_zero this.symm
  root_top := zero_ne_one
  top := by
    intro h
    have := (comb_forks (1:Level)).mp h
    simp only [List.map_nil, List.not_mem_nil, false_or] at this
    exact pivot_ne_one this.symm
  fresh := by
    refine ⟨?_, fun z hz => ⟨(stamp_of_mem hij hz).1, fun h => ?_⟩⟩
    · rw [marksOf_snd i j hij]
      exact stampList_nodup
    · have := (comb_forks z.2).mp h
      simp only [List.map_nil, List.not_mem_nil, false_or] at this
      exact (stamp_of_mem hij hz).2.2 this
  tags_eq := marksOf_fst i j hij
  slots_top := fun z hz => (stamp_of_mem hij hz).2.1

private theorem avoid_slots {L : List (VName × Level)} {I : Labels}
    (H : CombPanel vLeft vRight pivotLevel 0 [] L I)
    {R : SKSharp.Heat.Placement.Route VName}
    (hR : R ∈ routes 0 L (historyTree vLeft vRight pivotLevel []))
    {z : Level} (hz : z ∈ R.freeSlots) :
    z ≠ 0 ∧ z ≠ pivotLevel ∧ z ≠ 1 := by
  have h1 := freeSlots_disjoint H.fresh hR hz
  have hp : pivotLevel ∈ (historyTree vLeft vRight pivotLevel []).forkNodes := history_pivot
  refine ⟨fun e => h1 (Finset.mem_insert.mpr (Or.inl e)),
    fun e => h1 (Finset.mem_insert.mpr (Or.inr (by rw [e]; exact hp))),
    fun e => CombPanel.route_top H hR (e ▸ hz)⟩

private noncomputable def slotTimes (q : Level) : Times :=
  patchTimes ({0, pivotLevel, 1} : Finset ClockLevel) id (Function.update id pivotLevel q)

private theorem slotTimes_zero (q : Level) : slotTimes q 0 = 0 := by
  unfold slotTimes
  rw [patchTimes_of_mem _ _ _ (show (0:Level) ∈ ({0, pivotLevel, 1} : Finset ClockLevel) by simp),
    Function.update_of_ne pivot_ne_zero.symm]
  rfl

private theorem slotTimes_one (q : Level) : slotTimes q 1 = 1 := by
  unfold slotTimes
  rw [patchTimes_of_mem _ _ _ (show (1:Level) ∈ ({0, pivotLevel, 1} : Finset ClockLevel) by simp),
    Function.update_of_ne pivot_ne_one.symm]
  rfl

private theorem slotTimes_pivot (q : Level) : slotTimes q pivotLevel = q := by
  unfold slotTimes
  rw [patchTimes_of_mem _ _ _ (show pivotLevel ∈ ({0, pivotLevel, 1} : Finset ClockLevel) by simp),
    Function.update_self]

private theorem assigned_slot (q : Level) (hq : q ∈ physicalInterior) :
    Assigned vLeft vRight pivotLevel (0:Level) [] (slotTimes q) := by
  refine ⟨slotTimes_zero q, slotTimes_one q, ?_, ?_⟩
  · rw [slotTimes_pivot]
    exact hq.2
  · exact comb_strict _ (by rw [slotTimes_pivot]; exact hq.1)

private noncomputable def mkRow (i j : ℕ) (hij : i ≠ j)
    (R : SKSharp.Heat.Placement.Route VName)
    (hR : R ∈ routes 0 (marksOf i j) (historyTree vLeft vRight pivotLevel []))
    (hO : OffPair R.tree pivotLevel ({i,j} : Labels)) : VRoute where
  i := i
  j := j
  diff := hij
  pivot := pivotLevel
  marks := marksOf i j
  template := combPanel_ij i j hij
  path := R
  valid := hR
  off := hO

private noncomputable def hPanel (s : Site) (i j : ℕ) (R : SKSharp.Heat.Placement.Route VName)
    (x : Times) : ℝ :=
  if StrictAt 0 (R.tree.retimeClocks x) then
    R.multiplier (CompactWeights.ofFree s.D.s (freeMeasure s.D)) x *
      pairTest s.D s.time.1 s.Q vLeft vRight (fun _ => 1) i j (R.tree.retimeClocks x)
  else 0

private theorem value_eq (s : Site) (i j : ℕ) (hij : i ≠ j)
    (R : SKSharp.Heat.Placement.Route VName)
    (hR : R ∈ routes 0 (marksOf i j) (historyTree vLeft vRight pivotLevel []))
    (hO : OffPair R.tree pivotLevel ({i,j} : Labels)) (q : Level) (hq : q ∈ physicalInterior) :
    (mkRow i j hij R hR hO).value s q =
      pairRoute s.D s.time.1 s.Q vLeft vRight (fun _ => 1) i j R (slotTimes q) := by
  have : IsFiniteMeasure (freeMeasure s.D) := by unfold freeMeasure; infer_instance
  have : IsFiniteMeasure (CompactWeights.ofFree s.D.s (freeMeasure s.D)).free := by
    show IsFiniteMeasure (freeMeasure s.D); infer_instance
  have step1 : ∀ σ : Times, (mkRow i j hij R hR hO).panel s σ q =
      hPanel s i j R (patchTimes ({0, pivotLevel, 1} : Finset ClockLevel) σ
        (Function.update id pivotLevel q)) := by
    intro σ
    simp only [VRoute.panel, VRoute.cell, Set.indicator_apply, Set.mem_inter_iff,
      Set.mem_ofPred_eq, hq, true_and, hPanel, VRoute.weight, VRoute.scalar, VRoute.physical,
      VRoute.tree, pairTest, endpointCubicTest, mkRow]
    rfl
  have hl : ∀ z ∈ R.freeSlots, z ∉ ({0, pivotLevel, 1} : Finset ClockLevel) := by
    intro z hz
    obtain ⟨h0, h1, h2⟩ := avoid_slots (combPanel_ij i j hij) hR hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h0, h1, h2⟩
  have step2 : (mkRow i j hij R hR hO).value s q =
      integrateSlots (freeMeasure s.D) (hPanel s i j R) R.freeSlots
        (patchTimes ({0, pivotLevel, 1} : Finset ClockLevel) id (Function.update id pivotLevel q)) := by
    unfold VRoute.value
    simp only [step1]
    exact integrateSlots_patch (freeMeasure s.D) (hPanel s i j R) R.freeSlots _ hl id _
  rw [step2]
  unfold pairRoute
  refine probe_congr (freeMeasure s.D) (hPanel s i j R)
    (R.panel (CompactWeights.ofFree s.D.s (freeMeasure s.D))
      (pairTest s.D s.time.1 s.Q vLeft vRight (fun _ => 1) i j))
    (fun x => x 0 = 0 ∧ x pivotLevel = q) ?_ R.freeSlots ?_ _ ?_
  · rintro x ⟨hx0, hxp⟩
    have ho : StrictAt (x 0) (((historyTree vLeft vRight pivotLevel [])).retimeClocks x) := by
      rw [hx0]
      exact comb_strict x (by rw [hxp]; exact hq.1)
    rw [panel_eq _ _ hR x ho, hx0]
    rfl
  · rintro x ⟨hx0, hxp⟩ u hu y
    obtain ⟨h0, h1, _⟩ := avoid_slots (combPanel_ij i j hij) hR hu
    exact ⟨by rw [Function.update_of_ne h0.symm]; exact hx0,
      by rw [Function.update_of_ne h1.symm]; exact hxp⟩
  · exact ⟨slotTimes_zero q, slotTimes_pivot q⟩

private theorem integrateSlots_zero_fun (ν : Measure ClockLevel) (L : List ClockLevel) (σ : Times) :
    integrateSlots ν (fun _ => (0:ℝ)) L σ = 0 := by
  induction L generalizing σ with
  | nil => rfl
  | cons u L ih => simp only [integrateSlots, ih, integral_zero]

private theorem value_zero (r : VRoute) (s : Site) (q : Level) (hq : q ∉ physicalInterior) :
    r.value s q = 0 := by
  have hz : (fun σ => r.panel s σ q) = fun _ => (0:ℝ) := by
    funext σ
    simp [VRoute.panel, VRoute.cell, hq]
  unfold VRoute.value
  rw [hz]
  exact integrateSlots_zero_fun _ _ _

private theorem offResponse_split (s : Site) (i j : ℕ) (hij : i ≠ j) (q : Level)
    (hq : q ∈ physicalInterior) :
    offResponse s.D s.time.1 s.Q vLeft vRight (fun _ => 1) i j q (jointTree (emptyTimes q)) =
      ((routes 0 (marksOf i j) (historyTree vLeft vRight pivotLevel [])).map fun R =>
        if OffPair R.tree pivotLevel ({i,j} : Labels) then
          pairRoute s.D s.time.1 s.Q vLeft vRight (fun _ => 1) i j R (slotTimes q) else 0).sum := by
  have h := offResponse_routes s.D s.time.1 s.Q (probe_atomless s) (combPanel_ij i j hij)
    (assigned_slot q hq) (fun _ => 1)
  dsimp only at h
  rw [slotTimes_pivot, retime_pair, slotTimes_pivot] at h
  exact h

private noncomputable def rowFun (i j : ℕ) (hij : i ≠ j) (R : SKSharp.Heat.Placement.Route VName) :
    List VRoute :=
  if h : R ∈ routes 0 (marksOf i j) (historyTree vLeft vRight pivotLevel []) ∧
      OffPair R.tree pivotLevel ({i,j} : Labels) then [mkRow i j hij R h.1 h.2] else []

private noncomputable def rowsFor (i j : ℕ) (hij : i ≠ j) : List VRoute :=
  (routes 0 (marksOf i j) (historyTree vLeft vRight pivotLevel [])).flatMap (rowFun i j hij)

private theorem sum_flatMap_map {α β : Type} (L : List α) (g : α → List β) (V : β → ℝ) :
    ((L.flatMap g).map V).sum = (L.map fun x => ((g x).map V).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]

private theorem rowsFor_sum (s : Site) (i j : ℕ) (hij : i ≠ j) (q : Level)
    (hq : q ∈ physicalInterior) :
    ((rowsFor i j hij).map (fun r => r.value s q)).sum =
      ((routes 0 (marksOf i j) (historyTree vLeft vRight pivotLevel [])).map fun R =>
        if OffPair R.tree pivotLevel ({i,j} : Labels) then
          pairRoute s.D s.time.1 s.Q vLeft vRight (fun _ => 1) i j R (slotTimes q) else 0).sum := by
  unfold rowsFor
  rw [sum_flatMap_map]
  congr 1
  apply List.map_congr_left
  intro R hR
  by_cases hO : OffPair R.tree pivotLevel ({i,j} : Labels)
  · have hm : rowFun i j hij R = [mkRow i j hij R hR hO] := by
      unfold rowFun
      simp [hR, hO]
    simp [hm, hO, value_eq s i j hij R hR hO q hq]
  · have hm : rowFun i j hij R = [] := by
      unfold rowFun
      simp [hO]
    simp [hm, hO]

private theorem rowsFor_length (i j : ℕ) (hij : i ≠ j) : (rowsFor i j hij).length ≤ 22^4 := by
  unfold rowsFor
  have h1 := flat_length (routes 0 (marksOf i j) (historyTree vLeft vRight pivotLevel []))
    (rowFun i j hij) 1 (fun R _ => by unfold rowFun; split_ifs <;> simp)
  have h2 := route_count 0 (marksOf i j) (historyTree vLeft vRight pivotLevel [])
  have hs : (historyTree vLeft vRight pivotLevel []).size = 3 := by
    simp [historyTree, comb_size]
  rw [marksOf_length i j hij, hs] at h2
  calc _ ≤ _ := h1
    _ ≤ (2*(3+2*4))^4 := by simpa using h2
    _ = 22^4 := by norm_num

private noncomputable def rowA (A : Labels) : List VRoute :=
  if h : A.card = 2 then
    rowsFor (combMark A) (combMark (A.erase (combMark A))) (combMark_pair h).1
  else []

private noncomputable def rowsAll : List VRoute :=
  (Finset.powersetCard 2 SKSharp.EL.pool).toList.flatMap rowA

private theorem pool_card : SKSharp.EL.pool.card = 4 := by
  simp [SKSharp.EL.pool]

private theorem rowsAll_length : rowsAll.length ≤ 6 * 22^4 := by
  unfold rowsAll
  have h1 := flat_length (Finset.powersetCard 2 SKSharp.EL.pool).toList rowA (22^4)
    (fun A _ => by
      unfold rowA
      split_ifs with h
      · exact rowsFor_length _ _ _
      · simp)
  rw [Finset.length_toList, Finset.card_powersetCard, pool_card] at h1
  calc _ ≤ _ := h1
    _ = 6 * 22^4 := by norm_num [Nat.choose]

public theorem VariationRows : SKSharp.EL.VariationRowsStatement := by
  intro s
  refine ⟨rowsAll, rowsAll_length, fun q => ?_⟩
  by_cases hq : q ∈ physicalInterior
  · have hsum : (rowsAll.map fun r => r.value s q).sum =
        ∑ A ∈ Finset.powersetCard 2 SKSharp.EL.pool,
          offResponse s.D s.time.1 s.Q vLeft vRight (fun _ => 1) (combMark A)
            (combMark (A.erase (combMark A))) q (jointTree (emptyTimes q)) := by
      unfold rowsAll
      rw [sum_flatMap_map, Finset.sum_map_toList]
      apply Finset.sum_congr rfl
      intro A hA
      have hc := (Finset.mem_powersetCard.mp hA).2
      have hA' : rowA A = rowsFor (combMark A) (combMark (A.erase (combMark A)))
          (combMark_pair hc).1 := by
        unfold rowA
        simp [hc]
      rw [hA', rowsFor_sum s _ _ (combMark_pair hc).1 q hq,
        offResponse_split s _ _ (combMark_pair hc).1 q hq]
    have halpha : s.Q.alpha = incidentVariance s.D :=
      SKSharp.Heat.CompactRow.ofTrial_alpha s.D s.hm s.size s.time (WeakClock.of_upper s.clock)
    have hterm : s.term 3 q = combZeroCurrent s.D s.time.1 s.Q vLeft vRight (fun _ => 1)
        (jointTree (emptyTimes q)) q SKSharp.EL.pool := rfl
    rw [Set.indicator_of_mem hq, hsum, hterm]
    unfold combZeroCurrent poolAverage
    rw [halpha, pool_card]
    norm_num [Nat.choose]
  · rw [Set.indicator_of_notMem hq]
    have hz : (rowsAll.map fun r => r.value s q).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
      exact value_zero r s q hq
    rw [hz]
    simp

end

end SKSharp.EarlyLong.Proofs
