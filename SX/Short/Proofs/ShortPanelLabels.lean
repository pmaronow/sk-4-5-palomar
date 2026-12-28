module
public import SX.Short.Statements.Panel
import ShortThermalWarpNames
import HeatCubicPrescribedPanel
import HeatCubicTrialFamily
import ShortMixedStampedRun

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open Heat Heat.CompactShape Heat.Placement Heat.Sites Heat.MarkedNames Heat.CompactTree
open Heat.SKRow.Schedule Cavity Scalar Thermal
open scoped Classical

noncomputable section

private theorem cumulant_map (e : ℕ ↪ ℕ) (m : ScalarMoment) (A : Labels) :
    cumulant m (A.map e) = cumulant (fun b U => m b (U.map e)) A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    let E := (Finset.mapEmbedding e).toEmbedding
    have hP : (A.map e).powerset = A.powerset.map E := by
      have h := @Finset.powerset_image ℕ A ℕ inferInstance (e : ℕ → ℕ)
      rw [Finset.map_eq_image E]
      change (A.map e).powerset = A.powerset.image (fun S => S.map e)
      simpa only [← Finset.map_eq_image e] using h
    rw [cumulant_eq m, cumulant_eq (fun b U => m b (U.map e)) A, hP]
    change _ - ∑ S ∈ (A.powerset.map E).erase (E A), _ = _
    rw [← Finset.map_erase, Finset.sum_map]
    congr 1
    apply Finset.sum_congr rfl
    intro S hS
    have hs := Finset.mem_erase.mp hS
    change cumulant m (S.map e) * m false (A.map e \ S.map e) = _
    rw [ih S (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hs.2, hs.1⟩),
      Finset.map_sdiff]

private def renameMarks {O : Type} (e : ℕ ↪ ℕ) : Name O → Name O :=
  Sum.map id (fun z => (e z.1,z.2))

private theorem renameMarks_injective {O : Type} (e : ℕ ↪ ℕ) :
    Function.Injective (renameMarks (O := O) e) := by
  rintro (x | ⟨i,b⟩) (y | ⟨j,d⟩) h
  · exact h
  · cases h
  · cases h
  · have hh : e i = e j ∧ b = d := Prod.mk.inj (Sum.inr.inj h)
    rw [e.injective hh.1, hh.2]

private theorem lastPart_map {O : Type} (e : ℕ ↪ ℕ) (L : (O → Bool) → ℝ)
    (b : Bool) (A : Labels) (w : Name O → Bool) :
    lastPart L b (A.map e) w = lastPart L b A (w ∘ renameMarks e) := by
  unfold lastPart
  rw [Finset.prod_map]
  rfl

private theorem scalarFactor_map {O : Type} {n : ℕ} (e : ℕ ↪ ℕ) (Q : CompactRow n)
    (μ : Paper.ParisiMeasure) (L : (O → Bool) → ℝ) (A : Labels)
    (U : CompactTree (Name O)) (hU : U.labels.Nodup) :
    scalarFactor Q μ L (A.map e) (U.rename (renameMarks e)) = scalarFactor Q μ L A U := by
  unfold scalarFactor
  rw [cumulant_map]
  apply cumulant_congr
  intro b B _
  rw [m_named, m_named, CompactTree.restore_rename]
  have hn : (Rearranged.restore Q.levelClock 0 U).labels.Nodup := by
    rwa [CompactTree.restore_labels]
  simpa only [lastPart_map, Function.comp_def] using
    (CompactTree.namedEval_rename_on_range Q.scalarModel (μ.map Q.levelClock) Q.floor
      (Rearranged.restore Q.levelClock 0 U) (renameMarks e) (renameMarks_injective e) hn
      (fun w => lastPart L b B (fun x => w x 0)))

private theorem fluctuation_map {O : Type} (D : Trial) (e : ℕ ↪ ℕ) (i : ℕ)
    (U : CompactTree (Name O)) (w : Name O → Configuration D.N) :
    markedFluctuation D (e i) (U.rename (renameMarks e)) w =
      markedFluctuation D i U (w ∘ renameMarks e) := by
  have hs := CompactTree.shareLeaf_rename (renameMarks e) (renameMarks_injective e) U
    (mark i false) (mark i true)
  have hl := CompactTree.sharedLevel_rename (renameMarks e) (renameMarks_injective e) U
    (mark i false) (mark i true)
  change (U.rename (renameMarks e)).shareLeaf (mark (e i) false) (mark (e i) true) ↔ _ at hs
  change (U.rename (renameMarks e)).sharedLevel (mark (e i) false) (mark (e i) true) = _ at hl
  simp only [markedFluctuation, hs, hl]
  rfl

private theorem productMoment_map {O : Type} (D : Trial) (ht : 0 < D.ρ) (e : ℕ ↪ ℕ)
    (G : (O → Configuration D.N) → ℝ) (A : Labels) (U : CompactTree (Name O))
    (hU : U.labels.Nodup) :
    productMoment D ht G (A.map e) (U.rename (renameMarks e)) = productMoment D ht G A U := by
  unfold productMoment
  have he (w : Name O → Configuration D.N) :
      G (old w) * ∏ i ∈ A.map e, markedFluctuation D i (U.rename (renameMarks e)) w =
        G (old (w ∘ renameMarks e)) * ∏ i ∈ A, markedFluctuation D i U (w ∘ renameMarks e) := by
    rw [Finset.prod_map]
    simp only [fluctuation_map]
    rfl
  rw [funext he]
  exact CompactTree.namedEval_rename_on_range _ _ _ U (renameMarks e) (renameMarks_injective e) hU
    (fun w => G (old w) * ∏ i ∈ A, markedFluctuation D i U w)

private theorem match_tags (A B : Labels) (hcard : B.card = A.card)
    (hB : B ⊆ Finset.range 5) :
    ∃ e : ℕ ↪ ℕ, A.map e = B ∧ A.toList.map e = B.toList := by
  have hlen : B.toList.length = A.toList.length := by simpa only [Finset.length_toList]
  let atIndex (i : ℕ) (hi : i ∈ A.toList) : ℕ :=
    B.toList[A.toList.idxOf i]'(hlen ▸ List.idxOf_lt_length_of_mem hi)
  let f (i : ℕ) : ℕ := if hi : i ∈ A.toList then atIndex i hi else 5 + i
  have hsmall {i : ℕ} (hi : i ∈ A.toList) : f i < 5 := by
    rw [show f i = atIndex i hi from dite_eq_left hi]
    exact Finset.mem_range.mp (hB (Finset.mem_toList.mp (List.getElem_mem _)))
  have hlarge {i : ℕ} (hi : i ∉ A.toList) : f i = 5 + i := dite_eq_right hi
  have hf : Function.Injective f := by
    intro i j h
    by_cases hi : i ∈ A.toList <;> by_cases hj : j ∈ A.toList
    · have hidx : A.toList.idxOf i = A.toList.idxOf j := by
        apply (B.nodup_toList.getElem_inj).mp
        simpa only [f, dite_eq_left hi, dite_eq_left hj, atIndex] using h
      have hi' := List.idxOf_lt_length_of_mem hi
      calc
        i = A.toList[A.toList.idxOf i]'hi' := (List.getElem_idxOf hi').symm
        _ = j := by simp only [hidx, List.getElem_idxOf]
    · have := hsmall hi
      rw [hlarge hj] at h
      omega
    · have := hsmall hj
      rw [hlarge hi] at h
      omega
    · rw [hlarge hi, hlarge hj] at h
      omega
  let e : ℕ ↪ ℕ := ⟨f,hf⟩
  have he : A.toList.map e = B.toList := by
    apply List.ext_getElem
    · rw [List.length_map, hlen]
    · intro i hi hj
      rw [List.getElem_map]
      have hi' : A.toList[i]'(by simpa only [List.length_map] using hi) ∈ A.toList := List.getElem_mem _
      change f _ = _
      rw [show f _ = atIndex _ hi' from dite_eq_left hi']
      unfold atIndex
      congr 1
      exact A.nodup_toList.idxOf_getElem i _
  refine ⟨e, Finset.ext fun j => ?_, he⟩
  rw [Finset.mem_map, ← Finset.mem_toList, ← he, List.mem_map]
  simp only [Finset.mem_toList]

private theorem tags_map {O : Type} {A B : Labels} (e : ℕ ↪ ℕ)
    (he : A.toList.map e = B.toList) :
    (tags (marks (O := O)) A).map (renameMarks e) = tags marks B := by
  unfold tags
  rw [← he, List.flatMap_map, List.map_flatMap]
  rfl

private theorem response_map {O : Type} [Fintype O] {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
    (T : CompactTree (Name O)) (hT : T.labels = (active (O := O) ∅).val)
    (A B : Labels) (e : ℕ ↪ ℕ) (hA : A.map e = B) (he : A.toList.map e = B.toList) :
    productResponse D ht Q G L T B = productResponse D ht Q G L T A := by
  have hfix : T.rename (renameMarks e) = T := by
    apply CompactTree.rename_eq_self
    intro x hx
    rcases x with x | ⟨i,b⟩
    · rfl
    · rw [hT, Finset.mem_val] at hx
      exact False.elim (Finset.notMem_empty i ((active_mark ∅ i b).mp hx))
  unfold productResponse
  rw [← tags_map e he, ← hfix, CompactTree.run_rename, hfix]
  apply CompactTree.run_labels
  intro U hU
  have hn : U.labels.Nodup := by
    rw [hU, hT, tags_labels]
    exact (active A).nodup
  rw [← hA, scalarFactor_map _ _ _ _ _ _ hn, productMoment_map _ _ _ _ _ _ hn]

private theorem pool_term {h n a : ℕ} (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    (G : JointTest h D.N) (T : CompactTree (Name (JointName h)))
    (hT : T.labels = (active (O := JointName h) ∅).val) (ha : a ≤ 5) :
    combTaylorTerm D ht Q (none,false) (none,true) G T shortTiePool a =
      (Q.alpha/2)^a / (a.factorial : ℝ) *
        productResponse D ht Q G (pair (none,false) (none,true)) T (Finset.range a) := by
  have hn : a ≤ shortTiePool.card := by simpa [shortTiePool] using ha
  let P := productResponse D ht Q G (pair (none,false) (none,true)) T (Finset.range a)
  have he : poolAverage shortTiePool a (fun B => (Q.alpha/2)^B.card *
      productResponse D ht Q G (pair (none,false) (none,true)) T B) = (Q.alpha/2)^a * P := by
    unfold poolAverage
    rw [Finset.sum_congr rfl (g := fun _ => (Q.alpha/2)^a * P)]
    · exact poolAverage_const shortTiePool hn _
    · intro B hB
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hB
      obtain ⟨e, hmap, hlist⟩ := match_tags (Finset.range a) B (by simpa) hsub
      dsimp only
      rw [hcard, response_map D ht Q G _ T hT _ _ e hmap hlist]
  rw [combTaylorTerm, he]
  unfold P
  ring

private theorem slots_agree_outside (ν : Measure ClockLevel) (us : List ClockLevel) (σ : Times) :
    SlotsAE ν (fun τ => ∀ q ∉ us, τ q = σ q) us σ := by
  apply SlotsAE.if_invariant us σ _ (fun _ _ => rfl)
  intro u hu τ r h q hq
  have hne : q ≠ u := by
    intro he
    exact hq (he.symm ▸ hu)
  rw [Function.update_of_ne hne]
  exact h q hq

mutual
  private theorem weak_step {X : Type} (σ : Times) (x : X) (u a : ClockLevel)
      (T : CompactTree X) {s : Step (CompactTree X)} (hs : s ∈ steps x u a T)
      (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (ha : s.draw.Allows σ) :
      Deletion.Ordered (σ a) (s.result.retimeClocks σ) := by
    cases T with
    | leaf M =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · trivial
      · exact ⟨ha.1.le, trivial, trivial, trivial⟩
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with ⟨s, hs, rfl⟩ | rfl | rfl
      · exact ⟨hT.1, weak_forest_step σ x u p cs hs hT.2 ha⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · exact ⟨ha.1.le, ⟨ha.2.le, hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem weak_forest_step {X : Type} (σ : Times) (x : X) (u a : ClockLevel)
      (cs : CompactForest X) {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u a cs)
      (hT : Deletion.OrderedForest (σ a) (cs.retimeClocks σ)) (ha : s.draw.Allows σ) :
      Deletion.OrderedForest (σ a) (s.result.retimeClocks σ) := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact ⟨weak_step σ x u a T hs hT.1 ha, hT.2⟩
      · exact ⟨hT.1, weak_forest_step σ x u a cs hs hT.2 ha⟩
  termination_by structural cs
end

private theorem weak_route {X : Type} (σ : Times) {a : ClockLevel}
    {l : List (X × ClockLevel)} {T : CompactTree X} {R : Route X} (hR : R ∈ routes a l T)
    (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (ha : R.allowed σ) :
    Deletion.Ordered (σ a) (R.tree.retimeClocks σ) := by
  induction l generalizing T R with
  | nil =>
    obtain rfl : R = ⟨[],T⟩ := by simpa only [routes, List.mem_singleton] using hR
    exact hT
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [routes] at hR
    obtain ⟨s,hs,hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hR
    exact ih (R := r) hr (weak_step σ x u a T hs hT (ha _ (List.mem_cons_self ..)))
      (fun d hd => ha d (List.mem_cons_of_mem _ hd))

private theorem run_weak_congr {X : Type} (w : CompactWeights) (a : ClockLevel)
    (l : List X) (T : CompactTree X) (hT : Deletion.Ordered a T) {f g : CompactTree X → ℝ}
    (he : ∀ U, Deletion.Ordered a U → f U = g U) : T.run w a l f = T.run w a l g := by
  induction l generalizing T with
  | nil => exact he T hT
  | cons x l ih =>
    rw [CompactTree.run, CompactTree.run]
    exact Deletion.choice_order w x a T hT _ _ (fun U hU => ih U hU)

private theorem run_panels_weak {X : Type} {w : CompactWeights} [IsFiniteMeasure w.free]
    {A M : ℝ} (hw : w.Bounded A M) (hL : Measurable w.left) (hR : Measurable w.right)
    {f g : CompactTree X → ℝ} (he : ∀ U, Deletion.Ordered 0 U → f U = g U)
    (hg : TreeTestMeasurable (fun _ : Unit => g)) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ U, ‖g U‖ ≤ C)
    {a : ClockLevel} {l : List (X × ClockLevel)} {T : CompactTree X} (h : Unused a T l)
    (σ : Times) (h0 : σ a = 0) (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) :
    (T.retimeClocks σ).run w (σ a) (l.map Prod.fst) f =
      ((routes a l T).map (fun R => integrateSlots w.free (R.panel w f) R.freeSlots σ)).sum := by
  have he' (U : CompactTree X) (hU : Deletion.Ordered (σ a) U) := he U (h0 ▸ hU)
  rw [run_weak_congr w (σ a) (l.map Prod.fst) _ hT he', run_panels hw hL hR hg hC hb h σ]
  congr 1
  apply List.map_congr_left
  intro R hr
  apply SlotsAE.integrateSlots_congr
  refine SlotsAE.mono _ _ (slots_agree_outside w.free R.freeSlots σ) ?_
  intro τ hτ
  have hfree (q : ClockLevel) (hq : q ∈ insert a T.forkNodes) : q ∉ R.freeSlots :=
    fun hs => freeSlots_disjoint h hr hs hq
  have hroot : τ a = σ a := hτ a (hfree a (Finset.mem_insert_self ..))
  have htree : T.retimeClocks τ = T.retimeClocks σ :=
    T.retime_congr_forkNodes _ _ (fun q hq => hτ q (hfree q (Finset.mem_insert_of_mem hq)))
  by_cases ha : R.allowed τ
  · have hord : Deletion.Ordered (τ a) (T.retimeClocks τ) := by rwa [hroot, htree]
    have hRord := weak_route τ hr hord ha
    rw [hroot, h0] at hRord
    unfold Route.panel
    rw [he _ hRord]
  · simp [Route.panel, R.factor_eq, ha]

private def payoff {O : Type} {n : ℕ} (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ) (A : Labels)
    (U : CompactTree (Name O)) : ℝ :=
  scalarFactor Q D.profile.val L A U * productMoment D ht G A U

private def avoidsObserved {O : Type} (A : Labels) (ps : List Level)
    (U : CompactTree (Name O)) : Prop :=
  ∀ i ∈ A, U.sharedLevel (mark i false) (mark i true) ∉ ps

private theorem avoids_measurable {O : Type} (A : Labels) (ps : List Level)
    (S : CompactShape (Name O)) :
    MeasurableSet {p : Unit × clocks S | avoidsObserved A ps (CompactShape.realize S p.2)} := by
  let _ := clockBorel S
  have he : {p : Unit × clocks S | avoidsObserved A ps (CompactShape.realize S p.2)} =
      ⋂ i ∈ A, ((fun p : Unit × clocks S =>
        (CompactShape.realize S p.2).sharedLevel (mark i false) (mark i true)) ⁻¹'
        (↑ps.toFinset : Set Level))ᶜ := by
    ext p
    simp only [avoidsObserved, mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_preimage,
      Finset.mem_coe, List.mem_toFinset]
  rw [he]
  exact Finset.measurableSet_biInter _ fun i _ =>
    (ps.toFinset.finite_toSet.measurableSet.preimage
      ((continuous_sharedLevel (mark i false) (mark i true) S).measurable.comp measurable_snd)).compl

private theorem endpoint_weak {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (A : Labels) (U : CompactTree (Name O))
    (ho : Deletion.Ordered 0 U) : endpointProductMoment D ht id G A U = productMoment D ht G A U := by
  let S := (shapeOf U).1
  let q := (shapeOf U).2
  have he : CompactShape.realize S q = U := realize_shapeOf U
  have hc : clockOrdered 0 S q := Sites.forward 0 U ho
  conv_lhs => rw [← he, endpointProductMoment, endpointValue_ordered _ _ _ _ _ _ _ hc, mapClocks_id]
  conv_rhs => rw [productMoment, ← he, CompactTree.namedEval_realize]
  rfl

private theorem expand_payoff {O : Type} [Fintype O] {n : ℕ} (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ) (hL : ∀ z, |L z| ≤ 1)
    (hν : ∀ p, freeMeasure D {p} = 0) (A : Labels) (ps : List Level)
    {T : CompactTree (Name O)} {l : List (Name O × ClockLevel)} (hu : Unused 0 T l)
    (σ : Times) (h0 : σ 0 = 0) (hT : Deletion.Ordered (σ 0) (T.retimeClocks σ)) :
    let w := CompactWeights.ofFree D.s (freeMeasure D)
    let F := fun U => if avoidsObserved A ps U then payoff D ht Q G L A U else 0
    (T.retimeClocks σ).run w (σ 0) (l.map Prod.fst) F =
      ((routes 0 l T).map (fun R => integrateSlots w.free (R.panel w F) R.freeSlots σ)).sum := by
  intro w F
  let _ := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure (CompactWeights.ofFree D.s (freeMeasure D)).free := freeMeasure_finite_reserve D
  have hw := CompactWeights.ofFree_bounded D.s (freeMeasure D)
  have hm := ofFree_continuous D.s hν
  let J := endpointCubicTest D ht Q id G L A
  let H := fun U => if avoidsObserved A ps U then J U else 0
  have he (U) (ho : Deletion.Ordered 0 U) : F U = H U := by
    simp only [F,H,J,payoff,endpointCubicTest,endpoint_weak D ht G A U ho]
  have hJ : TreeTestMeasurable (fun _ : Unit => J) :=
    endpointCubicTest_measurable D ht Q id measurable_id (fun _ : Unit => G)
      (fun _ => measurable_const) L hL A
  have hH : TreeTestMeasurable (fun _ : Unit => H) := fun S =>
    (hJ S).ite (avoids_measurable A ps S) measurable_const
  obtain ⟨C,hC,hG⟩ := finite_bound G
  have hb (U) : ‖H U‖ ≤ cumulantBound A * (C * (2:ℝ)^A.card) := by
    unfold H
    split
    · exact endpointCubicTest_bound D ht Q id zero_le_two hC (fun _ h => h) G hG L hL A U
    · rw [norm_zero]
      positivity
  have hb₀ : 0 ≤ cumulantBound A * (C * (2:ℝ)^A.card) := by positivity
  exact run_panels_weak hw hm.1.measurable hm.2.measurable he hH hb₀ hb hu σ h0 hT

private theorem free_atomless {D : Trial} (hG : VarianceClockGeometry D)
    (hmass : VarianceClockMassTransport D) (q : Level) : freeMeasure D {q} = 0 := by
  obtain ⟨_, _, _, ⟨e, he⟩, hmono, _⟩ := hG
  have hm : Measurable (varianceMap D) := by
    rw [← funext he]
    exact e.continuous.measurable
  have ha := hmass.2.2.2.2.2.1 (varianceMap D q)
  rw [imageFreeMeasure, Measure.map_apply hm (measurableSet_singleton _)] at ha
  have hs : varianceMap D ⁻¹' {varianceMap D q} = {q} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, hmono.injective.eq_iff]
  rwa [hs] at ha

private theorem fold_stamp_unchanged {I : Type} (v t : I → Level) (l : List I) (σ : Times)
    {q : Level} (hq : ∀ i ∈ l, q ≠ v i) :
    (l.foldl (fun τ i => Function.update τ (v i) (t i)) σ) q = σ q := by
  induction l generalizing σ with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih _ (fun j hj => hq j (List.mem_cons_of_mem _ hj)),
      Function.update_of_ne (hq i (List.mem_cons_self ..))]

private theorem fold_stamp_written {I : Type} (v t : I → Level) (hv : Function.Injective v)
    (l : List I) (σ : Times) (hn : l.Nodup) {i : I} (hi : i ∈ l) :
    (l.foldl (fun τ j => Function.update τ (v j) (t j)) σ) (v i) = t i := by
  induction l generalizing σ with
  | nil => cases hi
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hi with rfl | hi
    · have hh (k : I) (hk : k ∈ l) : v i ≠ v k := by
        intro he
        exact hj ((hv he).symm ▸ hk)
      rw [List.foldl_cons, fold_stamp_unchanged v t l _ hh, Function.update_self]
    · exact ih _ hl hi

private theorem fold_stamp_update {I : Type} (v t : I → Level) (l : List I) (σ : Times)
    {q : Level} (r : Level) (hq : ∀ i ∈ l, q ≠ v i) :
    l.foldl (fun τ i => Function.update τ (v i) (t i)) (Function.update σ q r) =
      Function.update (l.foldl (fun τ i => Function.update τ (v i) (t i)) σ) q r := by
  induction l generalizing σ with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [Function.update_comm (hq i (List.mem_cons_self ..)),
      ih _ (fun j hj => hq j (List.mem_cons_of_mem _ hj))]

private theorem panel_v_interior {h a : ℕ} (c : ShortPanel h a) (i : Fin h) :
    c.v i ∈ Ioo (0:Level) 1 :=
  c.interior _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

private theorem panel_p_interior {h a : ℕ} (c : ShortPanel h a) : c.p ∈ Ioo (0:Level) 1 :=
  c.interior _ (by simp)

private theorem clock_v {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) (i : Fin h) :
    c.clock t σ (c.v i) = t.1 i := by
  have hlt := List.pairwise_append.mp c.ordered
  have hv : Function.Injective c.v := by
    intro j k hjk
    rcases lt_trichotomy j k with h | rfl | h
    · exact False.elim ((List.pairwise_ofFn.mp hlt.1 h).ne hjk)
    · rfl
    · exact False.elim ((List.pairwise_ofFn.mp hlt.1 h).ne hjk.symm)
  have hp : c.v i ≠ c.p := (hlt.2.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _ (by simp)).ne
  simp only [ShortPanel.clock, Function.update_of_ne (panel_v_interior c i).2.ne,
    Function.update_of_ne (panel_v_interior c i).1.ne', Function.update_of_ne hp]
  exact fold_stamp_written c.v t.1 hv _ _ (List.nodup_finRange _) (by simp)

private theorem clock_p {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ c.p = t.2 := by
  simp only [ShortPanel.clock, Function.update_of_ne (panel_p_interior c).2.ne,
    Function.update_of_ne (panel_p_interior c).1.ne', Function.update_self]

private theorem clock_zero {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ 0 = 0 := by
  simp only [ShortPanel.clock, Function.update_of_ne (show (0:Level) ≠ 1 from zero_ne_one),
    Function.update_self]

private theorem clock_one {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ 1 = 1 := by simp only [ShortPanel.clock, Function.update_self]

private theorem clock_update {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times)
    {q : Level} (r : Level) (h0 : q ≠ 0) (h1 : q ≠ 1) (hp : q ≠ c.p)
    (hv : ∀ i, q ≠ c.v i) :
    c.clock t (Function.update σ q r) = Function.update (c.clock t σ) q r := by
  simp only [ShortPanel.clock, fold_stamp_update c.v t.1 _ σ r (fun i _ => hv i),
    Function.update_comm (β := fun _ : Level => Level) hp r t.2,
    Function.update_comm (β := fun _ : Level => Level) h0 r 0,
    Function.update_comm (β := fun _ : Level => Level) h1 r 1]

private theorem comb_retime {X : Type} (γ : Times) (x y : X) (p : Level) (B : Observations X) :
    (combTree x y p B).retimeClocks γ = combTree x y (γ p) (B.map fun z => (γ z.1,z.2)) := by
  induction B with
  | nil => rfl
  | cons z B ih =>
    obtain ⟨q,x',y'⟩ := z
    simp only [comb_cons, List.map_cons, CompactTree.retimeClocks, CompactForest.retimeClocks,
      retimeTwig, ih]

private theorem initial_retime {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    (jointTree (c.v,c.p)).retimeClocks (c.clock t σ) = jointTree t := by
  unfold jointTree
  rw [comb_retime, clock_p]
  congr 1
  simp only [jointPast, List.map_ofFn, Function.comp_def, clock_v]

private theorem comb_weak {X : Type} (x y : X) (p a : Level) (B : Observations X)
    (h : (a :: (B.map Prod.fst ++ [p])).Pairwise (· ≤ ·)) :
    Deletion.Ordered a (combTree x y p B) := by
  induction B generalizing a with
  | nil =>
    exact ⟨(List.pairwise_cons.mp h).1 p (by simp), trivial, trivial, trivial⟩
  | cons z B ih =>
    obtain ⟨q,b,d⟩ := z
    rw [comb_cons]
    simp only [List.map_cons, List.cons_append] at h
    exact ⟨(List.pairwise_cons.mp h).1 q (List.mem_cons_self ..), trivial, trivial,
      ih q (List.pairwise_cons.mp h).2, trivial⟩

private theorem joint_weak {D : Trial} {h : ℕ} {t : JointTimes h}
    (ht : t ∈ jointDomain D h (· ≤ ·)) : Deletion.Ordered 0 (jointTree t) := by
  apply comb_weak
  have hp : (jointPast t.1).map Prod.fst = List.ofFn t.1 := by
    rw [jointPast, List.map_ofFn]
    rfl
  rw [hp, List.pairwise_cons]
  exact ⟨fun q _ => q.property.1, ht.1⟩

private theorem joint_forks {h : ℕ} (t : JointTimes h) (q : Level) :
    q ∈ (jointTree t).forkNodes ↔ q ∈ List.ofFn t.1 ++ [t.2] := by
  simp only [jointTree, comb_forks, jointPast, List.map_ofFn, List.mem_append,
    List.mem_singleton]
  rfl

private theorem clock_update_free {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h}
    (hR : R ∈ c.rs) (t : JointTimes h) {q : Level} (hq : q ∈ R.freeSlots) (σ : Times) (r : Level) :
    c.clock t (Function.update σ q r) = Function.update (c.clock t σ) q r := by
  have hf := freeSlots_disjoint c.valid.fresh hR hq
  have hnot : q ∉ List.ofFn c.v ++ [c.p] := fun h =>
    hf (Finset.mem_insert_of_mem ((joint_forks (c.v,c.p) q).mpr h))
  refine clock_update c t σ r (fun e => hf (Finset.mem_insert.mpr (.inl e)))
    (fun e => c.valid.route_top hR (e ▸ hq)) ?_ ?_
  · intro e
    exact hnot (List.mem_append_right _ (List.mem_singleton.mpr e))
  · intro i e
    exact hnot (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,e.symm⟩))

private theorem integrate_clock (ν : Measure ClockLevel) (F : Times → ℝ) (l : List ClockLevel)
    (γ : Times → Times) (h : ∀ u ∈ l, ∀ σ r, γ (Function.update σ u r) = Function.update (γ σ) u r)
    (σ : Times) : integrateSlots ν F l (γ σ) = integrateSlots ν (F ∘ γ) l σ := by
  induction l generalizing σ with
  | nil => rfl
  | cons u l ih =>
    simp only [integrateSlots]
    apply integral_congr_ae
    exact .of_forall fun r => by
      change integrateSlots ν F l (Function.update (γ σ) u r) =
        integrateSlots ν (F ∘ γ) l (Function.update σ u r)
      rw [← h u (List.mem_cons_self ..), ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

section Panel

variable {s : ShortScope} {n h a : ℕ} {x : ShortCase s n}

private abbrev panelPayoff (f : ShortFrame x) (G : JointTest h x.D.N) (a : ℕ) :=
  payoff x.D f.ht.1 f.Q G (pair (none,false) (none,true)) (Finset.range a)

private theorem expand_panel (f : ShortFrame x) (c : ShortPanel h a)
    {t : JointTimes h} (ht : t ∈ jointDomain x.D h (· ≤ ·)) (G : JointTest h x.D.N)
    (ps : List Level) (hν : ∀ p, freeMeasure x.D {p} = 0) :
    let w := CompactWeights.ofFree x.D.s (freeMeasure x.D)
    let F := fun U => if avoidsObserved (Finset.range a) ps U then panelPayoff f G a U else 0
    (jointTree t).run w 0 (tags marks (Finset.range a)) F =
      (c.rs.map (fun R => integrateSlots (freeMeasure x.D) (R.panel w F) R.freeSlots (c.clock t id))).sum := by
  intro w F
  have ho : Deletion.Ordered ((c.clock t id) 0) ((jointTree (c.v,c.p)).retimeClocks (c.clock t id)) := by
    rw [clock_zero, initial_retime]
    exact joint_weak ht
  have he := expand_payoff x.D f.ht.1 f.Q G (pair (none,false) (none,true))
    (fun z => (pair_abs _ _ z).le) hν (Finset.range a) ps c.valid.fresh
    (c.clock t id) (clock_zero c t id) ho
  change ((jointTree (c.v,c.p)).retimeClocks (c.clock t id)).run w ((c.clock t id) 0)
    (c.tags.map Prod.fst) F = _ at he
  rw [initial_retime, clock_zero, c.valid.tags_eq] at he
  exact he

private theorem panel_to_term (f : ShortFrame x) (c : ShortPanel h a) (t : JointTimes h)
    (G : JointTest h x.D.N) (R : ShortRoute h) (hR : R ∈ c.rs) :
    integrateSlots (freeMeasure x.D)
      (R.panel (.ofFree x.D.s (freeMeasure x.D)) (panelPayoff f G a)) R.freeSlots (c.clock t id) =
      c.term f R t G := by
  rw [integrate_clock _ _ _ _ (fun q hq σ r => clock_update_free c hR t hq σ r)]
  unfold ShortPanel.term
  congr 1
  funext τ
  simp only [Function.comp_apply, Route.panel, panelPayoff, payoff, ShortPanel.coeff,
    ShortPanel.phys, ShortPanel.tree]
  rw [mul_assoc]

private theorem payoff_dead (f : ShortFrame x) (c : ShortPanel h a) (G : JointTest h x.D.N)
    (R : ShortRoute h) (hl : ¬ c.live R) (τ : Times) :
    panelPayoff f G a (R.tree.retimeClocks τ) = 0 := by
  unfold ShortPanel.live at hl
  push Not at hl
  obtain ⟨i,hi,hs⟩ := hl
  unfold panelPayoff payoff
  rw [productMoment_shareLeaf_zero _ _ _ _ _ hi ((retime_shareLeaf τ _ _ _).mpr hs), mul_zero]

private theorem full_panel (f : ShortFrame x) (c : ShortPanel h a) (t : JointTimes h)
    (G : JointTest h x.D.N) (R : ShortRoute h) (hR : R ∈ c.rs) :
    integrateSlots (freeMeasure x.D)
      (R.panel (.ofFree x.D.s (freeMeasure x.D)) (panelPayoff f G a)) R.freeSlots (c.clock t id) =
      if c.live R then c.term f R t G else 0 := by
  by_cases hl : c.live R
  · rw [ite_eq_left hl, panel_to_term f c t G R hR]
  · let _ := freeMeasure_finite_reserve x.D
    have he : R.panel (.ofFree x.D.s (freeMeasure x.D)) (panelPayoff f G a) = fun _ => 0 := by
      funext τ
      simp only [Route.panel, payoff_dead f c G R hl τ, mul_zero]
    simp only [he, integrateSlots_constant, mul_zero, ite_eq_right hl]

private theorem slots_avoid_observed {ν : Measure ClockLevel} (hν : ∀ p, ν {p} = 0)
    (us ps : List Level) (σ : Times) : SlotsAE ν (fun τ => ∀ q ∈ us, τ q ∉ ps) us σ := by
  have he := SlotsAE.forall_list us us σ (ν := ν) (fun τ q => ∀ p ∈ ps, τ q ≠ p)
    (fun q hq => SlotsAE.forall_list ps us σ (fun τ p => τ q ≠ p)
      (fun p _ => SlotsAE.avoid_fixed hν us σ q p hq))
  exact SlotsAE.mono _ _ he (fun τ ht q hq h => ht q hq _ h rfl)

private theorem fresh_gate_agrees (c : ShortPanel h a) (t : JointTimes h) (R : ShortRoute h)
    (hR : R ∈ c.rs) (hl : c.live R) (τ : Times) (h1 : τ 1 = 1)
    (hOld : ∀ q ∉ R.freeSlots, τ q = c.clock t id q)
    (hNew : ∀ q ∈ R.freeSlots, τ q ∉ List.ofFn t.1 ++ [t.2]) :
    avoidsObserved (Finset.range a) (List.ofFn t.1 ++ [t.2]) (R.tree.retimeClocks τ) ↔ c.allFree R := by
  have hlabels := c.valid.route_labels hR
  have hn : R.tree.labels.Nodup := by rw [hlabels]; exact (active _).nodup
  have hm (i : ℕ) (hi : i ∈ Finset.range a) (b : Bool) : mark i b ∈ R.tree.labels := by
    rw [hlabels, Finset.mem_val]
    exact (active_mark _ _ _).mpr hi
  have old_mem (q : Level) (hq : q ∈ (jointTree (c.v,c.p)).forkNodes) :
      c.clock t id q ∈ List.ofFn t.1 ++ [t.2] := by
    rcases List.mem_append.mp ((joint_forks (c.v,c.p) q).mp hq) with hv | hp
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      rw [clock_v]
      exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · obtain rfl := List.mem_singleton.mp hp
      rw [clock_p]
      exact List.mem_append_right _ (List.mem_singleton_self _)
  unfold avoidsObserved ShortPanel.allFree
  simp only [retime_sharedLevel τ h1]
  constructor
  · intro hg i hi
    let q := R.tree.sharedLevel (mark i false) (mark i true)
    by_contra hq
    have hFork : q ∈ R.tree.forkNodes := sharedLevel_mem hn (hm i hi false) (hm i hi true) (hl i hi)
    have hs := ((route_has_slot hR q).mp hFork).resolve_left hq
    have hh := old_mem q hs
    exact hg i hi (by rwa [hOld q hq])
  · intro hfree i hi
    exact hNew _ (hfree i hi)

private theorem fresh_panel (f : ShortFrame x) (c : ShortPanel h a) (t : JointTimes h)
    (G : JointTest h x.D.N) (R : ShortRoute h) (hR : R ∈ c.rs)
    (hν : ∀ p, freeMeasure x.D {p} = 0) :
    let w := CompactWeights.ofFree x.D.s (freeMeasure x.D)
    let F := fun U => if avoidsObserved (Finset.range a) (List.ofFn t.1 ++ [t.2]) U
      then panelPayoff f G a U else 0
    integrateSlots (freeMeasure x.D) (R.panel w F) R.freeSlots (c.clock t id) =
      if c.live R ∧ c.allFree R then c.term f R t G else 0 := by
  intro w F
  let _ := freeMeasure_finite_reserve x.D
  let K := c.live R ∧ c.allFree R
  let H := fun τ => if K then R.panel w (panelPayoff f G a) τ else 0
  have he : integrateSlots (freeMeasure x.D) (R.panel w F) R.freeSlots (c.clock t id) =
      integrateSlots (freeMeasure x.D) H R.freeSlots (c.clock t id) := by
    apply SlotsAE.integrateSlots_congr
    refine SlotsAE.mono _ _ (SlotsAE.and _ _ (slots_agree_outside (freeMeasure x.D) _ _)
      (slots_avoid_observed hν R.freeSlots (List.ofFn t.1 ++ [t.2]) (c.clock t id))) ?_
    intro τ hτ
    have h1 := (hτ.1 1 (c.valid.route_top hR)).trans (clock_one c t id)
    by_cases hl : c.live R
    · have hg := fresh_gate_agrees c t R hR hl τ h1 hτ.1 hτ.2
      simp only [F, H, Route.panel, hg, K, hl, true_and]
      split <;> simp only [mul_zero]
    · simp only [F, H, Route.panel, payoff_dead f c G R hl τ, ite_self, mul_zero, K, hl,
        false_and, ite_false]
  rw [he]
  by_cases hk : c.live R ∧ c.allFree R
  · simpa only [H, K, ite_eq_left hk] using panel_to_term f c t G R hR
  · simp only [H, K, ite_eq_right hk, integrateSlots_constant, mul_zero]

end Panel

public theorem ShortPanelLabels : SKSharp.ShortPanelLabelsStatement := by
  intro s n x f h a c ha t ht G
  have hν := free_atomless x.geometry.2.1 x.geometry.2.2.1
  have hnames : (jointTree t).labels = (active (O := JointName h) ∅).val := by
    rw [← initial_retime c t id, retime_labels]
    exact c.valid.names
  have h5 : a ≤ 5 := (Finset.mem_Icc.mp ha).2.trans (by decide)
  constructor
  · rw [pool_term x.D f.ht.1 f.Q G _ hnames h5]
    unfold ShortPanel.total
    congr 1
    have he := expand_panel f c ht G [] hν
    have hno (U : CompactTree (Name (JointName h))) : avoidsObserved (Finset.range a) [] U :=
      fun _ _ => List.not_mem_nil
    simp only [hno, ite_true] at he
    exact he.trans (congrArg List.sum (List.map_congr_left (fun R hR => full_panel f c t G R hR)))
  · unfold shortFreshTerm ShortPanel.total
    dsimp only
    congr 1
    refine Eq.trans ?_ ((expand_panel f c ht G (List.ofFn t.1 ++ [t.2]) hν).trans ?_)
    · congr 1
      funext U
      apply ite_cond_congr
      rfl
    · apply congrArg List.sum
      apply List.map_congr_left
      intro R hR
      refine (fresh_panel f c t G R hR hν).trans ?_
      split <;> rfl

end
end SKSharp.Short.Proofs
