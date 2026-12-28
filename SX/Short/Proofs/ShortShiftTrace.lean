module
public import SX.Short.Statements.ShiftGroups
import ShortThermalWarpNames
import HeatCubicPrescribedPanel
import HeatCubicTrialFamily
import ShortMixedStampedRun
import SitesScalarTrim

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.CompactShape Heat.Placement Heat.Sites Heat.MarkedNames Heat.CompactTree
open Cavity Scalar Thermal
open scoped Classical Topology

noncomputable section

set_option maxHeartbeats 600000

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

private theorem joint_strict {D : Trial} {h : ℕ} {t : JointTimes h}
    (ht : t ∈ jointDomain D h (· < ·)) : StrictAt 0 (jointTree t) := by
  unfold jointTree
  rw [comb_order]
  have hp : (jointPast t.1).map Prod.fst = List.ofFn t.1 := by
    rw [jointPast, List.map_ofFn]
    rfl
  rw [hp, List.pairwise_cons]
  exact ⟨fun q hq => (ht.2 q hq).1.1, ht.1⟩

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

private theorem slotsAE_comp {ν : Measure ClockLevel} {P : Times → Prop} (l : List ClockLevel)
    (γ : Times → Times) (h : ∀ u ∈ l, ∀ σ r, γ (Function.update σ u r) = Function.update (γ σ) u r)
    (σ : Times) (hP : SlotsAE ν P l (γ σ)) : SlotsAE ν (fun τ => P (γ τ)) l σ := by
  induction l generalizing σ with
  | nil => exact hP
  | cons u l ih =>
    change ∀ᵐ r ∂ν, SlotsAE ν P l (Function.update (γ σ) u r) at hP
    change ∀ᵐ r ∂ν, SlotsAE ν _ l (Function.update σ u r)
    filter_upwards [hP] with r hr
    rw [← h u (List.mem_cons_self ..)] at hr
    exact ih (fun v hv => h v (List.mem_cons_of_mem _ hv)) _ hr

private theorem update_measurable {g : Times → Times} (hg : Measurable g) (a b : Level) :
    Measurable (fun σ => Function.update (g σ) a b) :=
  (measurable_update' (a := a)).comp (hg.prodMk measurable_const)

private theorem clock_measurable {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) :
    Measurable (c.clock t) := by
  have hfold : ∀ (l : List (Fin h)) {g : Times → Times}, Measurable g →
      Measurable (fun σ => l.foldl (fun τ i => Function.update τ (c.v i) (t.1 i)) (g σ)) := by
    intro l
    induction l with
    | nil => intro g hg; exact hg
    | cons i l ih => intro g hg; exact ih (update_measurable hg _ _)
  unfold ShortPanel.clock
  exact update_measurable (update_measurable (update_measurable (hfold _ measurable_id) _ _) _ _) _ _

private theorem clock_continuous {h a : ℕ} (c : ShortPanel h a) (σ : Times) :
    Continuous (fun t : JointTimes h => c.clock t σ) := by
  have hfold : ∀ (l : List (Fin h)) {g : JointTimes h → Times}, Continuous g →
      Continuous (fun t : JointTimes h =>
        l.foldl (fun τ i => Function.update τ (c.v i) (t.1 i)) (g t)) := by
    intro l
    induction l with
    | nil => intro g hg; exact hg
    | cons i l ih =>
      intro g hg
      exact ih (hg.update (c.v i) ((continuous_apply i).comp continuous_fst))
  unfold ShortPanel.clock
  exact (((hfold _ continuous_const).update c.p continuous_snd).update 0 continuous_const).update 1
    continuous_const

private def permMarks {O : Type} (π : Equiv.Perm ℕ) : Equiv.Perm (Name O) :=
  Equiv.sumCongr (Equiv.refl O) (Equiv.prodCongr π (Equiv.refl Bool))

@[simp] private theorem permMarks_old {O : Type} (π : Equiv.Perm ℕ) (o : O) :
    permMarks π (.inl o) = .inl o := rfl

@[simp] private theorem permMarks_mark {O : Type} (π : Equiv.Perm ℕ) (i : ℕ) (b : Bool) :
    permMarks (O := O) π (mark i b) = mark (π i) b := rfl

private theorem perm_pair {i j k l : ℕ} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ π : Equiv.Perm ℕ, π i = k ∧ π j = l := by
  let σ := Equiv.swap i k
  have hi : σ i = k := Equiv.swap_apply_left i k
  have hj : σ j ≠ k := by
    rw [← hi]
    exact σ.injective.ne hij.symm
  let τ := Equiv.swap (σ j) l
  refine ⟨σ.trans τ, ?_, Equiv.swap_apply_left (σ j) l⟩
  change τ (σ i) = k
  rw [hi]
  exact Equiv.swap_apply_of_ne_of_ne hj.symm hkl

private theorem markedFluctuation_relabel {O : Type} (D : Trial) (π : Equiv.Perm ℕ)
    (i : ℕ) (T : CompactTree (Name O)) (z : Name O → Configuration D.N) :
    markedFluctuation D (π i) (T.rename (permMarks π)) z =
      markedFluctuation D i T (z ∘ permMarks π) := by
  have hs := T.shareLeaf_rename (permMarks π) (permMarks π).injective
    (mark i false) (mark i true)
  have hl := T.sharedLevel_rename (permMarks π) (permMarks π).injective
    (mark i false) (mark i true)
  simp only [permMarks_mark] at hs hl
  simp only [markedFluctuation, hs, hl, atPair, Function.comp_apply, permMarks_mark]

private theorem productMoment_relabel {O : Type} [Fintype O] (D : Trial) (ht : 0 < D.ρ)
    (π : Equiv.Perm ℕ) (G : (O → Configuration D.N) → ℝ) (A : Labels)
    (T : CompactTree (Name O)) (hn : T.labels.Nodup) :
    productMoment D ht G (A.map π.toEmbedding) (T.rename (permMarks π)) =
      productMoment D ht G A T := by
  unfold productMoment
  have h := T.namedEval_rename_on_range (Thermal.trialCompleted D ht) D.profile.val D.s
    (permMarks π) (permMarks π).injective hn
    (fun z => G (old z) * ∏ i ∈ A, markedFluctuation D i T z)
  rw [← h]
  congr 1
  funext z
  simp only [Finset.prod_map, Equiv.toEmbedding_apply, markedFluctuation_relabel]
  rfl

private theorem scalarMoment_relabel {O : Type} {m : ℕ} (Q : CompactRow m)
    (μ : Paper.ParisiMeasure) (π : Equiv.Perm ℕ) (L : (O → Bool) → ℝ) (b : Bool)
    (A : Labels) (T : CompactTree (Name O)) (hn : T.labels.Nodup) :
    Q.m μ L b (A.map π.toEmbedding) (T.rename (permMarks π)) = Q.m μ L b A T := by
  rw [m_named, m_named, CompactTree.restore_rename]
  let U := Rearranged.restore Q.levelClock 0 T
  have hU : U.labels.Nodup := by simpa only [U, CompactTree.restore_labels] using hn
  have h := U.namedEval_rename_on_range Q.scalarModel (μ.map Q.levelClock) Q.floor
    (permMarks π) (permMarks π).injective hU
    (fun z => SKRow.Schedule.lastPart L b A (fun x => z x 0))
  rw [← h]
  congr 1
  funext z
  simp only [SKRow.Schedule.lastPart, SKRow.Schedule.lastPair, Finset.prod_map,
    Equiv.toEmbedding_apply, Function.comp_apply, permMarks_old, permMarks_mark]

private theorem scalarFactor_relabel {O : Type} {m : ℕ} (Q : CompactRow m)
    (μ : Paper.ParisiMeasure) (π : Equiv.Perm ℕ) (L : (O → Bool) → ℝ) {i j : ℕ}
    (hij : i ≠ j) (T : CompactTree (Name O)) (hn : T.labels.Nodup) :
    scalarFactor Q μ L {π i, π j} (T.rename (permMarks π)) = scalarFactor Q μ L {i, j} T := by
  have h (b : Bool) (A : Labels) := scalarMoment_relabel Q μ π L b A T hn
  have hpair (b : Bool) := h b {i, j}
  have hi (b : Bool) := h b {i}
  have hj (b : Bool) := h b {j}
  have hnil (b : Bool) := h b ∅
  simp only [Finset.map_insert, Finset.map_singleton, Finset.map_empty,
    Equiv.toEmbedding_apply] at hpair hi hj hnil
  unfold scalarFactor
  rw [cumulant_two _ _ _ (π.injective.ne hij), cumulant_two _ _ _ hij]
  simp only [cumulant_one, hpair, hi, hj, hnil]

private theorem offGate_relabel {O : Type} (π : Equiv.Perm ℕ) (i : ℕ) (p : Level)
    (T : CompactTree (Name O)) :
    clockGateFactor (hardClockGate p) (pairClockGate (π i) false) (T.rename (permMarks π)) =
      clockGateFactor (hardClockGate p) (pairClockGate i false) T := by
  have hs := T.shareLeaf_rename (permMarks π) (permMarks π).injective
    (mark i false) (mark i true)
  have hl := T.sharedLevel_rename (permMarks π) (permMarks π).injective
    (mark i false) (mark i true)
  simp only [permMarks_mark] at hs hl
  simp only [clockGateFactor, pairClockGate, hs, hl]
  rfl

section Strict

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n}

private theorem offResponse_order (f : ShortFrame x) (hν : ∀ p, freeMeasure x.D {p} = 0)
    {h i j : ℕ} (hij : i ≠ j) (T : CompactTree (Name (JointName h)))
    (hT : T.orderedForks) (hL : T.labels = (active (O := JointName h) ∅).val)
    {p : Level} (hp₀ : 0 < p) (hp₁ : p < 1) (G : JointTest h x.D.N) :
    offResponse x.D f.ht.1 f.Q (none,false) (none,true) G i j p T =
      gatedProductRun x.D f.ht.1 f.Q G (pair (none,false) (none,true)) {i, j} p
        (offGates (JointName h) i j) T (marks i ++ marks j) := by
  obtain ⟨C, hC, hG⟩ := finite_bound G
  exact gatedProductRun_perm x.D f.hm f.size f.ht f.hc hν G hC
    (fun w => by simpa only [Real.norm_eq_abs] using hG w) _ (fun w => (pair_abs _ _ w).le)
    _ p hp₀ hp₁ _ (gates_pair_mem i j false false) _ hT hL rfl (tags_pair_perm i j hij)

private theorem offResponse_relabel (f : ShortFrame x) (hν : ∀ p, freeMeasure x.D {p} = 0)
    {h i j k l : ℕ} (hij : i ≠ j) (hkl : k ≠ l) (T : CompactTree (Name (JointName h)))
    (hT : T.orderedForks) (hL : T.labels = (active (O := JointName h) ∅).val)
    {p : Level} (hp₀ : 0 < p) (hp₁ : p < 1) (G : JointTest h x.D.N) :
    offResponse x.D f.ht.1 f.Q (none,false) (none,true) G i j p T =
      offResponse x.D f.ht.1 f.Q (none,false) (none,true) G k l p T := by
  obtain ⟨π, hi, hj⟩ := perm_pair hij hkl
  subst k
  subst l
  rw [offResponse_order f hν hij T hT hL hp₀ hp₁ G,
    offResponse_order f hν (π.injective.ne hij) T hT hL hp₀ hp₁ G]
  let w := CompactWeights.ofFree x.D.s (freeMeasure x.D)
  let F (i j : ℕ) (U : CompactTree (Name (JointName h))) : ℝ :=
    clockGateProduct (hardClockGate p) (offGates (JointName h) i j) U *
      (scalarFactor f.Q x.D.profile.val (pair (none,false) (none,true)) {i, j} U *
        productMoment x.D f.ht.1 G {i, j} U)
  change T.run w 0 (marks i ++ marks j) (F i j) =
    T.run w 0 (marks (π i) ++ marks (π j)) (F (π i) (π j))
  have hnames : (marks (O := JointName h) i ++ marks j).map (permMarks π) =
      marks (π i) ++ marks (π j) := by simp [marks]
  have hrename : T.rename (permMarks π) = T := by
    apply CompactTree.rename_eq_self
    intro z hz
    rcases z with z | ⟨a,b⟩
    · rfl
    · rw [hL, Finset.mem_val] at hz
      exact False.elim (Finset.notMem_empty a ((active_mark ∅ a b).mp hz))
  conv_rhs => rw [← hnames, ← hrename, CompactTree.run_rename]
  apply Sites.run_congr (keep := fun _ => False) w (fun _ _ => id) _ _ hT
  intro U _ _ hU
  have hn : U.labels.Nodup := by
    rw [hU, hL, ← Multiset.coe_eq_coe.mpr (tags_pair_perm (O := JointName h) i j hij), tags_labels]
    exact (active _).nodup
  have hprod := productMoment_relabel x.D f.ht.1 π G {i, j} U hn
  simp only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply] at hprod
  simp only [F, offGates, clockGateProduct, List.map_cons, List.map_nil, List.prod_cons,
    offGate_relabel, scalarFactor_relabel _ _ _ _ hij U hn, hprod]

private theorem pool_zero (f : ShortFrame x) (hν : ∀ p, freeMeasure x.D {p} = 0)
    {h : ℕ} (T : CompactTree (Name (JointName h)))
    (hT : T.orderedForks) (hL : T.labels = (active (O := JointName h) ∅).val)
    {p : Level} (hp₀ : 0 < p) (hp₁ : p < 1) (G : JointTest h x.D.N) {i j : ℕ} (hij : i ≠ j) :
    combZeroCurrent x.D f.ht.1 f.Q (none,false) (none,true) G T p shortTiePool =
      f.Q.alpha ^ 2 / 8 * offResponse x.D f.ht.1 f.Q (none,false) (none,true) G i j p T := by
  let F (i j : ℕ) := offResponse x.D f.ht.1 f.Q (none,false) (none,true) G i j p T
  have he : ∀ A ∈ shortTiePool.powersetCard 2,
      F (combMark A) (combMark (A.erase (combMark A))) = F i j := by
    intro A hA
    have hne := (combMark_pair (Finset.mem_powersetCard.mp hA).2).1
    exact offResponse_relabel f hν hne hij T hT hL hp₀ hp₁ G
  change f.Q.alpha ^ 2 / 8 * poolAverage shortTiePool 2
      (fun A => F (combMark A) (combMark (A.erase (combMark A)))) = _
  congr 1
  calc
    _ = poolAverage shortTiePool 2 (fun _ => F i j) := by
      unfold poolAverage
      rw [Finset.sum_congr rfl he]
    _ = F i j := poolAverage_const _ (by simp [shortTiePool]) _

end Strict

section Panel

variable {s : ShortScope} {n h : ℕ} {x : ShortCase s n}

private abbrev routeSum (f : ShortFrame x) (d : ShortShiftDiagram h) (G : JointTest h x.D.N)
    (t : JointTimes h) : ℝ :=
  f.Q.alpha ^ 2 / 8 * (d.c.rs.map fun R => if OffPair R.tree d.c.p {d.i,d.j} then
    pairRoute x.D f.ht.1 f.Q (none,false) (none,true) G d.i d.j R (d.c.clock t id) else 0).sum

private theorem term_eq (f : ShortFrame x) (d : ShortShiftDiagram h) {t : JointTimes h}
    (ht : t ∈ jointDomain x.D h (· ≤ ·)) (G : JointTest h x.D.N) {R : ShortRoute h}
    (hR : R ∈ d.c.rs) :
    d.c.term f R t G =
      pairRoute x.D f.ht.1 f.Q (none,false) (none,true) G d.i d.j R (d.c.clock t id) := by
  unfold pairRoute
  dsimp only
  rw [integrate_clock _ _ _ _ (fun q hq σ r => clock_update_free d.c hR t hq σ r)]
  unfold ShortPanel.term
  congr 1
  funext τ
  simp only [Function.comp_apply, Route.panel, ShortPanel.coeff, ShortPanel.phys, ShortPanel.tree,
    pairTest, endpointCubicTest, d.pool]
  by_cases ha : R.allowed (d.c.clock t τ)
  · have ho : Deletion.Ordered ((d.c.clock t τ) 0)
        ((jointTree (d.c.v,d.c.p)).retimeClocks (d.c.clock t τ)) := by
      rw [clock_zero, initial_retime]
      exact joint_weak ht
    have hRo := weak_route (d.c.clock t τ) hR ho ha
    rw [clock_zero] at hRo
    rw [endpoint_weak _ _ _ _ _ hRo]
    ring
  · simp [R.factor_eq, ha]

private theorem total_eq (f : ShortFrame x) (d : ShortShiftDiagram h) {t : JointTimes h}
    (ht : t ∈ jointDomain x.D h (· ≤ ·)) (G : JointTest h x.D.N) :
    d.c.total f t G d.live = routeSum f d G t := by
  unfold ShortPanel.total routeSum
  congr 1
  · norm_num [Nat.factorial]
    ring
  · apply congrArg List.sum
    apply List.map_congr_left
    intro R hR
    have hl : d.live R ↔ OffPair R.tree d.c.p {d.i,d.j} := by
      unfold ShortShiftDiagram.live
      rw [d.pool]
      exact ⟨fun h => h.2, fun h => ⟨hR, h⟩⟩
    by_cases ho : OffPair R.tree d.c.p {d.i,d.j}
    · rw [ite_eq_left (hl.mpr ho), ite_eq_left ho, term_eq f d ht G hR]
    · rw [ite_eq_right (fun h => ho (hl.mp h)), ite_eq_right ho]

private theorem strict_sum (f : ShortFrame x) (d : ShortShiftDiagram h)
    (hν : ∀ p, freeMeasure x.D {p} = 0) {t : JointTimes h}
    (ht : t ∈ jointDomain x.D h (· < ·)) (G : JointTest h x.D.N) :
    combZeroCurrent x.D f.ht.1 f.Q (none,false) (none,true) G (jointTree t) t.2 shortTiePool =
      routeSum f d G t := by
  have hS := joint_strict ht
  have hL : (jointTree t).labels = (active (O := JointName h) ∅).val := by
    rw [← initial_retime d.c t id, retime_labels]
    exact d.c.valid.names
  have hp := ht.2 t.2 (by simp)
  rw [pool_zero f hν _ hS.2 hL hp.1.1 hp.1.2 G d.distinct]
  unfold routeSum
  congr 1
  have H : CombPanel ((none,false) : JointName h) (none,true) d.c.p 0 (jointPast d.c.v) d.c.tags
      {d.i,d.j} := by
    rw [← d.pool]
    exact d.c.valid
  have hA : Assigned ((none,false) : JointName h) (none,true) d.c.p 0 (jointPast d.c.v)
      (d.c.clock t id) := by
    refine ⟨clock_zero _ _ _, clock_one _ _ _, ?_, ?_⟩
    · rw [clock_p]
      exact hp.1.2
    · change StrictAt 0 ((jointTree (d.c.v,d.c.p)).retimeClocks (d.c.clock t id))
      rw [initial_retime]
      exact hS
  have hr := offResponse_routes x.D f.ht.1 f.Q hν H hA G
  change offResponse x.D f.ht.1 f.Q (none,false) (none,true) G d.i d.j (d.c.clock t id d.c.p)
    ((jointTree (d.c.v,d.c.p)).retimeClocks (d.c.clock t id)) = _ at hr
  rw [clock_p, initial_retime] at hr
  exact hr

private theorem productEndpoint_continuous (D : Trial) (G : JointTest h D.N) (A : Labels)
    (P : CompactShape (Name (JointName h))) (w : Outcome (Configuration D.N) P) :
    Continuous (fun t : clocks P => productEndpointFamily D id G A P t w) := by
  have hMean : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  simp only [productEndpointFamily, id_eq, markedFluctuation, shareLeaf_realize]
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  by_cases hi : coincide (mark i false) (mark i true) P
  · simp only [hi, ite_true]
    exact continuous_const
  · simp only [hi, ite_false]
    exact continuous_const.sub (hMean.comp (continuous_sharedLevel _ _ P))

private theorem pairTest_continuous (f : ShortFrame x) (G : JointTest h x.D.N) (i j : ℕ)
    (P : CompactShape (Name (JointName h))) :
    Continuous (fun t : clocks P =>
      pairTest x.D f.ht.1 f.Q (none,false) (none,true) G i j (P.realize t)) := by
  let _ := clockSecondCountable P
  unfold pairTest endpointCubicTest
  apply Continuous.mul
  · apply continuous_iff_continuousAt.mpr
    intro t
    unfold scalarFactor
    apply cumulant_tendsto
    intro b U _
    let F := scalarObservable (pair ((none,false) : JointName h) (none,true)) b U
    exact endpointValue_tendsto f.Q.scalarModel f.Q.floor tendsto_const_nhds
      f.Q.levelClock_mono f.Q.levelClock_zero f.Q.levelClock_continuous (fun _ => F) F P
      ((clockTendsto_iff P _ _).mpr tendsto_id) (fun _ => tendsto_const_nhds)
  · apply continuous_iff_continuousAt.mpr
    intro t
    unfold endpointProductMoment
    let F := productEndpointFamily x.D id G {i, j}
    exact endpointValue_tendsto (Thermal.trialCompleted x.D f.ht.1) x.D.s tendsto_const_nhds
      monotone_id rfl continuous_id (fun _ => F) F P ((clockTendsto_iff P _ _).mpr tendsto_id)
      (fun w => (productEndpoint_continuous x.D G {i, j} P w).continuousAt.tendsto)

private theorem route_tendsto (f : ShortFrame x) (d : ShortShiftDiagram h)
    (hν : ∀ p, freeMeasure x.D {p} = 0) (G : JointTest h x.D.N) {R : ShortRoute h}
    (hR : R ∈ d.c.rs) {u : ℕ → JointTimes h} {t : JointTimes h} (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun k =>
      pairRoute x.D f.ht.1 f.Q (none,false) (none,true) G d.i d.j R (d.c.clock (u k) id)) atTop
      (𝓝 (pairRoute x.D f.ht.1 f.Q (none,false) (none,true) G d.i d.j R (d.c.clock t id))) := by
  let _ : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
  let w := CompactWeights.ofFree x.D.s (freeMeasure x.D)
  let _ : IsFiniteMeasure w.free := freeMeasure_finite_reserve x.D
  let F := pairTest x.D f.ht.1 f.Q ((none,false) : JointName h) (none,true) G d.i d.j
  obtain ⟨C, hC, hG⟩ := finite_bound G
  have hMw := ofFree_continuous x.D.s hν
  have hMeas : TreeTestMeasurable (fun _ : Unit => F) :=
    pairTest_meas x.D f.ht.1 f.Q _ _ (g := fun _ : Unit => G) (fun _ => measurable_const) d.i d.j
  have hReg := R.regular_panel (CompactWeights.ofFree_bounded x.D.s (freeMeasure x.D))
    hMw.1.measurable hMw.2.measurable hMeas
    (mul_nonneg (by unfold cumulantBound; positivity) (by positivity))
    (pairTest_bound x.D f.ht.1 f.Q _ _ hC hG d.i d.j) hR
  obtain ⟨B, _, hB⟩ := hReg.bound
  have hcomm (t' : JointTimes h) : ∀ q ∈ R.freeSlots, ∀ σ r,
      d.c.clock t' (Function.update σ q r) = Function.update (d.c.clock t' σ) q r :=
    fun q hq σ r => clock_update_free d.c hR t' hq σ r
  unfold pairRoute
  dsimp only
  simp only [integrate_clock _ _ _ _ (hcomm _)]
  apply tendsto_integrateSlots R.freeSlots id _ _ B
  · intro k
    exact hReg.meas.comp (clock_measurable d.c (u k))
  · intro k τ
    exact hB _
  · have hsep := slotsAE_comp R.freeSlots (d.c.clock t) (hcomm t) id
      (R.slotsAE_separated hν (Route.clean_draws d.c.valid.fresh R hR) (d.c.clock t id))
    refine SlotsAE.mono R.freeSlots id hsep ?_
    intro τ hτ
    have hz (z : ClockLevel) :
        Tendsto (fun k => d.c.clock (u k) τ z) atTop (𝓝 (d.c.clock t τ z)) :=
      ((continuous_apply z).comp (clock_continuous d.c τ)).continuousAt.tendsto.comp hu
    have hfac := R.factor_tendsto hMw.1 hMw.2 (fun k => d.c.clock (u k) τ) (d.c.clock t τ) hz hτ
    let S := (shapeOf R.tree).1
    let p := (shapeOf R.tree).2
    have hMap (σ : Times) :
        F (R.tree.retimeClocks σ) = F (CompactShape.realize S (mapClocks σ S p)) := by
      rw [realize_mapClocks_retime, show CompactShape.realize S p = R.tree from realize_shapeOf R.tree]
    have hF : Tendsto (fun k => F (R.tree.retimeClocks (d.c.clock (u k) τ))) atTop
        (𝓝 (F (R.tree.retimeClocks (d.c.clock t τ)))) := by
      simp_rw [hMap]
      exact (pairTest_continuous f G d.i d.j S).continuousAt.tendsto.comp
        ((clockTendsto_iff S _ _).mp (treeClockTendsto_retime S p hz))
    exact hfac.mul hF

end Panel

private theorem trace_point {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x)
    {h : ℕ} (hh : 0 < h) (d : ShortShiftDiagram h) {t : JointTimes h}
    (ht : t ∈ jointDomain x.D h (· ≤ ·)) (G : JointTest h x.D.N) :
    f.T.terms h (t,G) 3 = d.c.total f t G d.live := by
  have hν := free_atomless x.geometry.2.1 x.geometry.2.2.1
  rw [total_eq f d ht G]
  obtain ⟨j, rfl⟩ : ∃ j, h = j+1 := ⟨h-1, by omega⟩
  obtain ⟨hClosure, hTerms, _, _, _, hStrict, _⟩ := f.ready j
  obtain ⟨u, hu, hLimit⟩ := mem_closure_iff_seq_limit.mp (hClosure ht)
  have hWeak (i : ℕ) : u i ∈ jointDomain x.D (j+1) (· ≤ ·) :=
    ⟨(hu i).1.imp (fun hlt => hlt.le), (hu i).2⟩
  have hEntry (i : ℕ) : f.T.terms (j+1) (u i,G) 3 = routeSum f d G (u i) := by
    rw [(hStrict _ (hu i) G).1]
    exact strict_sum f d hν (hu i) G
  let V := jointDomain x.D (j+1) (· ≤ ·) ×ˢ (univ : Set (JointTest (j+1) x.D.N))
  have hWithin : Tendsto (fun i => (u i,G)) atTop (𝓝[V] (t,G)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hLimit.prodMk_nhds tendsto_const_nhds, Eventually.of_forall fun i => ⟨hWeak i, mem_univ _⟩⟩
  have hAt : (t,G) ∈ V := ⟨ht, mem_univ _⟩
  have hChart := tendsto_pi_nhds.mp ((hTerms (t,G) hAt).tendsto.comp hWithin) 3
  have hSum : Tendsto (fun i => routeSum f d G (u i)) atTop (𝓝 (routeSum f d G t)) := by
    apply Tendsto.const_mul
    apply tendsto_list_sum
    intro R hR
    by_cases ho : OffPair R.tree d.c.p {d.i,d.j}
    · simp only [ite_eq_left ho]
      exact route_tendsto f d hν G hR hLimit
    · simp only [ite_eq_right ho]
      exact tendsto_const_nhds
  exact tendsto_nhds_unique (hChart.congr' (Eventually.of_forall hEntry)) hSum

public theorem ShortShiftTrace : SKSharp.ShortShiftTraceStatement := by
  intro _ Z _ s a
  refine Eventually.of_forall fun k => Eventually.of_forall fun n => ?_
  intro x _ u _ f w _ hL
  change u.TraceRows f w
  intro d b
  obtain ⟨_, hStage, _⟩ := hL
  obtain ⟨_, _, hae⟩ := hStage
  have hpos : 0 < u.len w := by
    unfold ShortRun.len ShortRun.seed
    split <;> omega
  filter_upwards [hae] with z hz
  exact trace_point f hpos d (hz.2.2.2.2.2.2.2 b) _

end

end SKSharp.Short.Proofs
