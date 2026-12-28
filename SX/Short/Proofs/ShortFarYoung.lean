module
public import SX.Short.Statements.Higher
import HeatCubicEndpointFamily
import HeatCubicSlotCharge
import HeatCubicSlotSum
import HeatFarFubini
import PlacementMultiplicity
import ShortMixedStampedRun
import UNearMaskReceipts
import UShortRankFamilyEnergy
import HeatCubicFluctuationLaw
import SpineLevel
import ShortThermalNamedLaw
import KSitesSpineProjection
import LowerReplicaMoments
import PlacementLabels

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
open UpperFlank Heat Heat.Placement Heat.Sites Heat.MarkedNames Heat.Spine
open Heat.CompactShape Heat.CompactTree Cavity History Thermal

noncomputable section

private theorem strict_forest {X : Type} (p : ClockLevel) (ts L : CompactForest X)
    (h : Deletion.OrderedForest p ts) (hL : orderedForest p L) :
    ∃ L', Rearranged (.fork p (L.append ts)) (.fork p L') ∧ orderedForest p L' := by
  match ts, h with
  | .nil, _ => exact ⟨L, by rw [CompactForest.append_nil]; exact .refl _, hL⟩
  | .cons (.leaf A) ts, h =>
    have hL1 : orderedForest p (L.append (.cons (.leaf A) .nil)) := by
      rw [orderedForest_append_iff]
      refine ⟨hL, ?_⟩
      simp [orderedForest, orderedForks]
    obtain ⟨L', e, hL'⟩ := strict_forest p ts _ h.2 hL1
    refine ⟨L', ?_, hL'⟩
    rw [CompactForest.append_assoc] at e
    exact e
  | .cons (.fork q cs) ts, h =>
    obtain ⟨cs', e1, hcs'⟩ := strict_forest q cs .nil h.1.2 trivial
    have e2 := Rearranged.inside p L ts e1
    rcases lt_or_eq_of_le h.1.1 with hpq | hpq
    · have hL1 : orderedForest p (L.append (.cons (.fork q cs') .nil)) := by
        rw [orderedForest_append_iff]
        refine ⟨hL, ?_⟩
        simp only [orderedForest, orderedForks]
        exact ⟨fun r ds he => by cases he; exact hpq, hcs', trivial⟩
      obtain ⟨L', e, hL'⟩ := strict_forest p ts _ h.2 hL1
      rw [CompactForest.append_assoc] at e
      exact ⟨L', e2.trans e, hL'⟩
    · subst hpq
      have e3 := Rearranged.flat p L cs' ts
      have hL1 : orderedForest p (L.append cs') := by
        rw [orderedForest_append_iff]
        exact ⟨hL, hcs'⟩
      obtain ⟨L', e, hL'⟩ := strict_forest p ts _ h.2 hL1
      rw [CompactForest.append_assoc] at e
      exact ⟨L', e2.trans (e3.trans e), hL'⟩
termination_by sizeOf ts
decreasing_by all_goals simp_wf <;> omega

private theorem strict_tree {X : Type} (a : ClockLevel) (T : CompactTree X)
    (h : Deletion.Ordered a T) : ∃ U, Rearranged T U ∧ U.orderedForks := by
  cases T with
  | leaf A => exact ⟨.leaf A, .refl _, trivial⟩
  | fork p cs =>
    obtain ⟨cs', e, hcs'⟩ := strict_forest p cs .nil h.2 trivial
    exact ⟨.fork p cs', e, hcs'⟩

private abbrev prescribed {h : ℕ} (t : JointTimes h) := List.ofFn t.1 ++ [t.2]

private theorem mem_prescribed {h : ℕ} (t : JointTimes h) (q : Level) :
    q ∈ prescribed t ↔ ∃ i, q = ShortPanel.localMark t i := by
  simp only [prescribed, List.mem_append, List.mem_ofFn, List.mem_singleton]
  constructor
  · rintro (⟨i, rfl⟩ | rfl)
    · exact ⟨some i, rfl⟩
    · exact ⟨none, rfl⟩
  · rintro ⟨i, rfl⟩
    cases i with
    | none => exact Or.inr rfl
    | some i => exact Or.inl ⟨i, rfl⟩

private theorem joint_forks {h : ℕ} (t : JointTimes h) (q : Level) :
    q ∈ (jointTree t).forkNodes ↔ q ∈ prescribed t := by
  unfold jointTree
  rw [comb_forks]
  simp [prescribed, jointPast, List.map_ofFn, Function.comp_def]

private theorem fold_clock_at {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h)
    (hi : Function.Injective c.v) (i : Fin h) (l : List (Fin h)) (σ : Times)
    (hm : i ∈ l ∨ σ (c.v i) = t.1 i) :
    (l.foldl (fun τ j => Function.update τ (c.v j) (t.1 j)) σ) (c.v i) = t.1 i := by
  induction l generalizing σ with
  | nil => simpa using hm
  | cons j l ih =>
    rw [List.foldl_cons]
    apply ih
    by_cases h : i = j
    · subst j
      exact Or.inr (Function.update_self _ _ _)
    · rw [Function.update_of_ne (fun he => h (hi he))]
      simpa only [List.mem_cons, h, false_or] using hm

private theorem fold_clock_other {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h)
    (q : ClockLevel) (hq : ∀ i, q ≠ c.v i) (l : List (Fin h)) (σ : Times) :
    (l.foldl (fun τ j => Function.update τ (c.v j) (t.1 j)) σ) q = σ q := by
  induction l generalizing σ with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldl_cons, ih, Function.update_of_ne (hq j)]

private theorem clock_stamp {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times)
    (i : Option (Fin h)) :
    c.clock t σ (ShortPanel.localMark (c.v, c.p) i) = ShortPanel.localMark t i := by
  have hmem (i : Option (Fin h)) : ShortPanel.localMark (c.v, c.p) i ∈ prescribed (c.v, c.p) :=
    (mem_prescribed _ _).2 ⟨i, rfl⟩
  have hi (i : Option (Fin h)) := c.interior _ (hmem i)
  have hvp (j : Fin h) : c.v j < c.p :=
    (List.pairwise_append.mp c.ordered).2.2 _ (List.mem_ofFn.mpr ⟨j, rfl⟩) _ (by simp)
  have hinj : Function.Injective c.v := by
    have hv := List.pairwise_ofFn.mp (List.pairwise_append.mp c.ordered).1
    intro j k he
    rcases lt_trichotomy j k with hjk | hjk | hjk
    · exact ((hv hjk).ne he).elim
    · exact hjk
    · exact ((hv hjk).ne he.symm).elim
  have h0 : ShortPanel.localMark (c.v, c.p) i ≠ 0 := (hi i).1.ne'
  have h1 : ShortPanel.localMark (c.v, c.p) i ≠ 1 := (hi i).2.ne
  unfold ShortPanel.clock
  rw [Function.update_of_ne h1, Function.update_of_ne h0]
  cases i with
  | none => exact Function.update_self _ _ _
  | some j =>
    change Function.update ((List.finRange h).foldl
      (fun τ i => Function.update τ (c.v i) (t.1 i)) σ : Times) c.p t.2 (c.v j) = t.1 j
    rw [Function.update_of_ne (hvp j).ne]
    exact fold_clock_at c t hinj j _ σ (Or.inl (List.mem_finRange j))

private theorem clock_top {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ 1 = 1 := Function.update_self _ _ _

private theorem clock_zero {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ 0 = 0 := by
  unfold ShortPanel.clock
  rw [Function.update_of_ne (by norm_num : (0 : ClockLevel) ≠ 1), Function.update_self]

private theorem comb_weak {X : Type} (x y : X) (p : Level) (γ : Times)
    (l : List (Level × X × X)) (a : Level)
    (h : List.Pairwise (· ≤ ·) (a :: (l.map (γ ∘ Prod.fst) ++ [γ p]))) :
    Deletion.Ordered a ((combTree x y p l).retimeClocks γ) := by
  induction l generalizing a with
  | nil =>
    have hp : a ≤ γ p := by simpa using h
    simp [comb_empty, Scalar.scalarPairTree, CompactTree.retimeClocks, CompactForest.retimeClocks,
      twig, Deletion.Ordered, Deletion.OrderedForest, hp]
  | cons z l ih =>
    obtain ⟨q, c, d⟩ := z
    have hq : a ≤ γ q := (List.pairwise_cons.mp h).1 _ (by simp)
    have hl := (List.pairwise_cons.mp h).2
    rw [comb_cons]
    exact ⟨hq, trivial, trivial, ih (γ q) hl, trivial⟩

mutual
  private theorem step_weak {X : Type} (σ : Times) (x : X) (u a : Level) (T : CompactTree X)
      {S : Step (CompactTree X)} (hS : S ∈ steps x u a T)
      (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (h : S.draw.Allows σ) :
      Deletion.Ordered (σ a) (S.result.retimeClocks σ) := by
    cases T with
    | leaf M =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl
      · trivial
      · have ha : σ a < σ u := (show σ u ∈ Ioc (σ a) 1 from h).1
        exact ⟨ha.le, trivial, trivial, trivial⟩
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hS
      rcases hS with ⟨S, hS, rfl⟩ | rfl | rfl
      · exact ⟨hT.1, forest_step_weak σ x u p cs hS hT.2 h⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · have ha : σ u ∈ Ioo (σ a) (σ p) := h
        exact ⟨ha.1.le, ⟨ha.2.le, hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem forest_step_weak {X : Type} (σ : Times) (x : X) (u a : Level)
      (cs : CompactForest X) {S : Step (CompactForest X)} (hS : S ∈ forestSteps x u a cs)
      (hT : Deletion.OrderedForest (σ a) (cs.retimeClocks σ)) (h : S.draw.Allows σ) :
      Deletion.OrderedForest (σ a) (S.result.retimeClocks σ) := by
    cases cs with
    | nil => simp [forestSteps] at hS
    | cons T cs =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hS
      rcases hS with ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩
      · exact ⟨step_weak σ x u a T hS hT.1 h, hT.2⟩
      · exact ⟨hT.1, forest_step_weak σ x u a cs hS hT.2 h⟩
  termination_by structural cs
end

private theorem route_weak {X : Type} (σ : Times) {a : Level} {l : List (X × Level)}
    {T : CompactTree X} {R : Route X} (hR : R ∈ routes a l T)
    (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (h : R.allowed σ) :
    Deletion.Ordered (σ a) (R.tree.retimeClocks σ) := by
  induction l generalizing T R with
  | nil =>
    obtain rfl : R = ⟨[], T⟩ := by simpa [routes] using hR
    exact hT
  | cons z l ih =>
    obtain ⟨x, u⟩ := z
    rw [routes] at hR
    obtain ⟨S, hS, hRS⟩ := List.mem_flatMap.mp hR
    obtain ⟨R', hR', rfl⟩ := List.mem_map.mp hRS
    exact ih (R := R') hR' (step_weak σ x u a T hS hT (h _ List.mem_cons_self))
      (fun d hd => h d (List.mem_cons_of_mem _ hd))

private theorem panel_ordered {h a : ℕ} (c : ShortPanel h a) (R : ShortRoute h)
    (hR : R ∈ c.rs) (t : JointTimes h) (σ : Times)
    (ht : (prescribed t).Pairwise (· ≤ ·)) (hl : c.legal R t σ) :
    Deletion.Ordered 0 (c.tree R t σ) := by
  let γ := c.clock t σ
  have hp : γ c.p = t.2 := clock_stamp c t σ none
  have hv (i : Fin h) : γ (c.v i) = t.1 i := clock_stamp c t σ (some i)
  have he : (jointPast c.v).map (γ ∘ Prod.fst) = List.ofFn t.1 := by
    simp only [jointPast, List.map_ofFn, Function.comp_def, hv]
  have hOld : Deletion.Ordered 0 ((jointTree (c.v, c.p)).retimeClocks γ) :=
    comb_weak _ _ c.p γ _ 0 (by
      rw [he, hp]
      exact List.pairwise_cons.mpr ⟨fun q _ => q.property.1, ht⟩)
  have hz : γ 0 = 0 := clock_zero c t σ
  exact hz ▸ route_weak γ hR (hz.symm ▸ hOld) hl

section Retime

variable {Y : Type}

mutual
  private theorem rt_labels (g : ClockLevel → ClockLevel) (T : CompactTree Y) :
      (T.retimeClocks g).labels = T.labels := by
    cases T with
    | leaf A => rfl
    | fork q cs => exact rtf_labels g cs
  termination_by structural T

  private theorem rtf_labels (g : ClockLevel → ClockLevel) (cs : CompactForest Y) :
      CompactTree.forestLabels (cs.retimeClocks g) = CompactTree.forestLabels cs := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      show (t.retimeClocks g).labels + CompactTree.forestLabels (ts.retimeClocks g) =
        t.labels + CompactTree.forestLabels ts
      rw [rt_labels g t, rtf_labels g ts]
  termination_by structural cs
end

mutual
  private theorem rt_share (g : ClockLevel → ClockLevel) (x y : Y) (T : CompactTree Y) :
      CompactTree.shareLeaf x y (T.retimeClocks g) ↔ CompactTree.shareLeaf x y T := by
    cases T with
    | leaf A => exact Iff.rfl
    | fork q cs => exact rtf_share g x y cs
  termination_by structural T

  private theorem rtf_share (g : ClockLevel → ClockLevel) (x y : Y) (cs : CompactForest Y) :
      CompactTree.shareLeafForest x y (cs.retimeClocks g) ↔ CompactTree.shareLeafForest x y cs := by
    cases cs with
    | nil => exact Iff.rfl
    | cons t ts =>
      show (CompactTree.shareLeaf x y (t.retimeClocks g) ∨
          CompactTree.shareLeafForest x y (ts.retimeClocks g)) ↔
        (CompactTree.shareLeaf x y t ∨ CompactTree.shareLeafForest x y ts)
      rw [rt_share g x y t, rtf_share g x y ts]
  termination_by structural cs
end

mutual
  private theorem rt_shared (g : ClockLevel → ClockLevel) (hg : g 1 = 1) (x y : Y)
      (T : CompactTree Y) (h : ¬ CompactTree.shareLeaf x y T) :
      CompactTree.sharedLevel x y (T.retimeClocks g) = g (CompactTree.sharedLevel x y T) := by
    cases T with
    | leaf A =>
      show CompactTree.sharedLevel x y (CompactTree.leaf A) =
        g (CompactTree.sharedLevel x y (CompactTree.leaf A))
      simp only [CompactTree.sharedLevel, hg]
    | fork q cs =>
      show CompactTree.sharedLevelForest x y (g q) (cs.retimeClocks g) =
        g (CompactTree.sharedLevelForest x y q cs)
      exact rtf_shared g hg x y q cs h
  termination_by structural T

  private theorem rtf_shared (g : ClockLevel → ClockLevel) (hg : g 1 = 1) (x y : Y)
      (fb : ClockLevel) (cs : CompactForest Y) (h : ¬ CompactTree.shareLeafForest x y cs) :
      CompactTree.sharedLevelForest x y (g fb) (cs.retimeClocks g) =
        g (CompactTree.sharedLevelForest x y fb cs) := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      have ht : ¬ CompactTree.shareLeaf x y t := fun e => h (Or.inl e)
      have hts : ¬ CompactTree.shareLeafForest x y ts := fun e => h (Or.inr e)
      simp only [CompactForest.retimeClocks, CompactTree.sharedLevelForest, rt_labels]
      split_ifs with hc
      · exact rt_shared g hg x y t ht
      · exact rtf_shared g hg x y fb ts hts
  termination_by structural cs
end

end Retime

private theorem free_facts {X : Type} {a : ClockLevel} {T : CompactTree X}
    {l : List (X × ClockLevel)} {R : Route X} (h : Unused a T l) (hR : R ∈ routes a l T)
    {q : ClockLevel} (hq : q ∈ R.freeSlots) : q ≠ a ∧ q ∉ T.forkNodes := by
  obtain ⟨z, hz, he⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hq)
  subst he
  exact h.2 z hz

private theorem clock_free {h a : ℕ} (c : ShortPanel h a) (R : ShortRoute h) (hR : R ∈ c.rs)
    (t : JointTimes h) (σ : Times) {q : ClockLevel} (hq : q ∈ R.freeSlots) :
    c.clock t σ q = σ q := by
  obtain ⟨h0, hp⟩ := free_facts c.valid.fresh hR hq
  have hTop : (1 : ClockLevel) ∉ R.freeSlots := CombPanel.route_top c.valid hR
  have hq1 : q ≠ 1 := fun e => hTop (e ▸ hq)
  have hpres : q ∉ prescribed (c.v, c.p) := fun hm => hp ((joint_forks _ _).2 hm)
  have hqp : q ≠ c.p := fun e => hpres (by simp [prescribed, e])
  have hqv : ∀ i, q ≠ c.v i := fun i e => hpres (by simp [prescribed, e])
  unfold ShortPanel.clock
  rw [Function.update_of_ne hq1, Function.update_of_ne h0, Function.update_of_ne hqp]
  exact fold_clock_other c t q hqv _ σ

private theorem charged_square {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x)
    {h a : ℕ} (c : ShortPanel h a) (R : ShortRoute h) (hR : R ∈ c.rs) (hl : c.live R)
    (j : ℕ) (hj : c.charged R j) (t : JointTimes h) (σ : Times)
    (ht : (prescribed t).Pairwise (· ≤ ·)) (hleg : c.legal R t σ) :
    (c.tree R t σ).namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
      (fun y => (markedFluctuation x.D j (c.tree R t σ) y)^2) =
      replicaVariance x.D (σ (R.tree.sharedLevel (mark j false) (mark j true))) := by
  let T := c.tree R t σ
  have hO := panel_ordered c R hR t σ ht hleg
  obtain ⟨U, e, hU⟩ := strict_tree 0 T hO
  have hLab : T.labels = (active (O := JointName h) (Finset.range a)).val := by
    change (R.tree.retimeClocks (c.clock t σ)).labels = _
    rw [rt_labels, c.valid.route_labels hR]
  have hnd : T.labels.Nodup := hLab ▸ (active (O := JointName h) (Finset.range a)).nodup
  have hns0 : ¬ R.tree.shareLeaf (mark j false) (mark j true) := hl j hj.1
  have hns : ¬ T.shareLeaf (mark j false) (mark j true) :=
    fun hh => hns0 ((rt_share _ _ _ R.tree).mp hh)
  have hnsU : ¬ U.shareLeaf (mark j false) (mark j true) := fun hh => hns ((e.share _ _).mpr hh)
  have hlev : T.sharedLevel (mark j false) (mark j true) =
      σ (R.tree.sharedLevel (mark j false) (mark j true)) := by
    change (R.tree.retimeClocks (c.clock t σ)).sharedLevel _ _ = _
    rw [rt_shared _ (clock_top c t σ) _ _ R.tree hns0, clock_free c R hR t σ hj.2]
  have hlevU := e.level (mark j false) (mark j true) hnd
  have hfun : (fun y => (markedFluctuation x.D j T y)^2) =
      (fun y => (markedFluctuation x.D j U y)^2) := by
    funext y
    unfold markedFluctuation
    rw [ite_eq_right hns, ite_eq_right hnsU, hlevU]
  have hN : x.D.N = f.m + 1 := f.size
  have hν := actualFree_atomless x.geometry.2.1 x.geometry.2.2.1
  change T.namedEval _ _ _ (fun y => (markedFluctuation x.D j T y)^2) = _
  rw [Rearranged.namedEval_eq _ _ _ e hnd, hfun,
    fluctuationTest_read x.D f.hm hN f.ht f.hc hν U hU (e.labels ▸ hLab) hj.1
      (fun r => r^2) (by norm_num), ite_eq_right hnsU, ← hlevU, hlev]
  exact replica_centered_second x.D f.ht.1 _

section Named

variable {O : Type} {N : ℕ} (Dm : AnisotropicSpinModel N) (μ : Paper.ParisiMeasure) (s : ℝ)
  (T : CompactTree O)

private theorem named_mono {f g : (O → Configuration N) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    T.namedEval Dm μ s f ≤ T.namedEval Dm μ s g := by
  unfold CompactTree.namedEval
  let t := (shapeOf T).1
  let _ := outcomeSingleton (S := Configuration N) t
  let _ : IsProbabilityMeasure (spinLaw Dm μ s t (shapeOf T).2) := spinLaw_probability _ _ _ _ _
  exact integral_mono Integrable.of_finite Integrable.of_finite (fun σ => h _)

private theorem named_nonneg {f : (O → Configuration N) → ℝ} (h : ∀ ω, 0 ≤ f ω) :
    0 ≤ T.namedEval Dm μ s f := by
  unfold CompactTree.namedEval
  exact integral_nonneg fun _ => h _

private theorem named_add (f g : (O → Configuration N) → ℝ) :
    T.namedEval Dm μ s (fun ω => f ω + g ω) = T.namedEval Dm μ s f + T.namedEval Dm μ s g := by
  unfold CompactTree.namedEval
  let t := (shapeOf T).1
  let _ := outcomeSingleton (S := Configuration N) t
  let _ : IsProbabilityMeasure (spinLaw Dm μ s t (shapeOf T).2) := spinLaw_probability _ _ _ _ _
  exact integral_add Integrable.of_finite Integrable.of_finite

private theorem named_const_mul (C : ℝ) (f : (O → Configuration N) → ℝ) :
    T.namedEval Dm μ s (fun ω => C * f ω) = C * T.namedEval Dm μ s f := by
  unfold CompactTree.namedEval
  exact integral_const_mul _ _

private theorem named_sum {ι : Type} (A : Finset ι) (f : ι → (O → Configuration N) → ℝ) :
    T.namedEval Dm μ s (fun ω => ∑ l ∈ A, f l ω) = ∑ l ∈ A, T.namedEval Dm μ s (f l) := by
  unfold CompactTree.namedEval
  let t := (shapeOf T).1
  let _ := outcomeSingleton (S := Configuration N) t
  let _ : IsProbabilityMeasure (spinLaw Dm μ s t (shapeOf T).2) := spinLaw_probability _ _ _ _ _
  exact integral_finsetSum _ (fun _ _ => Integrable.of_finite)

end Named

private theorem pow_le_one_add (z : ℝ) (hz : 0 ≤ z) (n : ℕ) : z^n ≤ 1 + z^(2*n) := by
  rcases le_total z 1 with h | h
  · exact (pow_le_one₀ hz h).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ h (by omega)).trans (le_add_of_nonneg_left zero_le_one)

private theorem one_add_pow_le (z : ℝ) (hz : 0 ≤ z) (n : ℕ) :
    (1+z)^n ≤ 2^n * (1 + z^(2*n)) := by
  rcases le_total z 1 with h | h
  · calc (1+z)^n ≤ 2^n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ ≤ 2^n*(1+z^(2*n)) :=
        le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  · calc (1+z)^n ≤ (2*z)^n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = 2^n * z^n := mul_pow _ _ _
      _ ≤ 2^n*(1+z^(2*n)) := mul_le_mul_of_nonneg_left (pow_le_one_add z hz n) (by positivity)

private theorem prod_le_sum_pow {ι : Type} [Fintype ι] [Nonempty ι] (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) : ∏ i, c i ≤ ∑ i, c i ^ Fintype.card ι := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  calc ∏ i, c i ≤ ∏ _i : ι, c i0 :=
        Finset.prod_le_prod₀ (fun i _ => hc i) (fun i _ => hi0 i (Finset.mem_univ _))
    _ = c i0 ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
    _ ≤ ∑ i, c i ^ Fintype.card ι :=
        Finset.single_le_sum (f := fun i => c i ^ Fintype.card ι)
          (fun i _ => pow_nonneg (hc i) _) (Finset.mem_univ i0)

private theorem young_power (h : ℕ) (y : ℝ) (xs : Fin h → ℝ) (hy : 0 ≤ y)
    (hx : ∀ l, 0 ≤ xs l) :
    y * ∏ l, (1 + xs l) ≤
      2^(h+1) * (h+1) * (1 + ((∑ l, xs l ^ (2*(h+1))) + y^(2*(h+1)))) := by
  let c : Option (Fin h) → ℝ := fun o => o.elim y (fun l => 1 + xs l)
  have hc : ∀ o, 0 ≤ c o := by
    intro o
    cases o with
    | none => exact hy
    | some l => exact add_nonneg zero_le_one (hx l)
  have hprod : y * ∏ l, (1 + xs l) = ∏ o, c o := by rw [Fintype.prod_option]; rfl
  have hcard : Fintype.card (Option (Fin h)) = h+1 := by simp
  have h1 := prod_le_sum_pow c hc
  rw [hcard, Fintype.sum_option] at h1
  rw [hprod]
  refine h1.trans ?_
  have hy' := pow_le_one_add y hy (h+1)
  have hsum : ∑ l, (1+xs l)^(h+1) ≤ ∑ l, 2^(h+1)*(1+xs l^(2*(h+1))) :=
    Finset.sum_le_sum (fun l _ => one_add_pow_le _ (hx l) _)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  have hS0 : 0 ≤ ∑ l, xs l ^ (2*(h+1)) := Finset.sum_nonneg (fun l _ => pow_nonneg (hx l) _)
  have hY0 : 0 ≤ y^(2*(h+1)) := pow_nonneg hy _
  have h2 : (1:ℝ) ≤ 2^(h+1) := one_le_pow₀ (by norm_num)
  have hh : (0:ℝ) ≤ h := Nat.cast_nonneg h
  change y^(h+1) + ∑ l, (1 + xs l)^(h+1) ≤ _
  set S := ∑ l, xs l ^ (2*(h+1))
  set Yp := y^(2*(h+1))
  calc y^(h+1) + ∑ l, (1 + xs l)^(h+1) ≤ (1 + Yp) + 2^(h+1)*(h+S) := add_le_add hy' hsum
    _ ≤ 2^(h+1)*(1+Yp) + 2^(h+1)*(h+S) :=
        add_le_add (le_mul_of_one_le_left (by positivity) h2) le_rfl
    _ = 2^(h+1)*((h+1) + S + Yp) := by ring
    _ ≤ 2^(h+1)*((h+1)*(1+(S+Yp))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ = _ := by ring

private theorem absorb (m h a k c0 : ℕ) (hh : h ≤ m+2) (hk : 2*a+c0+10 ≤ k) {Cd : ℝ}
    (hCd0 : 0 ≤ Cd) (hCd : Cd ≤ c0) :
    (2:ℝ)^(a*(m+1)^2) * (2^(h+1) * (h+1)) * (Cd + (h+1) * 2^(a*(m+1)^2)) ≤
      2^(k*(m+1)^2) := by
  have hP : (1:ℝ) ≤ 2^(a*(m+1)^2) := one_le_pow₀ (by norm_num)
  have hh1 : ((h:ℝ)+1) ≤ 2^(h+1) := by
    have := Nat.lt_two_pow_self (n := h+1)
    exact_mod_cast this.le
  have hc0 : Cd ≤ 2^c0 := hCd.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := c0)).le)
  have hA : Cd + (h+1) * 2^(a*(m+1)^2) ≤ 2^(c0+h+2) * 2^(a*(m+1)^2) := by
    have e1 : (2:ℝ)^c0 ≤ 2^(c0+h+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have e2 : (2:ℝ)^(h+1) ≤ 2^(c0+h+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have e3 : (2:ℝ)^(c0+h+2) = 2 * 2^(c0+h+1) := by rw [pow_succ]; ring
    nlinarith
  have hB : (2:ℝ)^(h+1) * ((h:ℝ)+1) ≤ 2^(h+1) * 2^(h+1) :=
    mul_le_mul_of_nonneg_left hh1 (by positivity)
  calc (2:ℝ)^(a*(m+1)^2) * (2^(h+1) * (h+1)) * (Cd + (h+1) * 2^(a*(m+1)^2))
      ≤ (2:ℝ)^(a*(m+1)^2) * (2^(h+1) * 2^(h+1)) * (2^(c0+h+2) * 2^(a*(m+1)^2)) := by
        gcongr
    _ = 2^(a*(m+1)^2 + (h+1) + (h+1) + (c0+h+2) + a*(m+1)^2) := by
        simp only [pow_add]; ring
    _ ≤ 2^(k*(m+1)^2) := by
        apply pow_le_pow_right₀ (by norm_num)
        have h1 : 1 ≤ (m+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos m)
        have h2 : m+1 ≤ (m+1)^2 := by nlinarith
        have h3 : (2*a+c0+10)*(m+1)^2 ≤ k*(m+1)^2 := Nat.mul_le_mul_right _ hk
        nlinarith

private theorem measurable_clock {Z : Type} [MeasurableSpace Z] {h a : ℕ}
    (c : ShortPanel h a) (t : Z → JointTimes h)
    (ht : ∀ i, Measurable (fun z => ShortPanel.localMark (t z) i)) :
    Measurable (fun p : Z × Times => c.clock (t p.1) p.2) := by
  have upd {q : ClockLevel} {v : Z × Times → ClockLevel} {g : Z × Times → Times}
      (hg : Measurable g) (hv : Measurable v) :
      Measurable (fun p => Function.update (g p) q (v p)) :=
    (measurable_update' (a := q)).comp (hg.prodMk hv)
  have fold (l : List (Fin h)) (g : Z × Times → Times) (hg : Measurable g) :
      Measurable (fun p : Z × Times =>
        l.foldl (fun τ i => Function.update τ (c.v i) ((t p.1).1 i)) (g p)) := by
    induction l generalizing g with
    | nil => exact hg
    | cons i l ih => exact ih _ (upd hg ((ht (some i)).comp measurable_fst))
  exact upd (upd (upd (fold _ _ measurable_snd) ((ht none).comp measurable_fst))
    measurable_const) measurable_const

private theorem measurable_allowed {X : Type} (R : Route X) :
    MeasurableSet {γ : Times | R.allowed γ} := by
  have hd (d : Draw) : MeasurableSet {γ : Times | d.Allows γ} := by
    cases d with
    | stay | join => simp [Draw.Allows]
    | birth q a b =>
      exact (Draw.measurableDomain a b).preimage (measurable_id.prodMk (measurable_pi_apply q))
  unfold Route.allowed
  induction R.draws with
  | nil => simp
  | cons d l ih =>
    simp only [List.forall_mem_cons, Set.ofPred_and]
    exact (hd d).inter ih

private theorem centered_bound (D : Trial) (q : Level) (v w : Configuration D.N) :
    |overlap D.N v w - expectedSelfOverlap D q| ≤ 2 := by
  have h := abs_vectorOverlap_le_one D.positiveSize v w
  have hm := Path.mean01 D q
  exact (abs_sub _ _).trans ((add_le_add h ((abs_of_nonneg hm.1).trans_le hm.2)).trans_eq (by norm_num))

private theorem marked_bound {O : Type} (D : Trial) (T : CompactTree (Name O)) (i : ℕ)
    (ω : Name O → Configuration D.N) : |markedFluctuation D i T ω| ≤ 2 := by
  unfold markedFluctuation
  split
  · norm_num
  · exact centered_bound D _ _ _

private theorem measurable_center (D : Trial) : Measurable (expectedSelfOverlap D) :=
  (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable

private theorem measurable_marked {Y O : Type} [MeasurableSpace Y] (D : Trial)
    (T : CompactTree (Name O)) (γ : Y → Times) (hγ : Measurable γ)
    (h₁ : ∀ y, γ y 1 = 1) (i : ℕ) (ω : Name O → Configuration D.N) :
    Measurable (fun y => markedFluctuation D i (T.retimeClocks (γ y)) ω) := by
  have he (y : Y) : markedFluctuation D i (T.retimeClocks (γ y)) ω =
      if T.shareLeaf (mark i false) (mark i true) then 0 else
        atPair i ω - expectedSelfOverlap D (γ y (T.sharedLevel (mark i false) (mark i true))) := by
    unfold markedFluctuation
    rw [propext (retime_shareLeaf _ _ _ _), retime_sharedLevel _ (h₁ y)]
  simp_rw [he]
  split_ifs
  · exact measurable_const
  · exact measurable_const.sub ((measurable_center D).comp ((measurable_pi_apply _).comp hγ))

private abbrev PanelSpins {s : ShortScope} {n : ℕ} (x : ShortCase s n) (h : ℕ) :=
  Name (JointName h) → Configuration x.D.N

private def panelEval {s : ShortScope} {n h a : ℕ} {x : ShortCase s n} {Z : Type}
    (f : ShortFrame x) (c : ShortPanel h a) (R : ShortRoute h) (t : Z → JointTimes h)
    (Y : Z × Times → PanelSpins x h → ℝ) (p : Z × Times) : ℝ :=
  if c.legal R (t p.1) p.2 then
    (c.tree R (t p.1) p.2).namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s (Y p)
  else 0

private theorem panel_representative {s : ShortScope} {n h a : ℕ} {x : ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (f : ShortFrame x) (c : ShortPanel h a)
    (R : ShortRoute h) (hR : R ∈ c.rs) (t : Z → JointTimes h)
    (ht : ∀ i, Measurable (fun z => ShortPanel.localMark (t z) i))
    (Y : Z × Times → PanelSpins x h → ℝ) (hm : ∀ ω, Measurable (fun p => Y p ω))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ p ω, |Y p ω| ≤ B) :
    ∃ P : Z × Times → ℝ, Measurable P ∧ (∀ p, ‖P p‖ ≤ B) ∧
      ∀ z, (prescribed (t z)).Pairwise (· ≤ ·) →
        ∀ σ, P (z, σ) = panelEval f c R t Y (z, σ) := by
  let γ (p : Z × Times) := c.clock (t p.1) p.2
  let H (p : Z × Times) : EndpointObservable x.D.N (Name (JointName h)) :=
    fun T _ ω => Y p (readName T ω)
  let E (p : Z × Times) :=
    endpointValue (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s id (H p)
      (R.tree.retimeClocks (γ p))
  have hγ : Measurable γ := measurable_clock c t ht
  have hH : ∀ T ω, Measurable (fun p : (Z × Times) × clocks T => H p.1 T p.2 ω) :=
    fun T ω => (hm (readName T ω)).comp measurable_fst
  have hE : Measurable E :=
    (times_family_eval _ (endpointValue_family_measurable _ _ _ H hH) R.tree).comp
      (measurable_id.prodMk hγ)
  have hEbd (p : Z × Times) : ‖E p‖ ≤ B := by
    let T := R.tree.retimeClocks (γ p)
    let S := (shapeOf T).1
    let q := (shapeOf T).2
    let P := spinLaw (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s S
      (mapClocks id S (CompactShape.clip 0 S q))
    let _ := outcomeSingleton (S := Configuration x.D.N) S
    let _ : IsProbabilityMeasure P := spinLaw_probability (trialCompleted x.D f.ht.1)
      x.D.profile.val x.D.s S (mapClocks id S (CompactShape.clip 0 S q))
    change ‖∫ ω, H p S q ω ∂P‖ ≤ B
    have hI := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => H p S q ω) (C := B)
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb p _)
    rwa [probReal_univ, mul_one] at hI
  have hLegal : MeasurableSet {p : Z × Times | c.legal R (t p.1) p.2} :=
    (measurable_allowed R).preimage hγ
  refine ⟨fun p => if c.legal R (t p.1) p.2 then E p else 0,
    Measurable.ite hLegal hE measurable_const, ?_, ?_⟩
  · intro p
    dsimp only
    split
    · exact hEbd p
    · simpa using hB
  · intro z hz σ
    simp only [panelEval]
    split_ifs with hl
    · have ho := panel_ordered c R hR (t z) σ hz hl
      let T := c.tree R (t z) σ
      let S := (shapeOf T).1
      let q := (shapeOf T).2
      let D := trialCompleted x.D f.ht.1
      change (∫ ω, H (z, σ) S q ω ∂spinLaw D x.D.profile.val x.D.s S
          (mapClocks id S (CompactShape.clip 0 S q))) =
        ∫ ω, H (z, σ) S q ω ∂spinLaw D x.D.profile.val x.D.s S q
      have he : CompactShape.clip 0 S q = q := CompactShape.clip_eq _ _ _ (Sites.forward 0 _ ho)
      rw [he, mapClocks_id]
    · rfl

private theorem section_regular {Z : Type} [MeasurableSpace Z] (P : Z × Times → ℝ)
    (hP : Measurable P) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ p, ‖P p‖ ≤ B) (z : Z) :
    Regular (fun σ => P (z, σ)) :=
  ⟨hP.comp (measurable_const.prodMk measurable_id), B, hB, fun σ => hb (z, σ)⟩

private theorem slot_integrable {Z : Type} [MeasurableSpace Z] {χ : Measure Z}
    [IsFiniteMeasure χ] (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (L : List ClockLevel) (F : Z × Times → ℝ) (hF : Measurable F)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, ‖F p‖ ≤ C) :
    Integrable (fun z => integrateSlots ν (fun σ => F (z, σ)) L id) χ := by
  have hm := (measurable_integrateSlots_family ν L F hF).comp
    (measurable_id.prodMk (measurable_const (a := (id : Times))))
  exact Integrable.of_bound hm.aestronglyMeasurable _
    (.of_forall fun z => integrateSlots_norm_le ν L _ hC (fun σ => hb (z, σ)) id)

private theorem integrand_bound {W : ℝ} (hW : 0 < W) {B0 : ℝ} (hB0 : 0 ≤ B0) {h : ℕ}
    (g mi mj : ℝ) (X : Fin h → ℝ) (hg : |g| ≤ B0 * ∏ l, (1 + |X l| / W)) :
    |g| * |mi| * mj^2 ≤ B0 * (2^(h+1) * ((h:ℝ)+1)) * W *
      (mj^2 + (∑ l, |X l / W|^(2*(h+1)) * mj^2) + |mi / W|^(2*(h+1)) * mj^2) := by
  have hy := young_power h (|mi|/W) (fun l => |X l|/W) (div_nonneg (abs_nonneg _) hW.le)
    (fun l => div_nonneg (abs_nonneg _) hW.le)
  have e1 : W * (|mi|/W) = |mi| := mul_div_cancel₀ _ hW.ne'
  have e2 : ∀ l, |X l / W| = |X l|/W := fun l => by rw [abs_div, abs_of_pos hW]
  have e3 : |mi / W| = |mi|/W := by rw [abs_div, abs_of_pos hW]
  have hP0 : 0 ≤ ∏ l, (1 + |X l| / W) :=
    Finset.prod_nonneg (fun l _ => add_nonneg zero_le_one (div_nonneg (abs_nonneg _) hW.le))
  calc |g| * |mi| * mj^2 ≤ (B0 * ∏ l, (1 + |X l| / W)) * |mi| * mj^2 := by gcongr
    _ = B0 * W * ((|mi|/W) * ∏ l, (1 + |X l| / W)) * mj^2 := by
        rw [show B0 * W * ((|mi|/W) * ∏ l, (1 + |X l| / W)) * mj^2 =
          B0 * (W * (|mi|/W)) * (∏ l, (1 + |X l| / W)) * mj^2 by ring, e1]
        ring
    _ ≤ B0 * W * (2^(h+1) * ((h:ℝ)+1) *
          (1 + ((∑ l, (|X l|/W) ^ (2*(h+1))) + (|mi|/W)^(2*(h+1))))) * mj^2 := by
        gcongr
    _ = _ := by
        simp_rw [e2, e3]
        rw [← Finset.sum_mul]
        ring

private theorem triple_bound {g m1 m2 B : ℝ} (hg : |g| ≤ B) (h1 : |m1| ≤ 2) (h2 : |m2| ≤ 2) :
    abs (|g| * |m1| * m2^2) ≤ B * 2 * 2^2 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hg
  have h3 : m2^2 ≤ 2^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [abs_of_nonneg (by positivity)]
  have : |g| * |m1| ≤ B * 2 := mul_le_mul hg h1 (abs_nonneg _) hB
  exact mul_le_mul this h3 (sq_nonneg _) (by positivity)

private theorem power_bound {W X m : ℝ} (hW : 0 < W) (e : ℕ) (hX : |X| ≤ 2) (hm : |m| ≤ 2) :
    abs (|X / W|^e * m^2) ≤ (2/W)^e * 2^2 := by
  have h3 : m^2 ≤ 2^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [abs_of_nonneg (by positivity)]
  have h4 : |X / W|^e ≤ (2/W)^e := by
    rw [abs_div, abs_of_pos hW]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hX hW.le) e
  exact mul_le_mul h4 h3 (sq_nonneg _) (by positivity)

private theorem square_bound {m : ℝ} (hm : |m| ≤ 2) : |m^2| ≤ 2^2 := by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hm 2

section Run

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]

private abbrev runMark (u : ShortRun x Z) (w : Word) (b : Bool) (i : Option (Fin (u.len w)))
    (z : Z) : Level := ShortPanel.localMark (u.upper w b z) i

private theorem local_marginals (u : ShortRun x Z) (hu : u.Valid) (w : Word)
    (hM : u.Marks w) (hS : u.Stage w) (b : Bool) :
    ∀ i, Measurable (runMark u w b i) ∧ u.χ.map (runMark u w b i) ≤ x.η₀ := by
  let _ : IsFiniteMeasure u.ζ := hu.finite
  obtain ⟨c, hc⟩ := hu.caps
  intro i
  cases i with
  | none => exact ⟨(hS.1 b).1, (hS.1 b).2.trans hc.sub⟩
  | some i =>
    exact ⟨hM.2.2.1 i, (rankHistory_marginal hu.growth.rankMeas hu.growth.rankDom
      hu.growth.markDom (hM.1 i)).trans hc.sub⟩

private theorem list_mass (u : ShortRun x Z) (hu : u.Valid) (w : Word)
    (hM : u.Marks w) (hS : u.Stage w) : u.χ.real univ ≤ 1 := by
  obtain ⟨hm, hmap⟩ := local_marginals u hu w hM hS false none
  have h1 := freeReal_mass x.D (hmap.trans (x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self))
  rwa [map_measureReal_apply hm MeasurableSet.univ, Set.preimage_univ] at h1

private theorem point_bound (f : ShortFrame x) {h a : ℕ} (c : ShortPanel h a) (R : ShortRoute h)
    (t : JointTimes h) (σ : Times) (i j : ℕ) (g0 : JointTest h x.D.N) {B0 : ℝ} (hB0 : 0 ≤ B0)
    (hW : 0 < x.W)
    (hg : ∀ y, |g0 y| ≤ B0 * ∏ l : Fin h, (1 + |overlap x.D.N (y (some l,false))
      (y (some l,true)) - expectedSelfOverlap x.D (t.1 l)| / x.W)) :
    (if c.legal R t σ then (c.tree R t σ).namedEval (trialCompleted x.D f.ht.1)
      x.D.profile.val x.D.s (fun y => |g0 (old y)| * |markedFluctuation x.D i (c.tree R t σ) y| *
        (markedFluctuation x.D j (c.tree R t σ) y)^2) else 0) ≤
    B0 * (2^(h+1) * ((h:ℝ)+1)) * x.W *
      ((if c.legal R t σ then (c.tree R t σ).namedEval (trialCompleted x.D f.ht.1)
        x.D.profile.val x.D.s (fun y => (markedFluctuation x.D j (c.tree R t σ) y)^2) else 0) +
       ∑ l : Fin h, c.cross f R t σ (some l) j (2*(h+1)) +
       c.taggedCross f R t σ i j (2*(h+1))) := by
  unfold ShortPanel.cross ShortPanel.taggedCross
  by_cases hl : c.legal R t σ
  · simp only [hl, ↓reduceIte]
    calc _ ≤ (c.tree R t σ).namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
          (fun y => B0 * (2^(h+1) * ((h:ℝ)+1)) * x.W *
            ((markedFluctuation x.D j (c.tree R t σ) y)^2 +
              (∑ l : Fin h, |(overlap x.D.N (y (.inl (some l,false))) (y (.inl (some l,true))) -
                expectedSelfOverlap x.D (ShortPanel.localMark t (some l))) / x.W|^(2*(h+1)) *
                  (markedFluctuation x.D j (c.tree R t σ) y)^2) +
              |markedFluctuation x.D i (c.tree R t σ) y / x.W|^(2*(h+1)) *
                (markedFluctuation x.D j (c.tree R t σ) y)^2)) := by
          apply named_mono
          intro ω
          exact integrand_bound hW hB0 _ _ _ _ (hg (old ω))
      _ = _ := by rw [named_const_mul, named_add, named_add, named_sum]
  · simp [hl]

private theorem slot_bound (ν : Measure ClockLevel) [IsFiniteMeasure ν] (L : List ClockLevel)
    {h : ℕ} (Fch Fc Ft : Times → ℝ) (Fl : Fin h → Times → ℝ) (C : ℝ)
    (h0 : ∀ σ, 0 ≤ Fch σ) (hc : Regular Fc) (hl : ∀ l, Regular (Fl l)) (ht : Regular Ft)
    (hpt : ∀ σ, Fch σ ≤ C * (Fc σ + ∑ l, Fl l σ + Ft σ)) :
    integrateSlots ν Fch L id ≤ C * (integrateSlots ν Fc L id +
      ∑ l, integrateSlots ν (Fl l) L id + integrateSlots ν Ft L id) := by
  have hs : Regular (fun σ => ∑ l, Fl l σ) := regular_finsetSum _ _ (fun l _ => hl l)
  have hReg : Regular (fun σ => C * (Fc σ + ∑ l, Fl l σ + Ft σ)) :=
    regular_mul (regular_const _) ((hc.add hs).add ht)
  refine (integrateSlots_mono ν L Fch _ h0 hReg hpt id).trans_eq ?_
  have hfac := integrateSlots_factor ν L (fun _ => C)
    (fun σ => Fc σ + ∑ l, Fl l σ + Ft σ) (fun _ _ _ _ => rfl) id
  rw [hfac, integrateSlots_add ν L _ _ (hc.add hs) ht, integrateSlots_add ν L _ _ hc hs,
    integrateSlots_finsetSum ν L _ _ (fun l _ => hl l)]

private theorem list_bound {χ : Measure Z} {h : ℕ}
    (Ich Ic It : Z → ℝ) (Il : Fin h → Z → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hIch : Integrable Ich χ) (hIc : Integrable Ic χ) (hIl : ∀ l, Integrable (Il l) χ)
    (hIt : Integrable It χ) (h0 : ∀ᵐ z ∂χ, 0 ≤ Ich z)
    (hpt : ∀ᵐ z ∂χ, Ich z ≤ C * (Ic z + ∑ l, Il l z + It z)) {Bc Bl : ℝ}
    (hBc : ∫ z, Ic z ∂χ ≤ Bc) (hBl : ∀ l, listAbs χ (Il l) ≤ Bl) (hBt : listAbs χ It ≤ Bl) :
    listAbs χ Ich ≤ C * (Bc + h * Bl + Bl) := by
  have hsum : Integrable (fun z => ∑ l, Il l z) χ := integrable_finsetSum _ (fun l _ => hIl l)
  have h1 : Integrable (fun z => Ic z + ∑ l, Il l z) χ := hIc.add hsum
  have h2 : Integrable (fun z => Ic z + ∑ l, Il l z + It z) χ := h1.add hIt
  have hR : Integrable (fun z => C * (Ic z + ∑ l, Il l z + It z)) χ := h2.const_mul C
  unfold listAbs
  calc ∫ z, |Ich z| ∂χ ≤ ∫ z, C * (Ic z + ∑ l, Il l z + It z) ∂χ := by
        apply integral_mono_ae hIch.abs hR
        filter_upwards [h0, hpt] with z h0 h1
        rw [abs_of_nonneg h0]
        exact h1
    _ = C * ((∫ z, Ic z ∂χ) + ∑ l, ∫ z, Il l z ∂χ + ∫ z, It z ∂χ) := by
        rw [integral_const_mul, integral_add h1 hIt, integral_add hIc hsum,
          integral_finsetSum _ (fun l _ => hIl l)]
    _ ≤ C * (Bc + h * Bl + Bl) := by
        apply mul_le_mul_of_nonneg_left _ hC
        have hl : ∀ l, ∫ z, Il l z ∂χ ≤ Bl := fun l =>
          (integral_mono (hIl l) (hIl l).abs (fun z => le_abs_self _)).trans (hBl l)
        have ht' : ∫ z, It z ∂χ ≤ Bl :=
          (integral_mono hIt hIt.abs (fun z => le_abs_self _)).trans hBt
        have hs : ∑ l, ∫ z, Il l z ∂χ ≤ h * Bl := by
          calc ∑ l, ∫ z, Il l z ∂χ ≤ ∑ _l : Fin h, Bl := Finset.sum_le_sum (fun l _ => hl l)
            _ = h * Bl := by simp
        linarith

private theorem final_price (m h a k c0 : ℕ) (hh : h ≤ m+2) (hk : 2*a+c0+10 ≤ k)
    {Cd W s2 r12 : ℝ} (hCd0 : 0 ≤ Cd) (hCd : Cd ≤ c0) (hW : 0 ≤ W) (hs2 : 0 ≤ s2)
    (hr12 : 0 ≤ r12) :
    (2:ℝ)^(a*(m+1)^2) * (2^(h+1) * ((h:ℝ)+1)) * W *
      (Cd * s2 + h * (Sides.price m a * (s2 + r12)) + Sides.price m a * (s2 + r12)) ≤
      Sides.price m k * (W * (s2 + r12)) := by
  have hab := absorb m h a k c0 hh hk hCd0 hCd
  unfold Sides.price
  set P : ℝ := (2:ℝ)^(a*(m+1)^2)
  have hP : 0 ≤ P := by positivity
  have hK1 : 0 ≤ (2:ℝ)^(h+1) * ((h:ℝ)+1) := by positivity
  have hS : 0 ≤ s2 + r12 := add_nonneg hs2 hr12
  have h1 : Cd * s2 + h * (P * (s2 + r12)) + P * (s2 + r12) ≤ (Cd + (h+1) * P) * (s2 + r12) := by
    have : Cd * s2 ≤ Cd * (s2 + r12) := mul_le_mul_of_nonneg_left (by linarith) hCd0
    nlinarith
  calc P * (2^(h+1) * ((h:ℝ)+1)) * W * (Cd * s2 + h * (P * (s2 + r12)) + P * (s2 + r12))
      ≤ P * (2^(h+1) * ((h:ℝ)+1)) * W * ((Cd + (h+1) * P) * (s2 + r12)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (P * (2^(h+1) * ((h:ℝ)+1)) * (Cd + (h+1) * P)) * (W * (s2 + r12)) := by ring
    _ ≤ 2^(k*(m+1)^2) * (W * (s2 + r12)) :=
        mul_le_mul_of_nonneg_right hab (mul_nonneg hW hS)

set_option maxHeartbeats 1000000 in
private theorem run_far_young (u : ShortRun x Z) (hu : u.Valid) (f : ShortFrame x) (w : Word)
    (a k c0 : ℕ) {Cd : ℝ} (hCd0 : 0 ≤ Cd) (hCd : Cd ≤ c0) (hk : 2*a+c0+10 ≤ k)
    (hVar : Integrable (replicaVariance x.D) (freeMeasure x.D))
    (hVarB : shortFreeVariance x.D ≤ Cd * x.star^2)
    (hLocal : u.Local f w a) (hCross : u.CrossPrice f w a) : u.Young f w k true := by
  obtain ⟨hM, hS, -, hGm, hTwig, -⟩ := hLocal
  intro a' ha' d T hMix i hi hUnch j hj hij hFresh b
  have hjc : d.charged T j := hFresh.mpr rfl
  obtain ⟨hR, hLive, hNotFree⟩ := hMix
  have : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
  have : IsFiniteMeasure u.χ := hu.listFinite
  have ht : ∀ i, Measurable (fun z => ShortPanel.localMark (u.upper w b z) i) :=
    fun i => (local_marginals u hu w hM hS b i).1
  have hDom : ∀ᵐ z ∂u.χ, (prescribed (u.upper w b z)).Pairwise (· ≤ ·) :=
    hS.2.2.mono (fun _ hz => (hz.2.2.2.2.2.2.2 b).1)
  have hN2 : 2 ≤ x.D.N := by have := f.size; have := f.hm; omega
  have hr : 0 < x.r := radius_pos (by omega)
  have hA1 : 1 ≤ x.A := x.one
  have hW : 0 < x.W := by
    change 0 < x.r * x.A^(89/100:ℝ)
    exact mul_pos hr (Real.rpow_pos_of_pos (by linarith) _)
  have hseed : u.seed ≤ 2 := by
    change (if u.mixed then 2 else 1) ≤ 2
    split <;> decide
  have hlen : u.len w ≤ w.length + 2 := Nat.add_le_add_left hseed _
  have he2 : 2 ≤ 2*(u.len w+1) := by omega
  have heven : Even (2*(u.len w+1)) := even_two_mul _
  have hemax : 2*(u.len w+1) ≤ 8*(w.length+3) := by omega
  have hC := hCross a' ha' d T ⟨hR, hLive, hNotFree⟩ j hjc b (2*(u.len w+1)) he2 heven hemax
  dsimp only at hC
  obtain ⟨hCl, hCt⟩ := hC
  have hCt' := hCt i hi hUnch

  have hB0 : (0:ℝ) ≤ 2^(a*(w.length+1)^2) := by positivity
  have hW2 : 0 ≤ 2/x.W := div_nonneg zero_le_two hW.le
  have hBg : (0:ℝ) ≤ 2^(a*(w.length+1)^2) * (1 + 2/x.W)^(u.len w) :=
    mul_nonneg hB0 (pow_nonneg (by linarith) _)
  have hTw : ∀ᵐ z ∂u.χ, ∀ y, |u.centered f w z y| ≤ 2^(a*(w.length+1)^2) *
      ∏ l : Fin (u.len w), (1 + |overlap x.D.N (y (some l,false)) (y (some l,true)) -
        expectedSelfOverlap x.D ((u.upper w b z).1 l)| / x.W) :=
    hTwig.mono fun z hz => hz.2.1
  have hGb : ∀ᵐ z ∂u.χ, ∀ y, |u.centered f w z y| ≤
      2^(a*(w.length+1)^2) * (1 + 2/x.W)^(u.len w) := hTw.mono fun z hz y => (hz y).trans (by
    apply mul_le_mul_of_nonneg_left _ hB0
    calc ∏ l : Fin (u.len w), (1 + |overlap x.D.N (y (some l,false)) (y (some l,true)) -
          expectedSelfOverlap x.D ((u.upper w b z).1 l)| / x.W)
        ≤ ∏ _l : Fin (u.len w), (1 + 2/x.W) :=
          Finset.prod_le_prod₀ (fun l _ => add_nonneg zero_le_one (div_nonneg (abs_nonneg _) hW.le))
            (fun l _ => add_le_add le_rfl (div_le_div_of_nonneg_right (centered_bound _ _ _ _) hW.le))
      _ = (1+2/x.W)^(u.len w) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])

  obtain ⟨g', hg'm, hg'b, hgae⟩ : ∃ g' : (JointName (u.len w) → Configuration x.D.N) → Z → ℝ,
      (∀ y, Measurable (g' y)) ∧
      (∀ y z, |g' y z| ≤ 2^(a*(w.length+1)^2) * (1 + 2/x.W)^(u.len w)) ∧
      ∀ᵐ z ∂u.χ, ∀ y, g' y z = u.centered f w z y := by
    set Bg : ℝ := 2^(a*(w.length+1)^2) * (1 + 2/x.W)^(u.len w)
    refine ⟨fun y z => max (-Bg) (min Bg ((hGm y).aemeasurable.mk _ z)),
      fun y => measurable_const.max (measurable_const.min (hGm y).aemeasurable.measurable_mk),
      fun y z => abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
    have h1 : ∀ᵐ z ∂u.χ, ∀ y, (hGm y).aemeasurable.mk _ z = u.centered f w z y :=
      ae_all_iff.mpr fun y => (hGm y).aemeasurable.ae_eq_mk.mono fun z hz => hz.symm
    filter_upwards [h1, hGb] with z h1 h2 y
    have hy := abs_le.mp (h2 y)
    simp only [h1 y, min_eq_right hy.2, max_eq_right hy.1]

  have hclk : Measurable (fun p : Z × Times => d.clock (u.upper w b p.1) p.2) :=
    measurable_clock d (u.upper w b) ht
  have hmf' : ∀ (r : ℕ) (ω : PanelSpins x (u.len w)), Measurable
      (fun p : Z × Times => markedFluctuation x.D r
        (T.tree.retimeClocks (d.clock (u.upper w b p.1) p.2)) ω) := fun r ω =>
    measurable_marked x.D T.tree (fun p : Z × Times => d.clock (u.upper w b p.1) p.2)
      hclk (fun p => clock_top d (u.upper w b p.1) p.2) r ω
  have htr : ∀ p : Z × Times, d.tree T (u.upper w b p.1) p.2 =
      T.tree.retimeClocks (d.clock (u.upper w b p.1) p.2) := fun p => rfl
  have hmf : ∀ (r : ℕ) (ω : PanelSpins x (u.len w)), Measurable
      (fun p : Z × Times => markedFluctuation x.D r (d.tree T (u.upper w b p.1) p.2) ω) := by
    intro r ω
    simp only [htr]
    exact hmf' r ω

  let Ych : Z × Times → PanelSpins x (u.len w) → ℝ := fun p ω =>
    |g' (old ω) p.1| * |markedFluctuation x.D i (d.tree T (u.upper w b p.1) p.2) ω| *
      (markedFluctuation x.D j (d.tree T (u.upper w b p.1) p.2) ω)^2
  let Yc : Z × Times → PanelSpins x (u.len w) → ℝ := fun p ω =>
    (markedFluctuation x.D j (d.tree T (u.upper w b p.1) p.2) ω)^2
  obtain ⟨Pch, hPchm, hPchb, hPche⟩ := panel_representative f d T hR (u.upper w b) ht Ych
    (fun ω => ((((hg'm _).comp measurable_fst).abs).mul (hmf i ω).abs).mul
      ((hmf j ω).pow_const 2))
    (B := 2^(a*(w.length+1)^2) * (1 + 2/x.W)^(u.len w) * 2 * 2^2)
    (mul_nonneg (mul_nonneg hBg zero_le_two) (by norm_num))
    (fun p ω => triple_bound (hg'b _ _) (marked_bound _ _ _ _) (marked_bound _ _ _ _))
  obtain ⟨Pc, hPcm, hPcb, hPce⟩ := panel_representative f d T hR (u.upper w b) ht Yc
    (fun ω => (hmf j ω).pow_const 2) (B := 2^2) (by positivity)
    (fun p ω => square_bound (marked_bound _ _ _ _))
  have hPB : (0:ℝ) ≤ (2/x.W)^(2*(u.len w+1)) * 2^2 := mul_nonneg (pow_nonneg hW2 _) (by norm_num)
  have hl_rep : ∀ l : Fin (u.len w), ∃ P : Z × Times → ℝ, Measurable P ∧
      (∀ p, ‖P p‖ ≤ (2/x.W)^(2*(u.len w+1)) * 2^2) ∧
      ∀ z, (prescribed (u.upper w b z)).Pairwise (· ≤ ·) →
        ∀ σ, P (z, σ) = d.cross f T (u.upper w b z) σ (some l) j (2*(u.len w+1)) := fun l =>
    panel_representative f d T hR (u.upper w b) ht
      (fun p ω => |(overlap x.D.N (ω (.inl (some l, false))) (ω (.inl (some l, true))) -
        expectedSelfOverlap x.D (ShortPanel.localMark (u.upper w b p.1) (some l))) / x.W|^
          (2*(u.len w+1)) * (markedFluctuation x.D j (d.tree T (u.upper w b p.1) p.2) ω)^2)
      (fun ω => ((((measurable_const.sub ((measurable_center x.D).comp
        ((ht (some l)).comp measurable_fst))).div_const x.W).abs).pow_const _).mul
          ((hmf j ω).pow_const 2))
      hPB (fun p ω => power_bound hW _ (centered_bound _ _ _ _) (marked_bound _ _ _ _))
  choose Pl hPlm hPlb hPle using hl_rep
  obtain ⟨Pt, hPtm, hPtb, hPte⟩ : ∃ P : Z × Times → ℝ, Measurable P ∧
      (∀ p, ‖P p‖ ≤ (2/x.W)^(2*(u.len w+1)) * 2^2) ∧
      ∀ z, (prescribed (u.upper w b z)).Pairwise (· ≤ ·) →
        ∀ σ, P (z, σ) = d.taggedCross f T (u.upper w b z) σ i j (2*(u.len w+1)) :=
    panel_representative f d T hR (u.upper w b) ht
      (fun p ω => |markedFluctuation x.D i (d.tree T (u.upper w b p.1) p.2) ω / x.W|^
        (2*(u.len w+1)) * (markedFluctuation x.D j (d.tree T (u.upper w b p.1) p.2) ω)^2)
      (fun ω => ((((hmf i ω).div_const x.W).abs).pow_const _).mul ((hmf j ω).pow_const 2))
      hPB (fun p ω => power_bound hW _ (marked_bound _ _ _ _) (marked_bound _ _ _ _))
  have hEch : ∀ z, (∀ y, g' y z = u.centered f w z y) → ∀ σ,
      panelEval f d T (u.upper w b) Ych (z, σ) = u.charge f w d T b i j z σ := by
    intro z hz σ
    simp only [panelEval, Ych, ShortRun.charge, hz]

  have hNonneg : ∀ z σ, 0 ≤ u.charge f w d T b i j z σ := by
    intro z σ
    simp only [ShortRun.charge]
    split
    · exact named_nonneg _ _ _ _ (fun ω => by positivity)
    · exact le_rfl
  have hSlot : ∀ᵐ z ∂u.χ,
      integrateSlots (freeMeasure x.D) (fun σ => u.charge f w d T b i j z σ) T.freeSlots id ≤
      2^(a*(w.length+1)^2) * (2^(u.len w+1) * ((u.len w:ℝ)+1)) * x.W *
        (integrateSlots (freeMeasure x.D) (fun σ => panelEval f d T (u.upper w b) Yc (z, σ))
          T.freeSlots id +
        ∑ l : Fin (u.len w), integrateSlots (freeMeasure x.D)
          (fun σ => d.cross f T (u.upper w b z) σ (some l) j (2*(u.len w+1))) T.freeSlots id +
        integrateSlots (freeMeasure x.D)
          (fun σ => d.taggedCross f T (u.upper w b z) σ i j (2*(u.len w+1))) T.freeSlots id) := by
    filter_upwards [hDom, hTw] with z hd hb
    have hRc : Regular (fun σ => panelEval f d T (u.upper w b) Yc (z, σ)) := by
      have := section_regular Pc hPcm (by positivity) hPcb z
      simpa only [hPce z hd] using this
    have hRl : ∀ l : Fin (u.len w),
        Regular (fun σ => d.cross f T (u.upper w b z) σ (some l) j (2*(u.len w+1))) := by
      intro l
      have := section_regular (Pl l) (hPlm l) (by positivity) (hPlb l) z
      simpa only [hPle l z hd] using this
    have hRt : Regular (fun σ => d.taggedCross f T (u.upper w b z) σ i j (2*(u.len w+1))) := by
      have := section_regular Pt hPtm (by positivity) hPtb z
      simpa only [hPte z hd] using this
    exact slot_bound (freeMeasure x.D) T.freeSlots _ _ _ _ _ (hNonneg z) hRc hRl hRt
      (fun σ => point_bound f d T (u.upper w b z) σ i j (u.centered f w z) hB0 hW hb)

  have hIch : Integrable (fun z => integrateSlots (freeMeasure x.D)
      (fun σ => u.charge f w d T b i j z σ) T.freeSlots id) u.χ := by
    refine (slot_integrable (freeMeasure x.D) T.freeSlots Pch hPchm (by positivity) hPchb).congr ?_
    filter_upwards [hDom, hgae] with z h1 h2
    exact congrArg (fun g => integrateSlots (freeMeasure x.D) g T.freeSlots id)
      (funext fun σ => (hPche z h1 σ).trans (hEch z h2 σ))
  have hIc : Integrable (fun z => integrateSlots (freeMeasure x.D)
      (fun σ => panelEval f d T (u.upper w b) Yc (z, σ)) T.freeSlots id) u.χ := by
    refine (slot_integrable (freeMeasure x.D) T.freeSlots Pc hPcm (by positivity) hPcb).congr ?_
    filter_upwards [hDom] with z h1
    exact congrArg (fun g => integrateSlots (freeMeasure x.D) g T.freeSlots id)
      (funext fun σ => hPce z h1 σ)

  have hLnd : T.freeSlots.Nodup := freeSlots_unique d.valid.fresh hR
  have hReg : Regular (fun σ : Times =>
      replicaVariance x.D (σ (T.tree.sharedLevel (mark j false) (mark j true)))) := by
    have hE (p : Level) : evenReplicaCharge x.D 1 p = replicaVariance x.D p := by
      unfold evenReplicaCharge
      simpa only [Nat.mul_one] using replica_centered_second x.D f.ht.1 p
    simp_rw [← hE]
    exact ⟨(evenReplicaCharge_measurable x.D f.ht.1 1).comp (measurable_pi_apply _),
      (2 : ℝ)^(2*1), by positivity, fun σ => evenReplicaCharge_bound x.D 1 _⟩
  have hPay : ∀ z, (prescribed (u.upper w b z)).Pairwise (· ≤ ·) →
      integrateSlots (freeMeasure x.D) (fun σ => panelEval f d T (u.upper w b) Yc (z, σ))
        T.freeSlots id ≤ Cd * x.star^2 := by
    intro z hz
    refine (integrateSlots_mono (freeMeasure x.D) T.freeSlots _ _ (fun σ => ?_) hReg
      (fun σ => ?_) id).trans ?_
    · unfold panelEval
      split
      · exact named_nonneg _ _ _ _ (fun ω => sq_nonneg _)
      · exact le_rfl
    · unfold panelEval
      split
      · rename_i hl
        exact (charged_square f d T hR hLive j hjc (u.upper w b z) σ hz hl).le
      · exact replicaVariance_nonneg _ _
    · exact (integrateSlots_pay_slot (freeMeasure x.D) (freeReal_mass x.D le_rfl) T.freeSlots
        hLnd _ hjc.2 _ (replicaVariance_nonneg x.D) hVar id).trans hVarB
  have hBc : ∫ z, integrateSlots (freeMeasure x.D)
      (fun σ => panelEval f d T (u.upper w b) Yc (z, σ)) T.freeSlots id ∂u.χ ≤ Cd * x.star^2 := by
    have hs2 : 0 ≤ Cd * x.star^2 := mul_nonneg hCd0 (sq_nonneg _)
    calc _ ≤ ∫ _z, Cd * x.star^2 ∂u.χ :=
          integral_mono_ae hIc (integrable_const _) (hDom.mono hPay)
      _ = u.χ.real univ * (Cd * x.star^2) := by rw [integral_const, smul_eq_mul]
      _ ≤ Cd * x.star^2 := mul_le_of_le_one_left hs2 (list_mass u hu w hM hS)
  have hBound := list_bound _ _ _ _ (by positivity) hIch hIc (fun l => (hCl (some l)).1) hCt'.1
    (.of_forall fun z => integrateSlots_nonneg _ _ _ (hNonneg z) id) hSlot hBc
    (fun l => (hCl (some l)).2) hCt'.2
  refine ⟨hIch, hBound.trans ?_⟩
  show _ ≤ Sides.price w.length k * (x.W * (x.star^2 + x.r^12))
  exact final_price w.length (u.len w) a k c0 hlen hk hCd0 hCd hW.le (sq_nonneg _) (by positivity)

end Run

private theorem defect_star {s : ShortScope} {n : ℕ} (x : ShortCase s n) {C : ℝ}
    (h : x.ρ * SKUpper.defect (atProfile x.O x.μ) ≤
      C * (pressureBudget n * (x.ρ / hardStart n)^(1/3:ℝ))) :
    SKUpper.defect x.D ≤ C * x.star^2 := by
  obtain ⟨hNO, -, hρO, -⟩ := x.time
  have hN : x.D.N = n := hNO
  have hρD : x.D.ρ = x.ρ := hρO
  have hn0 : 0 < n := by have := x.size; omega
  have hr : 0 < radius n := radius_pos hn0
  have hH : hardStart n = (radius n)^2 := rfl
  have hP : pressureBudget n = (radius n)^4 := rfl
  have hHpos : 0 < hardStart n := by rw [hH]; positivity
  have hρ : 0 < x.ρ := hHpos.trans_le x.hρ
  have hA0 : 0 < x.ρ / hardStart n := div_pos hρ hHpos
  have hρA : x.ρ = (radius n)^2 * (x.ρ / hardStart n) := by
    rw [← hH]; field_simp
  have hstar : x.star = radius n * (x.ρ / hardStart n)^(-(1/3:ℝ)) := by
    show radius x.D.N * (x.D.ρ / hardStart x.D.N)^(-(1/3:ℝ)) = _
    rw [hN, hρD]
  have hpow : ((x.ρ / hardStart n)^(-(1/3:ℝ)))^2 * (x.ρ / hardStart n) =
      (x.ρ / hardStart n)^(1/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le, ← Real.rpow_add_one hA0.ne']
    norm_num
  have hkey : x.ρ * (C * x.star^2) = C * (pressureBudget n * (x.ρ / hardStart n)^(1/3:ℝ)) := by
    rw [hstar, hP, ← hpow]
    nth_rewrite 1 [hρA]
    ring
  exact le_of_mul_le_mul_left (h.trans_eq hkey.symm) hρ

public theorem ShortFarYoung : SKSharp.ShortFarYoungStatement := by
  intro Z _ s a
  obtain ⟨C, hC, hEv⟩ := middleCoarseDefect s.beta
  filter_upwards [eventually_ge_atTop (2*a + ⌈C⌉₊ + 10)] with k hk
  filter_upwards [hEv] with n hn
  intro x _ u hu f w _ hP
  have hρ1 : x.ρ < 1 := by linarith [x.ht]
  have hdef := defect_star x (hn x.ρ x.hρ hρ1 x.O x.time x.ordinary x.μ x.penalty)
  exact run_far_young u hu f w a k ⌈C⌉₊ hC.le (Nat.le_ceil C) hk
    (replicaVariance_integrable x.D f.ht.1)
    ((replicaVariance_integral_le_defect x.D f.ht.1).trans hdef) hP.1 hP.2

end
end SKSharp.Short.Proofs
