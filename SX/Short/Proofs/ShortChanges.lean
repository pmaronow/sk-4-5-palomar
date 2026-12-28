module
public import SX.Short.Statements.Weights
import HeatCubicEndpointFamily
import HeatCubicSlotCharge
import HeatCubicSlotSum
import HeatCubicSlotFubini
import PlacementInnerSlots
import HeatFarFubini
import PlacementMultiplicity
import ShortMixedStampedRun
import UNearMaskReceipts
import UShortRankFamilyEnergy

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
open UpperFlank Heat Heat.Placement Heat.Sites Heat.MarkedNames Heat.Spine
open Heat.CompactShape Heat.CompactTree Cavity History Thermal

noncomputable section

private theorem named_abs_half {X : Type} {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (T : CompactTree X)
    (F G₀ G₁ : (X → Configuration n) → ℝ) (h : ∀ y, |F y| ≤ (G₀ y + G₁ y) / 2) :
    |T.namedEval D μ s F| ≤ (T.namedEval D μ s G₀ + T.namedEval D μ s G₁) / 2 := by
  let _ := outcomeFintype (Configuration n) (shapeOf T).1
  let _ := outcomeSingleton (S := Configuration n) (shapeOf T).1
  let _ := spinLaw_probability D μ s (shapeOf T).1 (shapeOf T).2
  change |∫ ω, F (readName (shapeOf T).1 ω) ∂spinLaw D μ s (shapeOf T).1 (shapeOf T).2| ≤
    ((∫ ω, G₀ (readName (shapeOf T).1 ω) ∂spinLaw D μ s (shapeOf T).1 (shapeOf T).2) +
      ∫ ω, G₁ (readName (shapeOf T).1 ω) ∂spinLaw D μ s (shapeOf T).1 (shapeOf T).2) / 2
  rw [← integral_add Integrable.of_finite Integrable.of_finite, ← integral_div]
  exact abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) Integrable.of_finite
      (.of_forall fun ω => h _))

private theorem named_nonneg {X : Type} {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (T : CompactTree X)
    (F : (X → Configuration n) → ℝ) (h : ∀ y, 0 ≤ F y) : 0 ≤ T.namedEval D μ s F :=
  integral_nonneg fun _ => h _

private theorem named_le {X : Type} {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (T : CompactTree X)
    (F : (X → Configuration n) → ℝ) {C : ℝ} (h : ∀ y, F y ≤ C) : T.namedEval D μ s F ≤ C := by
  let _ := outcomeFintype (Configuration n) (shapeOf T).1
  let _ := outcomeSingleton (S := Configuration n) (shapeOf T).1
  let _ := spinLaw_probability D μ s (shapeOf T).1 (shapeOf T).2
  change (∫ ω, F (readName (shapeOf T).1 ω) ∂spinLaw D μ s (shapeOf T).1 (shapeOf T).2) ≤ C
  calc
    _ ≤ ∫ _ω, C ∂spinLaw D μ s (shapeOf T).1 (shapeOf T).2 :=
      integral_mono Integrable.of_finite (integrable_const _) (fun ω => h _)
    _ = C := by rw [integral_const, probReal_univ, one_smul]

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

private theorem named_rep {s : ShortScope} {n h a : ℕ} {x : ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (f : ShortFrame x) (c : ShortPanel h a)
    (R : ShortRoute h) (hR : R ∈ c.rs) (t : Z → JointTimes h)
    (ht : ∀ i, Measurable (fun z => ShortPanel.localMark (t z) i))
    (Φ : Z × Times → PanelSpins x h → ℝ) (hm : ∀ ω, Measurable (fun p => Φ p ω)) :
    ∃ E : Z × Times → ℝ, Measurable E ∧
      ∀ z, (prescribed (t z)).Pairwise (· ≤ ·) → ∀ σ, c.legal R (t z) σ →
        E (z, σ) = (c.tree R (t z) σ).namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
          (Φ (z, σ)) := by
  let γ (p : Z × Times) := c.clock (t p.1) p.2
  let H (p : Z × Times) : EndpointObservable x.D.N (Name (JointName h)) :=
    fun T _ ω => Φ p (readName T ω)
  let E (p : Z × Times) :=
    endpointValue (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s id (H p)
      (R.tree.retimeClocks (γ p))
  have hγ : Measurable γ := measurable_clock c t ht
  have hH : ∀ T ω, Measurable (fun p : (Z × Times) × clocks T => H p.1 T p.2 ω) :=
    fun T ω => (hm (readName T ω)).comp measurable_fst
  have hE : Measurable E :=
    (times_family_eval _ (endpointValue_family_measurable _ _ _ H hH) R.tree).comp
      (measurable_id.prodMk hγ)
  refine ⟨E, hE, fun z hz σ hl => ?_⟩
  have ho := panel_ordered c R hR (t z) σ hz hl
  let T := c.tree R (t z) σ
  let S := (shapeOf T).1
  let q := (shapeOf T).2
  let D := trialCompleted x.D f.ht.1
  change (∫ ω, H (z, σ) S q ω ∂spinLaw D x.D.profile.val x.D.s S
      (mapClocks id S (CompactShape.clip 0 S q))) =
    ∫ ω, H (z, σ) S q ω ∂spinLaw D x.D.profile.val x.D.s S q
  have he : CompactShape.clip 0 S q = q := CompactShape.clip_eq _ _ _ (Sites.forward 0 _ ho)
  rw [he, mapClocks_id]

private theorem free_slots_data {h a : ℕ} (c : ShortPanel h a) (R : ShortRoute h)
    (hR : R ∈ c.rs) (ha : a ≤ 4) :
    R.freeSlots.Nodup ∧ (0 : ClockLevel) ∉ R.freeSlots ∧ R.freeSlots.length ≤ 8 := by
  have hsub := freeSlots_sub hR
  refine ⟨freeSlots_unique c.valid.fresh hR, ?_, ?_⟩
  · intro h0
    obtain ⟨z, hz, he⟩ := List.mem_map.mp (hsub.subset h0)
    exact (c.valid.fresh.2 z hz).1 he
  · have h1 := hsub.length_le
    have h2 := congrArg List.length c.valid.tags_eq
    rw [List.length_map] at h1
    rw [List.length_map, CompactRow.tags_card, Finset.card_range] at h2
    omega

private theorem reg_fsum {I : Type} (S : Finset I) (G : I → Times → ℝ)
    (h : ∀ i ∈ S, Regular (G i)) : Regular (fun σ => ∑ i ∈ S, G i σ) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Regular.zero : Regular (fun _ : Times => (0:ℝ)))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem cost_dom {Z I : Type} [MeasurableSpace Z] (χ : Measure Z) [IsFiniteMeasure χ]
    (ν : Measure ClockLevel) [IsFiniteMeasure ν] (L : List ClockLevel) (S : Finset I)
    (F : Z → Times → ℝ) (Fm : Z × Times → ℝ) (hFm : Measurable Fm)
    (G : I → Z → Times → ℝ) {c : ℝ} (hc : 0 ≤ c) (B : I → ℝ)
    (hae : ∀ᵐ z ∂χ, (∀ σ, Fm (z, σ) = F z σ) ∧ (∀ i ∈ S, Regular (G i z)) ∧
      ∀ σ, |F z σ| ≤ c * ∑ i ∈ S, G i z σ)
    (hG : ∀ i ∈ S, Integrable (fun z => integrateSlots ν (G i z) L id) χ ∧
      listAbs χ (fun z => integrateSlots ν (G i z) L id) ≤ B i) :
    Integrable (fun z => integrateSlots ν (F z) L id) χ ∧
      listAbs χ (fun z => integrateSlots ν (F z) L id) ≤ c * ∑ i ∈ S, B i := by
  let g (i : I) (z : Z) := integrateSlots ν (G i z) L id
  have hm : Measurable (fun z => integrateSlots ν (fun τ => Fm (z, τ)) L id) :=
    (measurable_integrateSlots_family ν L Fm hFm).comp (measurable_id.prodMk measurable_const)
  have heq : (fun z => integrateSlots ν (fun τ => Fm (z, τ)) L id) =ᵐ[χ]
      (fun z => integrateSlots ν (F z) L id) :=
    hae.mono fun z hz => congrArg (fun g => integrateSlots ν g L id) (funext hz.1)
  have hmeas : AEStronglyMeasurable (fun z => integrateSlots ν (F z) L id) χ :=
    hm.aestronglyMeasurable.congr heq
  have hpt : ∀ᵐ z ∂χ, ‖integrateSlots ν (F z) L id‖ ≤ c * ∑ i ∈ S, g i z := by
    filter_upwards [hae] with z hz
    obtain ⟨he, hreg, hle⟩ := hz
    have hRS : Regular (fun σ => c * ∑ i ∈ S, G i z σ) :=
      regular_mul (regular_const c) (reg_fsum S _ hreg)
    have hRF : Regular (F z) := by
      obtain ⟨C, hC, hb⟩ := hRS.bound
      refine ⟨?_, C, hC, fun σ => ?_⟩
      · have hFz : F z = fun σ => Fm (z, σ) := funext fun σ => (he σ).symm
        rw [hFz]
        exact hFm.comp (measurable_const.prodMk measurable_id)
      · rw [Real.norm_eq_abs]
        exact (hle σ).trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb σ))
    rw [Real.norm_eq_abs]
    calc |integrateSlots ν (F z) L id| ≤ integrateSlots ν (fun τ => |F z τ|) L id :=
          integrateSlots_abs_le hRF L id
      _ ≤ integrateSlots ν (fun σ => c * ∑ i ∈ S, G i z σ) L id :=
          integrateSlots_mono ν L _ _ (fun _ => abs_nonneg _) hRS hle id
      _ = c * ∑ i ∈ S, g i z :=
          (integrateSlots_factor ν L (fun _ => c) (fun σ => ∑ i ∈ S, G i z σ)
            (fun _ _ _ _ => rfl) id).trans (by rw [integrateSlots_finsetSum ν L S _ hreg id])
  have hInt : Integrable (fun z => c * ∑ i ∈ S, g i z) χ :=
    (integrable_finsetSum S fun i hi => (hG i hi).1).const_mul c
  have hF : Integrable (fun z => integrateSlots ν (F z) L id) χ := hInt.mono' hmeas hpt
  refine ⟨hF, ?_⟩
  unfold listAbs
  calc ∫ z, |integrateSlots ν (F z) L id| ∂χ ≤ ∫ z, c * ∑ i ∈ S, g i z ∂χ :=
        integral_mono_ae hF.abs hInt (hpt.mono fun z hz => by rwa [Real.norm_eq_abs] at hz)
    _ = c * ∑ i ∈ S, ∫ z, g i z ∂χ := by
        rw [integral_const_mul, integral_finsetSum S fun i hi => (hG i hi).1]
    _ ≤ c * ∑ i ∈ S, B i := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) hc
        exact (integral_mono (hG i hi).1 (hG i hi).1.abs fun z => le_abs_self _).trans (hG i hi).2

section Run

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]

private theorem coeff_zero {h a : ℕ} (f : ShortFrame x) (c : ShortPanel h a) (R : ShortRoute h)
    (t : JointTimes h) (σ : Times) (hl : ¬c.legal R t σ) : c.coeff f R t σ = 0 := by
  obtain ⟨d, hd, hn⟩ : ∃ d ∈ R.draws, ¬d.Allows (c.clock t σ) := by
    by_contra hcon
    exact hl (fun d hd => by_contra fun h => hcon ⟨d, hd, h⟩)
  have hfac : R.factor (CompactWeights.ofFree x.D.s (freeMeasure x.D)) (c.clock t σ) = 0 := by
    unfold Route.factor
    exact List.prod_eq_zero (List.mem_map.mpr ⟨d, hd, by simp [Draw.gate, hn]⟩)
  unfold ShortPanel.coeff
  rw [hfac, zero_mul]

private theorem readPair_eq (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    (d : ShortPanel (u.len w) 2) (T : ShortRoute (u.len w)) (b : Bool) (j : ℕ) (z : Z) (σ : Times)
    (hl : d.legal T (u.upper w b z) σ) :
    u.readPair f w d T b j z σ =
      (d.tree T (u.upper w b z) σ).namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
        (fun y => |u.centered f w z (old y)| *
          (markedFluctuation x.D j (d.tree T (u.upper w b z) σ) y)^2) := by
  simp only [ShortRun.readPair, hl, ↓reduceIte]

private theorem readPair_nonneg (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    (d : ShortPanel (u.len w) 2) (T : ShortRoute (u.len w)) (b : Bool) (j : ℕ) (z : Z)
    (σ : Times) : 0 ≤ u.readPair f w d T b j z σ := by
  by_cases hl : d.legal T (u.upper w b z) σ
  · rw [readPair_eq u f w d T b j z σ hl]
    exact named_nonneg _ _ _ _ _ fun y => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  · simp only [ShortRun.readPair, hl, ↓reduceIte, le_refl]

private theorem readPair_le (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    (d : ShortPanel (u.len w) 2) (T : ShortRoute (u.len w)) (b : Bool) (j : ℕ) (z : Z)
    (σ : Times) :
    u.readPair f w d T b j z σ ≤ (∑ y, |u.centered f w z y|) * 4 := by
  have hC : 0 ≤ ∑ y, |u.centered f w z y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hl : d.legal T (u.upper w b z) σ
  · rw [readPair_eq u f w d T b j z σ hl]
    refine named_le _ _ _ _ _ fun y => ?_
    have hm := marked_bound x.D (d.tree T (u.upper w b z) σ) j y
    have h4 : (markedFluctuation x.D j (d.tree T (u.upper w b z) σ) y)^2 ≤ 4 := by
      nlinarith [abs_nonneg (markedFluctuation x.D j (d.tree T (u.upper w b z) σ) y),
        sq_abs (markedFluctuation x.D j (d.tree T (u.upper w b z) σ) y)]
    exact mul_le_mul (Finset.single_le_sum (f := fun y => |u.centered f w z y|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (old y))) h4 (sq_nonneg _) hC
  · simp only [ShortRun.readPair, hl, ↓reduceIte]
    positivity

private theorem phys_le (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    (d : ShortPanel (u.len w) 2) (T : ShortRoute (u.len w)) (b : Bool) (z : Z) (σ : Times)
    (hl : d.legal T (u.upper w b z) σ) :
    |u.physical f w d T b z σ| ≤
      (u.readPair f w d T b 0 z σ + u.readPair f w d T b 1 z σ) / 2 := by
  rw [readPair_eq u f w d T b 0 z σ hl, readPair_eq u f w d T b 1 z σ hl]
  change |(d.tree T (u.upper w b z) σ).namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
    (fun y => u.centered f w z (old y) *
      ∏ i ∈ Finset.range 2, markedFluctuation x.D i (d.tree T (u.upper w b z) σ) y)| ≤ _
  refine named_abs_half _ _ _ _ _ _ _ fun y => ?_
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  set G := u.centered f w z (old y)
  set m₀ := markedFluctuation x.D 0 (d.tree T (u.upper w b z) σ) y
  set m₁ := markedFluctuation x.D 1 (d.tree T (u.upper w b z) σ) y
  rw [abs_mul, abs_mul]
  have h2 : 2 * (|m₀| * |m₁|) ≤ m₀^2 + m₁^2 := by
    nlinarith [sq_nonneg (|m₀| - |m₁|), sq_abs m₀, sq_abs m₁]
  have hG := abs_nonneg G
  nlinarith [mul_le_mul_of_nonneg_left h2 hG]

private theorem splitMass_nonneg (u : ShortRun x Z) (w : Word) (z : Z)
    (hδ : 0 < u.δ w.length z) (y : Level) : 0 ≤ u.splitMass w y z := by
  unfold ShortRun.splitMass
  split_ifs
  · exact inv_nonneg.mpr hδ.le
  · exact le_rfl

private theorem turn_point (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    (d : ShortPanel (u.len w) 2) (T : ShortRoute (u.len w)) (z : Z)
    (hδ : 0 < u.δ w.length z) {P : ℝ} (hP : 0 ≤ P) (hdens : 0 ≤ x.density)
    (hco : ∀ σ, u.outside w d T z σ →
      |u.scalar f w d T true z σ - u.scalar f w d T false z σ| ≤ P * x.density * u.δ w.length z)
    (σ : Times) :
    |u.slopePart f w d T z σ| ≤
      P / 2 * ∑ j ∈ Finset.range 2, u.Weight w none z σ * u.readPair f w d T false j z σ := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change _ ≤ P / 2 * (x.density * u.readPair f w d T false 0 z σ +
    x.density * u.readPair f w d T false 1 z σ)
  have h0 := readPair_nonneg u f w d T false 0 z σ
  have h1 := readPair_nonneg u f w d T false 1 z σ
  unfold ShortRun.slopePart
  split_ifs with hout
  · have hph := phys_le u f w d T false z σ (hout.2 false)
    have hc := hco σ hout
    rw [abs_div, abs_of_pos hδ, abs_mul, div_le_iff₀ hδ]
    calc _ ≤ (P * x.density * u.δ w.length z) *
          ((u.readPair f w d T false 0 z σ + u.readPair f w d T false 1 z σ) / 2) :=
          mul_le_mul hc hph (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [abs_zero]
    positivity

private theorem flip_point (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    (d : ShortPanel (u.len w) 2) (T : ShortRoute (u.len w)) (z : Z)
    (hδ : 0 < u.δ w.length z) {K : ℝ} (hK : 0 ≤ K)
    (hcoef : ∀ b σ, |d.coeff f T (u.upper w b z) σ| ≤ K) (σ : Times) :
    |u.swept f w d T z σ| ≤
      K / 2 * ∑ i ∈ T.freeSlots.toFinset ×ˢ ((Finset.univ : Finset Bool) ×ˢ Finset.range 2),
        u.Weight w (some i.1) z σ * u.readPair f w d T i.2.1 i.2.2 z σ := by
  let rp := fun (p : Bool × ℕ) => u.readPair f w d T p.1 p.2 z σ
  let sm := fun (r : Level) => u.splitMass w (σ r) z
  have hrp (p : Bool × ℕ) : 0 ≤ rp p := readPair_nonneg u f w d T p.1 p.2 z σ
  have hsm (r : Level) : 0 ≤ sm r := splitMass_nonneg u w z hδ _
  have hsplit : ∑ i ∈ T.freeSlots.toFinset ×ˢ ((Finset.univ : Finset Bool) ×ˢ Finset.range 2),
      u.Weight w (some i.1) z σ * u.readPair f w d T i.2.1 i.2.2 z σ =
      (∑ r ∈ T.freeSlots.toFinset, sm r) *
        ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range 2, rp p := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    rfl
  have hQ : ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range 2, rp p =
      rp (true, 0) + rp (true, 1) + (rp (false, 0) + rp (false, 1)) := by
    simp [Finset.sum_product, Finset.sum_range_succ]
  have hQn : 0 ≤ ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range 2, rp p :=
    Finset.sum_nonneg fun p _ => hrp p
  rw [hsplit]
  unfold ShortRun.swept
  split_ifs with hhit
  · obtain ⟨r, hr, hwin⟩ := hhit
    have hb (b : Bool) : |u.scalar f w d T b z σ * u.physical f w d T b z σ| ≤
        K * ((rp (b, 0) + rp (b, 1)) / 2) := by
      by_cases hl : d.legal T (u.upper w b z) σ
      · rw [abs_mul]
        exact mul_le_mul (hcoef b σ) (phys_le u f w d T b z σ hl) (abs_nonneg _) hK
      · rw [show u.scalar f w d T b z σ = 0 from coeff_zero f d T _ σ hl, zero_mul, abs_zero]
        have := hrp (b, 0)
        have := hrp (b, 1)
        positivity
    have hnum : |u.scalar f w d T true z σ * u.physical f w d T true z σ -
        u.scalar f w d T false z σ * u.physical f w d T false z σ| ≤
        K / 2 * ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range 2, rp p := by
      rw [hQ]
      calc _ ≤ _ := abs_sub _ _
        _ ≤ K * ((rp (true, 0) + rp (true, 1)) / 2) + K * ((rp (false, 0) + rp (false, 1)) / 2) :=
            add_le_add (hb true) (hb false)
        _ = _ := by ring
    have hsum : (u.δ w.length z)⁻¹ ≤ ∑ r' ∈ T.freeSlots.toFinset, sm r' := by
      have he : sm r = (u.δ w.length z)⁻¹ := by
        simp only [sm, ShortRun.splitMass, hwin, ↓reduceIte]
      rw [← he]
      exact Finset.single_le_sum (fun r' _ => hsm r') (List.mem_toFinset.mpr hr)
    rw [abs_div, abs_of_pos hδ, div_eq_mul_inv]
    calc _ ≤ (K / 2 * ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range 2, rp p) *
          ∑ r' ∈ T.freeSlots.toFinset, sm r' :=
          mul_le_mul hnum hsum (inv_nonneg.mpr hδ.le) (by positivity)
      _ = _ := by ring
  · rw [abs_zero]
    have := Finset.sum_nonneg fun r (_ : r ∈ T.freeSlots.toFinset) => hsm r
    positivity

private theorem marks_meas (u : ShortRun x Z) (w : Word) (hM : u.Marks w) (hS : u.Stage w)
    (b : Bool) (i : Option (Fin (u.len w))) :
    Measurable (fun z => ShortPanel.localMark (u.upper w b z) i) := by
  cases i with
  | none => exact (hS.1 b).1
  | some i => exact hM.2.2.1 i

private theorem delta_meas (u : ShortRun x Z) (hu : u.Valid) (m : ℕ) :
    Measurable (u.δ m) := by
  let _ : IsFiniteMeasure u.ζ := hu.finite
  have hv := varianceMap_continuous x.geometry.2.1
  have h1 (l : ℝ) : Measurable (fun z => (varianceMap x.D (rankMark u.ζ l (u.o z)) : ℝ)) :=
    measurable_subtype_coe.comp (hv.measurable.comp ((rankMark_measurable _ _).comp
      hu.growth.rankMeas))
  exact (h1 _).sub (h1 _)

private theorem coeff_meas (f : ShortFrame x) {h a : ℕ} (c : ShortPanel h a) (R : ShortRoute h)
    (t : Z → JointTimes h) (ht : ∀ i, Measurable (fun z => ShortPanel.localMark (t z) i)) :
    Measurable (fun p : Z × Times => c.coeff f R (t p.1) p.2) := by
  let _ : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
  have hγ := measurable_clock c t ht
  have hTT : TreeTestMeasurable (fun (_ : Unit) =>
      scalarFactor f.Q x.D.profile.val (Heat.Sites.pair (none, false) (none, true) :
        (JointName h → Bool) → ℝ) (Finset.range a)) := fun t =>
    ((scalar_admissible f.Q x.D.profile.val _ (fun z => (pair_abs _ _ z).le) _).meas t).comp
      measurable_snd
  exact ((Route.factor_measurable (CompactWeights.ofFree_left_measurable x.D.s (freeMeasure x.D))
    (CompactWeights.ofFree_right_measurable x.D.s (freeMeasure x.D)) R).comp hγ).mul
    ((times_eval _ hTT R.tree).comp hγ)

private theorem legal_meas {h a : ℕ} (c : ShortPanel h a) (R : ShortRoute h)
    (t : Z → JointTimes h) (ht : ∀ i, Measurable (fun z => ShortPanel.localMark (t z) i)) :
    MeasurableSet {p : Z × Times | c.legal R (t p.1) p.2} :=
  (measurable_allowed R).preimage (measurable_clock c t ht)

private def Good (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    (Gm : Z → JointTest (u.len w) x.D.N) (z : Z) : Prop :=
  (∀ y, Gm z y = u.centered f w z y) ∧ ∀ b, (prescribed (u.upper w b z)).Pairwise (· ≤ ·)

private theorem phys_rep (u : ShortRun x Z) (f : ShortFrame x) (w : Word) (hM : u.Marks w)
    (hS : u.Stage w) (Gm : Z → JointTest (u.len w) x.D.N) (hGm : ∀ y, Measurable fun z => Gm z y)
    (d : ShortPanel (u.len w) 2) (T : ShortRoute (u.len w)) (hT : T ∈ d.rs) (b : Bool) :
    ∃ E : Z × Times → ℝ, Measurable E ∧ ∀ z, Good u f w Gm z → ∀ σ,
      d.legal T (u.upper w b z) σ → E (z, σ) = u.physical f w d T b z σ := by
  have ht := marks_meas u w hM hS b
  have hγ := measurable_clock d (u.upper w b) ht
  let Φ (p : Z × Times) (ω : PanelSpins x (u.len w)) : ℝ :=
    Gm p.1 (old ω) * ∏ i ∈ Finset.range 2,
      markedFluctuation x.D i (d.tree T (u.upper w b p.1) p.2) ω
  have hΦ (ω : PanelSpins x (u.len w)) : Measurable (fun p => Φ p ω) :=
    ((hGm (old ω)).comp measurable_fst).mul (Finset.measurable_prod _ fun i _ =>
      measurable_marked x.D T.tree _ hγ (fun p => clock_top d _ p.2) i ω)
  obtain ⟨E, hE, hEq⟩ := named_rep f d T hT (u.upper w b) ht Φ hΦ
  refine ⟨E, hE, fun z hz σ hl => ?_⟩
  rw [hEq z (hz.2 b) σ hl]
  have hG : Gm z = u.centered f w z := funext hz.1
  simp only [Φ, hG]
  rfl

private theorem rp_rep (u : ShortRun x Z) (f : ShortFrame x) (w : Word) (hM : u.Marks w)
    (hS : u.Stage w) (Gm : Z → JointTest (u.len w) x.D.N) (hGm : ∀ y, Measurable fun z => Gm z y)
    (d : ShortPanel (u.len w) 2) (T : ShortRoute (u.len w)) (hT : T ∈ d.rs) (b : Bool) (j : ℕ) :
    ∃ E : Z × Times → ℝ, Measurable E ∧ ∀ z, Good u f w Gm z → ∀ σ,
      E (z, σ) = u.readPair f w d T b j z σ := by
  have ht := marks_meas u w hM hS b
  have hγ := measurable_clock d (u.upper w b) ht
  let Φ (p : Z × Times) (ω : PanelSpins x (u.len w)) : ℝ :=
    |Gm p.1 (old ω)| * (markedFluctuation x.D j (d.tree T (u.upper w b p.1) p.2) ω)^2
  have hΦ (ω : PanelSpins x (u.len w)) : Measurable (fun p => Φ p ω) :=
    ((hGm (old ω)).comp measurable_fst).abs.mul
      ((measurable_marked x.D T.tree _ hγ (fun p => clock_top d _ p.2) j ω).pow_const 2)
  obtain ⟨E, hE, hEq⟩ := named_rep f d T hT (u.upper w b) ht Φ hΦ
  refine ⟨fun p => if d.legal T (u.upper w b p.1) p.2 then E p else 0,
    Measurable.ite (legal_meas d T _ ht) hE measurable_const, fun z hz σ => ?_⟩
  by_cases hl : d.legal T (u.upper w b z) σ
  · simp only [hl, ↓reduceIte]
    rw [hEq z (hz.2 b) σ hl, readPair_eq u f w d T b j z σ hl]
    have hG : Gm z = u.centered f w z := funext hz.1
    simp only [Φ, hG]
  · simp only [hl, ↓reduceIte, ShortRun.readPair]

private theorem hit_meas (u : ShortRun x Z) (w : Word) (hS : u.Stage w)
    (T : ShortRoute (u.len w)) : MeasurableSet {p : Z × Times | u.hit w T p.1 p.2} := by
  have he : {p : Z × Times | u.hit w T p.1 p.2} =
      ⋃ r ∈ T.freeSlots.toFinset, ({p : Z × Times | u.p w.length false p.1 ≤ p.2 r} ∩
        {p : Z × Times | p.2 r ≤ u.p w.length true p.1}) := by
    ext p
    simp only [ShortRun.hit, ShortRun.window, Set.mem_ofPred_eq, Set.mem_iUnion,
      List.mem_toFinset, exists_prop, Set.mem_inter_iff, Set.mem_Icc]
  rw [he]
  refine Finset.measurableSet_biUnion _ fun r _ => ?_
  exact (measurableSet_le ((hS.1 false).1.comp measurable_fst)
    ((measurable_pi_apply r).comp measurable_snd)).inter
    (measurableSet_le ((measurable_pi_apply r).comp measurable_snd)
      ((hS.1 true).1.comp measurable_fst))

private theorem outside_meas (u : ShortRun x Z) (w : Word) (hM : u.Marks w) (hS : u.Stage w)
    (d : ShortPanel (u.len w) 2) (T : ShortRoute (u.len w)) :
    MeasurableSet {p : Z × Times | u.outside w d T p.1 p.2} := by
  have he : {p : Z × Times | u.outside w d T p.1 p.2} =
      {p : Z × Times | u.hit w T p.1 p.2}ᶜ ∩
        ({p : Z × Times | d.legal T (u.upper w false p.1) p.2} ∩
          {p : Z × Times | d.legal T (u.upper w true p.1) p.2}) := by
    ext p
    simp only [ShortRun.outside, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
      Bool.forall_bool]
  rw [he]
  exact (hit_meas u w hS T).compl.inter ((legal_meas d T _ (marks_meas u w hM hS false)).inter
    (legal_meas d T _ (marks_meas u w hM hS true)))

private theorem turn_rep (u : ShortRun x Z) (hu : u.Valid) (f : ShortFrame x) (w : Word)
    (hM : u.Marks w) (hS : u.Stage w) (Gm : Z → JointTest (u.len w) x.D.N)
    (hGm : ∀ y, Measurable fun z => Gm z y)
    (d : ShortPanel (u.len w) 2) (T : ShortRoute (u.len w)) (hT : T ∈ d.rs) :
    ∃ F : Z × Times → ℝ, Measurable F ∧ ∀ z, Good u f w Gm z → ∀ σ,
      F (z, σ) = u.slopePart f w d T z σ := by
  obtain ⟨E, hE, hEq⟩ := phys_rep u f w hM hS Gm hGm d T hT false
  have hC (b : Bool) := coeff_meas f d T (u.upper w b) (marks_meas u w hM hS b)
  refine ⟨fun p => if u.outside w d T p.1 p.2 then
      (d.coeff f T (u.upper w true p.1) p.2 - d.coeff f T (u.upper w false p.1) p.2) * E p /
        u.δ w.length p.1 else 0,
    Measurable.ite (outside_meas u w hM hS d T)
      ((((hC true).sub (hC false)).mul hE).div ((delta_meas u hu _).comp measurable_fst))
      measurable_const, fun z hz σ => ?_⟩
  by_cases ho : u.outside w d T z σ
  · simp only [ho, ↓reduceIte, ShortRun.slopePart]
    rw [hEq z hz σ (ho.2 false)]
  · simp only [ho, ↓reduceIte, ShortRun.slopePart]

private theorem flip_rep (u : ShortRun x Z) (hu : u.Valid) (f : ShortFrame x) (w : Word)
    (hM : u.Marks w) (hS : u.Stage w) (Gm : Z → JointTest (u.len w) x.D.N)
    (hGm : ∀ y, Measurable fun z => Gm z y)
    (d : ShortPanel (u.len w) 2) (T : ShortRoute (u.len w)) (hT : T ∈ d.rs) :
    ∃ F : Z × Times → ℝ, Measurable F ∧ ∀ z, Good u f w Gm z → ∀ σ,
      F (z, σ) = u.swept f w d T z σ := by
  have hP (b : Bool) := phys_rep u f w hM hS Gm hGm d T hT b
  choose E hE hEq using hP
  have hC (b : Bool) := coeff_meas f d T (u.upper w b) (marks_meas u w hM hS b)
  have hprod (b : Bool) (z : Z) (hz : Good u f w Gm z) (σ : Times) :
      d.coeff f T (u.upper w b z) σ * E b (z, σ) =
        u.scalar f w d T b z σ * u.physical f w d T b z σ := by
    by_cases hl : d.legal T (u.upper w b z) σ
    · rw [hEq b z hz σ hl]
    · change d.coeff f T (u.upper w b z) σ * E b (z, σ) =
        d.coeff f T (u.upper w b z) σ * u.physical f w d T b z σ
      rw [coeff_zero f d T _ σ hl, zero_mul, zero_mul]
  refine ⟨fun p => if u.hit w T p.1 p.2 then
      (d.coeff f T (u.upper w true p.1) p.2 * E true p -
        d.coeff f T (u.upper w false p.1) p.2 * E false p) / u.δ w.length p.1 else 0,
    Measurable.ite (hit_meas u w hS T)
      ((((hC true).mul (hE true)).sub ((hC false).mul (hE false))).div
        ((delta_meas u hu _).comp measurable_fst)) measurable_const, fun z hz σ => ?_⟩
  by_cases hh : u.hit w T z σ
  · simp only [hh, ↓reduceIte, ShortRun.swept]
    rw [hprod true z hz σ, hprod false z hz σ]
  · simp only [hh, ↓reduceIte, ShortRun.swept]

private theorem rp_regular (u : ShortRun x Z) (f : ShortFrame x) (w : Word) (hM : u.Marks w)
    (hS : u.Stage w) (Gm : Z → JointTest (u.len w) x.D.N) (hGm : ∀ y, Measurable fun z => Gm z y)
    (d : ShortPanel (u.len w) 2) (T : ShortRoute (u.len w)) (hT : T ∈ d.rs) (b : Bool) (j : ℕ)
    (z : Z) (hz : Good u f w Gm z) : Regular (fun σ => u.readPair f w d T b j z σ) := by
  obtain ⟨E, hE, hEq⟩ := rp_rep u f w hM hS Gm hGm d T hT b j
  have he : (fun σ => u.readPair f w d T b j z σ) = fun σ => E (z, σ) :=
    funext fun σ => (hEq z hz σ).symm
  refine ⟨he ▸ hE.comp (measurable_const.prodMk measurable_id), (∑ y, |u.centered f w z y|) * 4,
    by positivity, fun σ => ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (readPair_nonneg u f w d T b j z σ)]
  exact readPair_le u f w d T b j z σ

private theorem split_regular (u : ShortRun x Z) (w : Word) (z : Z) (r : Level) :
    Regular (fun σ : Times => u.splitMass w (σ r) z) := by
  refine ⟨Measurable.ite (measurableSet_Icc.preimage (measurable_pi_apply r)) measurable_const
    measurable_const, |(u.δ w.length z)⁻¹|, abs_nonneg _, fun σ => ?_⟩
  unfold ShortRun.splitMass
  split_ifs
  · rw [Real.norm_eq_abs]
  · simp

private theorem density_nonneg : 0 ≤ x.density := by
  have hA0 : 0 < x.A := lt_of_lt_of_le one_pos x.one
  show 0 ≤ upperSlope x.A x.v
  unfold upperSlope
  exact mul_nonneg (Real.rpow_nonneg hA0.le _) (Real.sqrt_nonneg _)

private theorem rate_split (u : ShortRun x Z) (w : Word) :
    ∃ Lq Oq : ℝ, 0 ≤ Lq ∧ 0 ≤ Oq ∧ ∀ k,
      u.localRate w k = Sides.price w.length k * Lq ∧
      u.otherRate w k = Sides.price w.length k * Oq := by
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hA1 : 1 ≤ x.A := x.one
  have hA0 : 0 < x.A := lt_of_lt_of_le one_pos hA1
  have hv : 0 < x.v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 _) x.high
  have hdens : 0 ≤ x.density := density_nonneg
  have hdl : 0 ≤ u.depthLoss w := by
    unfold ShortRun.depthLoss
    have h1 := Real.log_nonneg hA1
    have hj : (0 : ℝ) ≤ (u.j : ℝ) := Nat.cast_nonneg _
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ (u.j : ℝ) + 1 by linarith)
    have h3 : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
    linarith
  have hrV : 0 ≤ x.radiusV := by
    unfold ShortCase.radiusV
    exact mul_nonneg hr.le (Real.rpow_nonneg (mul_nonneg hA0.le hv.le) _)
  have hH : 0 ≤ x.H := by
    show 0 ≤ rankWidth x.r x.A
    unfold rankWidth
    exact mul_nonneg hr.le (Real.rpow_nonneg hA0.le _)
  have hW : 0 ≤ x.W := by
    show 0 ≤ UpperFlank.width x.r x.A
    unfold UpperFlank.width
    exact mul_nonneg hr.le (Real.rpow_nonneg hA0.le _)
  have hΘ : 0 ≤ u.Θ := by
    unfold ShortRun.Θ
    split_ifs
    · exact hH
    · norm_num
  have hS : 0 ≤ u.S := by
    unfold ShortRun.S
    split_ifs
    · exact mul_nonneg hH hW
    · exact hH
    · exact hW
  have hstar : 0 ≤ x.star := by
    unfold ShortCase.star
    exact mul_nonneg hr.le (Real.rpow_nonneg hA0.le _)
  have hr12 : 0 ≤ x.r ^ 12 := pow_nonneg hr.le _
  have hloc : 0 ≤ (if w.length = 0 then u.Θ / u.S * x.radiusV else 1) := by
    split_ifs
    · exact mul_nonneg (div_nonneg hΘ hS) hrV
    · norm_num
  have hoth : 0 ≤ (if w.length = 0 then u.Θ / u.S * (x.star^3 + x.r^12 / x.star)
      else x.star^2 + x.r^12) := by
    split_ifs
    · exact mul_nonneg (div_nonneg hΘ hS) (add_nonneg (pow_nonneg hstar _) (div_nonneg hr12 hstar))
    · exact add_nonneg (pow_nonneg hstar _) hr12
  refine ⟨x.density * u.depthLoss w * x.v * x.radiusV^2 * x.A^(1/5:ℝ) *
      (if w.length = 0 then u.Θ / u.S * x.radiusV else 1),
    x.density * u.depthLoss w * (if w.length = 0 then u.Θ / u.S * (x.star^3 + x.r^12 / x.star)
      else x.star^2 + x.r^12), ?_, ?_, fun k => ⟨?_, ?_⟩⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hdens hdl) hv.le)
      (sq_nonneg _)) (Real.rpow_nonneg hA0.le _)) hloc
  · exact mul_nonneg (mul_nonneg hdens hdl) hoth
  · unfold ShortRun.localRate ShortRun.rateBase
    ring
  · unfold ShortRun.otherRate ShortRun.rateBase
    ring

private theorem price_mono (m a k : ℕ) (h : a ≤ k) : Sides.price m a ≤ Sides.price m k := by
  unfold Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private theorem count_le (u : ShortRun x Z) (w : Word) (Kc k : ℕ) (hk : 9 * Kc + 4 ≤ k) :
    16 * (2:ℝ)^(Kc * (u.len w + 1)^2) ≤ Sides.price w.length k := by
  have hseed : u.seed ≤ 2 := by
    change (if u.mixed then 2 else 1) ≤ 2
    split <;> decide
  have h3 : u.len w + 1 ≤ 3 * (w.length + 1) := by
    show w.length + u.seed + 1 ≤ 3 * (w.length + 1)
    omega
  have h9 : (u.len w + 1)^2 ≤ 9 * (w.length + 1)^2 :=
    calc (u.len w + 1)^2 ≤ (3 * (w.length + 1))^2 := Nat.pow_le_pow_left h3 2
      _ = 9 * (w.length + 1)^2 := by ring
  have h1 : 1 ≤ (w.length + 1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hexp : Kc * (u.len w + 1)^2 + 4 ≤ k * (w.length + 1)^2 :=
    calc Kc * (u.len w + 1)^2 + 4 ≤ Kc * (9 * (w.length + 1)^2) + 4 * (w.length + 1)^2 :=
          add_le_add (Nat.mul_le_mul_left _ h9) (by omega)
      _ = (9 * Kc + 4) * (w.length + 1)^2 := by ring
      _ ≤ k * (w.length + 1)^2 := Nat.mul_le_mul_right _ hk
  unfold Sides.price
  calc 16 * (2:ℝ)^(Kc * (u.len w + 1)^2) = (2:ℝ)^(Kc * (u.len w + 1)^2 + 4) := by
        rw [pow_add]; norm_num; ring
    _ ≤ (2:ℝ)^(k * (w.length + 1)^2) := pow_le_pow_right₀ (by norm_num) hexp

private theorem changes_run (u : ShortRun x Z) (hu : u.Valid) (f : ShortFrame x) (w : Word)
    (a k Kc : ℕ)
    (hPC : ∀ d : ShortPanel (u.len w) 2, ∀ R ∈ d.rs, ∀ t σ,
      |d.coeff f R t σ| ≤ (2:ℝ)^(Kc * (u.len w + 1)^2))
    (hk : 9 * Kc + a + 4 ≤ k) (hLoc : u.Local f w a) (hCoef : u.Coefficient f w a)
    (hNear : u.PairCharge f w true a) (hFar : u.PairCharge f w false a) :
    u.Changes f w k := by
  intro d T hoff
  dsimp only
  obtain ⟨hM, hS, -, hAE, -, -⟩ := hLoc
  have hT : T ∈ d.rs := hoff.1
  let _ : IsFiniteMeasure u.χ := hu.listFinite
  let _ : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
  let Gm : Z → JointTest (u.len w) x.D.N := fun z y => (hAE y).mk _ z
  have hGm : ∀ y, Measurable fun z => Gm z y := fun y => (hAE y).stronglyMeasurable_mk.measurable
  have hGae : ∀ᵐ z ∂u.χ, ∀ y, Gm z y = u.centered f w z y :=
    ae_all_iff.mpr fun y => (hAE y).ae_eq_mk.symm
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hA0 : 0 < x.A := lt_of_lt_of_le one_pos x.one
  have hdens : 0 ≤ x.density := density_nonneg
  have hPa : 0 ≤ Sides.price w.length a := (Sides.price_pos _ _).le
  have hPk : 0 ≤ Sides.price w.length k := (Sides.price_pos _ _).le
  have hPak : Sides.price w.length a ≤ Sides.price w.length k := price_mono _ _ _ (by omega)
  have hgood : ∀ᵐ z ∂u.χ, Good u f w Gm z ∧ 0 < u.δ w.length z ∧
      (∀ σ, u.outside w d T z σ →
        |u.scalar f w d T true z σ - u.scalar f w d T false z σ| ≤
          Sides.price w.length a * x.density * u.δ w.length z) := by
    filter_upwards [hGae, hS.2.2, hCoef d T hoff] with z h1 h2 h3
    exact ⟨⟨h1, fun b => (h2.2.2.2.2.2.2.2 b).1⟩, (upperShift_pos hr hA0 _).trans_le h2.1, h3⟩
  obtain ⟨Lq, Oq, hLq, hOq, hrate⟩ := rate_split u w
  have pay : ∀ o, u.allowed w T o → ∀ j ∈ Finset.range 2, ∀ b,
      u.payAt w T o (u.readPair f w d T b j)
        (if u.near w d T o j then u.localRate w a else u.otherRate w a) := by
    intro o ho j hj b
    by_cases hn : u.near w d T o j
    · have h := hNear d T hoff o ho j hj (iff_of_true hn rfl) b
      simp only [hn, ↓reduceIte]
      simpa using h
    · have h := hFar d T hoff o ho j hj (iff_of_false hn Bool.false_ne_true) b
      simp only [hn, ↓reduceIte]
      simpa using h
  have hB (o : Option Level) (j : ℕ) :
      (if u.near w d T o j then u.localRate w a else u.otherRate w a) ≤
        Sides.price w.length a * (Lq + Oq) := by
    rw [(hrate a).1, (hrate a).2]
    split_ifs
    · exact mul_le_mul_of_nonneg_left (by linarith) hPa
    · exact mul_le_mul_of_nonneg_left (by linarith) hPa
  have hfinal : Sides.price w.length k * (u.localRate w k + u.otherRate w k) =
      Sides.price w.length k * (Sides.price w.length k * (Lq + Oq)) := by
    rw [(hrate k).1, (hrate k).2]
    ring
  rw [hfinal]
  have hLO : 0 ≤ Lq + Oq := add_nonneg hLq hOq
  constructor
  · obtain ⟨F, hF, hFe⟩ := turn_rep u hu f w hM hS Gm hGm d T hT
    have h := cost_dom u.χ (freeMeasure x.D) T.freeSlots (Finset.range 2) (u.slopePart f w d T)
      F hF (fun j z σ => u.Weight w none z σ * u.readPair f w d T false j z σ)
      (c := Sides.price w.length a / 2) (by positivity)
      (fun j => if u.near w d T none j then u.localRate w a else u.otherRate w a)
      (by
        filter_upwards [hgood] with z hz
        exact ⟨hFe z hz.1, fun j _ => regular_mul (regular_const _)
          (rp_regular u f w hM hS Gm hGm d T hT false j z hz.1),
          turn_point u f w d T z hz.2.1 hPa hdens hz.2.2⟩)
      (fun j hj => pay none (fun t ht => by simp at ht) j hj false)
    refine ⟨h.1, h.2.trans ?_⟩
    calc _ ≤ Sides.price w.length a / 2 *
          ∑ _j ∈ Finset.range 2, Sides.price w.length a * (Lq + Oq) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hB none j) (by positivity)
      _ = Sides.price w.length a * (Sides.price w.length a * (Lq + Oq)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ _ := mul_le_mul hPak (mul_le_mul_of_nonneg_right hPak hLO) (by positivity) hPk
  · obtain ⟨F, hF, hFe⟩ := flip_rep u hu f w hM hS Gm hGm d T hT
    let S := T.freeSlots.toFinset ×ˢ ((Finset.univ : Finset Bool) ×ˢ Finset.range 2)
    let K : ℝ := (2:ℝ)^(Kc * (u.len w + 1)^2)
    have hK : 0 ≤ K := by positivity
    have h := cost_dom u.χ (freeMeasure x.D) T.freeSlots S (u.swept f w d T) F hF
      (fun i z σ => u.Weight w (some i.1) z σ * u.readPair f w d T i.2.1 i.2.2 z σ)
      (c := K / 2) (by positivity)
      (fun i => if u.near w d T (some i.1) i.2.2 then u.localRate w a else u.otherRate w a)
      (by
        filter_upwards [hgood] with z hz
        exact ⟨hFe z hz.1, fun i _ => regular_mul (split_regular u w z i.1)
          (rp_regular u f w hM hS Gm hGm d T hT i.2.1 i.2.2 z hz.1),
          flip_point u f w d T z hz.2.1 hK (fun b σ => hPC d T hT _ σ)⟩)
      (fun i hi => by
        have h1 := Finset.mem_product.mp hi
        have h2 := Finset.mem_product.mp h1.2
        refine pay (some i.1) (fun t ht => ?_) i.2.2 h2.2 i.2.1
        rw [Option.mem_def, Option.some_inj] at ht
        exact ht ▸ List.mem_toFinset.mp h1.1)
    refine ⟨h.1, h.2.trans ?_⟩
    have hcard : (S.card : ℝ) ≤ 32 := by
      have hlen := (free_slots_data d T hT (by norm_num)).2.2
      have hc : S.card ≤ 32 := by
        simp only [S, Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_range]
        have := List.toFinset_card_le T.freeSlots
        omega
      exact_mod_cast hc
    have h16 := count_le u w Kc k (by omega)
    calc _ ≤ K / 2 * ∑ _i ∈ S, Sides.price w.length a * (Lq + Oq) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hB _ _) (by positivity)
      _ = K / 2 * (S.card * (Sides.price w.length a * (Lq + Oq))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ K / 2 * (32 * (Sides.price w.length a * (Lq + Oq))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
            (by positivity)
      _ = (16 * K) * (Sides.price w.length a * (Lq + Oq)) := by ring
      _ ≤ _ := mul_le_mul h16 (mul_le_mul_of_nonneg_right hPak hLO) (by positivity) hPk

end Run

public theorem ShortChanges : SKSharp.ShortChangesStatement := by
  intro hPC Z _ s a
  obtain ⟨Kc, hKc⟩ := hPC
  filter_upwards [eventually_ge_atTop (9 * Kc + a + 4)] with k hk
  refine .of_forall fun n x _ u hu f w _ h => ?_
  exact changes_run u hu f w a k Kc
    (fun d R hR t σ => (hKc d (by simp)).2 f R hR t σ) hk h.1.1 h.1.2 h.2.1 h.2.2

end
end SKSharp.Short.Proofs
