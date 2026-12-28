module
public import SKUpper.Statements.III.SingleForkMixedPartsV4
import SKUpper.Assemblies.III.ReservedPrivateForkChargeV6
import all SKUpper.Marked.GenealogyRanks
import all SKUpper.W.K_marked_single_fork_masked_outer_2c715a306620.Main

noncomputable section
open MeasureTheory Set Filter
open scoped Classical

namespace SKUpper.Route.MixedRank

open private SourceRow SourceRow.input HistoryMatch HistoryMatch.fixed HistoryMatch.rebase
  HistoryMatch.move HistoryMatch.legalMove HistoryMatch.integral_transport AppendMatch
  LegalMove legalValue measurable_legalValue measurable_legalInput measurable_on_moveCells
  retimeSkeleton MoveCell moveKey_left moveKey_right rebasedMove rebasedChoice
  MoveChoiceMatch MoveMatch matchAppends choiceAddress_owner rankEval_congr
  rankSections_of_inputs ae_rankChoice ae_freeRank MeasurableSourceFamily measurable_rankedEvaluation
  from SKUpper.W.K_marked_single_fork_masked_outer_2c715a306620.Main
open private measurable_legalChoice from SKUpper.Marked.GenealogyRanks

private structure RetimedRead {D : Trial} (A : ConnectedAppends D 2) where
  value : (u : A.FirstChoice) → A.SecondChoice u → ℝ
  onSchedule : ConnectedSummand A.base → (Level ≃o Level) → ℝ
  measurable_onSchedule : ∀ {I : Type} [MeasurableSpace I] (X : ConnectedSummand A.base)
    (e : I → Level ≃o Level), (∀ r, Measurable (fun x => e x r)) →
      Measurable (fun x => onSchedule X (e x))
  transport : ∀ {u₀ u : A.FirstChoice} {v₀ : A.SecondChoice u₀} {v : A.SecondChoice u}
    {e : Level ≃o Level}
    {C : HistoryMatch (u₀.apply A.first).after (u.apply A.first).after e},
    AppendMatch C (v₀.apply (A.second u₀)) (v.apply (A.second u)) →
    (∀ i, C.spin ((u₀.apply A.first).keep.spin i) = (u.apply A.first).keep.spin i) →
    C.spin (u₀.apply A.first).first = (u.apply A.first).first →
    C.spin (u₀.apply A.first).second = (u.apply A.first).second →
    LegalMove D A.base.skeleton u →
    LegalMove D (u.apply A.first).after.skeleton v →
    value u v = onSchedule (A.summand u₀ v₀) e
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  abs_le : ∀ u v, |value u v| ≤ bound

set_option maxHeartbeats 1000000 in
private theorem measurable_innerInput {I : Type} [MeasurableSpace I] {D : Trial}
    (A : ConnectedAppends D 2) (test : RetimedRead A)
    (base : A.FirstChoice) (u : I → A.FirstChoice)
    (hu : ∀ x, LegalMove D A.base.skeleton (u x))
    (e : I → Level ≃o Level) (he : ∀ r, Measurable (fun x => e x r))
    (C : ∀ x, HistoryMatch (base.apply A.first).after ((u x).apply A.first).after (e x))
    (hO : ∀ x i, (C x).spin ((base.apply A.first).keep.spin i) = ((u x).apply A.first).keep.spin i)
    (hL : ∀ x, (C x).spin (base.apply A.first).first = ((u x).apply A.first).first)
    (hR : ∀ x, (C x).spin (base.apply A.first).second = ((u x).apply A.first).second)
    (row : SourceRow (base.apply A.first).arity)
    {a b : I → AddressChoice (base.apply A.first).after.vertices} {w : I → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hw : Measurable w) :
    let T (x : I) := retimeSkeleton (base.apply A.first).after.skeleton (e x)
    Measurable (legalValue {x | LegalMove D (T x) (row.input (a x) (b x) (w x))}
      (fun x => test.value (u x) ((C x).move (row.input (a x) (b x) (w x))))) := by
  classical
  let H := (base.apply A.first).after
  let T (x : I) := retimeSkeleton H.skeleton (e x)
  let L := {x | LegalMove D (T x) (row.input (a x) (b x) (w x))}
  have hl (i : Fin (H.vertices+1)) : Measurable (fun x => (T x).level i) := he (H.skeleton.level i)
  have hLset : MeasurableSet L :=
    measurable_legalInput D T row hl (fun i => hl (H.skeleton.parent i)) ha hb hw
  apply measurable_legalValue L hLset
  let Ta (x : L) := T x
  let aa (x : L) := a x
  let bb (x : L) := b x
  let ww (x : L) := w x
  let v (x : L) : A.SecondChoice (u x) := (C x).move (row.input (aa x) (bb x) (ww x))
  apply measurable_on_moveCells D Ta (fun i => (hl i).comp measurable_subtype_coe)
    (a := aa) (b := bb) (w := ww) (ha.comp measurable_subtype_coe) (hb.comp measurable_subtype_coe)
    (hw.comp measurable_subtype_coe) (fun x => test.value (u x) (v x))
  intro c x₀ E hE hme
  let Q := MoveCell D Ta aa bb ww c
  have hTime (x : Q) (i : Fin (H.vertices+1)) :
      E x (e x₀.1 (H.skeleton.level i)) = e x.1 (H.skeleton.level i) := hE x (.inl i)
  let B (x : Q) := (C x₀.1).rebase (C x.1) (E x) (hTime x)
  have aMatch (x : Q) := moveKey_left (x₀.2.trans x.2.symm)
  have bMatch (x : Q) := moveKey_right (x₀.2.trans x.2.symm)
  have mv (x : Q) : MoveMatch D (B x) (v x₀.1) (v x.1) :=
    rebasedMove (C x₀.1) (C x.1) (hTime x) D row
      (rebasedChoice (C x₀.1) (C x.1) (hTime x) D (aMatch x).1 (aMatch x).2 (hE x (.inr 2)))
      (rebasedChoice (C x₀.1) (C x.1) (hTime x) D (bMatch x).1 (bMatch x).2 (hE x (.inr 3)))
      (hE x (.inr 4))
  have hv (x : L) : LegalMove D ((u x).apply A.first).after.skeleton (v x) :=
    ((C x).legalMove D _).2 x.property
  let M (x : Q) := Classical.choice (matchAppends (B x) _ _ (A.secondGeometry (u x₀.1))
    (A.secondGeometry (u x.1)) (mv x) (hv x₀.1) (hv x.1))
  have eq (x : Q) :
      test.value (u x.1) (v x.1) =
        test.onSchedule (A.summand (u x₀.1) (v x₀.1)) (E x) := by
    have hi (i : Fin (base.apply A.first).arity) :
        (B x).spin ((C x₀.1).spin i) = (C x.1).spin i := by
      simp [B, HistoryMatch.rebase]
    apply test.transport (M x) _ _ _ (hu x.1) (hv x.1)
    · intro i
      rw [← hO x₀.1 i, hi, hO]
    · rw [← hL x₀.1, hi, hL]
    · rw [← hR x₀.1, hi, hR]
  change Measurable (fun x : Q => test.value (u x.1) (v x.1))
  simp_rw [eq]
  exact test.measurable_onSchedule _ E hme

set_option maxHeartbeats 1000000 in
private theorem measurable_integral_on_firstCell {I : Type} [MeasurableSpace I] {D : Trial}
    (A : ConnectedAppends D 2) (test : RetimedRead A)
    (base : A.FirstChoice) (u : I → A.FirstChoice)
    (hu : ∀ x, LegalMove D A.base.skeleton (u x))
    (e : I → Level ≃o Level) (he : ∀ r, Measurable (fun x => e x r))
    (C : ∀ x, HistoryMatch (base.apply A.first).after ((u x).apply A.first).after (e x))
    (hO : ∀ x i, (C x).spin ((base.apply A.first).keep.spin i) = ((u x).apply A.first).keep.spin i)
    (hL : ∀ x, (C x).spin (base.apply A.first).first = ((u x).apply A.first).first)
    (hR : ∀ x, (C x).spin (base.apply A.first).second = ((u x).apply A.first).second) :
    Measurable (fun x => withinMoveIntegral (D := D) ((u x).apply A.first).after
      (test.value (u x))) := by
  classical
  let H := (base.apply A.first).after
  let T (x : I) := retimeSkeleton H.skeleton (e x)
  let f (x : I) (v : WithinMove H.vertices (base.apply A.first).arity) : ℝ :=
    if LegalMove D (T x) v then test.value (u x) ((C x).move v) else 0
  have meas {J : Type} [MeasurableSpace J] (g : J → I) (hg : Measurable g)
      (row : SourceRow (base.apply A.first).arity)
      {a b : J → AddressChoice H.vertices} {w : J → ℝ}
      (ha : Measurable a) (hb : Measurable b) (hw : Measurable w) :
      Measurable (fun x => f (g x) (row.input (a x) (b x) (w x))) := by
    have hm := measurable_innerInput A test base (u ∘ g) (fun x => hu (g x)) (e ∘ g)
      (fun r => (he r).comp hg) (fun x => C (g x)) (fun x => hO (g x))
      (fun x => hL (g x)) (fun x => hR (g x)) row ha hb hw
    convert hm using 1
    funext x
    simp only [f, legalValue, indicator_apply, mem_ofPred_eq, T, H, Function.comp_apply]
  let bad : AddressChoice H.vertices := .inl 0
  have measF : MeasurableSourceFamily (fun x => singleForkWithinTests (f x)) := by
    refine ⟨?_,?_,?_,?_,?_,measurable_const⟩
    · intro i j
      by_cases h : i ≠ j
      · simp only [singleForkWithinTests, dite_eq_left h]
        exact meas id measurable_id (.old i j h) (a := fun _ => bad) (b := fun _ => bad)
          (w := fun _ => 0) measurable_const measurable_const measurable_const
      · simp only [singleForkWithinTests, dite_eq_right h]
        exact measurable_const
    · intro i
      exact meas Prod.fst measurable_fst (.fresh i) (a := Prod.snd) (b := fun _ => bad)
        (w := fun _ => 0) measurable_snd measurable_const measurable_const
    · exact meas (J := I × AddressChoice H.vertices × AddressChoice H.vertices)
        Prod.fst measurable_fst .separate (a := fun z => z.2.1) (b := fun z => z.2.2)
        (w := fun _ => 0) measurable_snd.fst measurable_snd.snd measurable_const
    · exact meas Prod.fst measurable_fst .same (a := Prod.snd) (b := fun _ => bad)
        (w := fun _ => 0) measurable_snd measurable_const measurable_const
    · exact meas (J := I × AddressChoice H.vertices × ℝ)
        Prod.fst measurable_fst .branch (a := fun z => z.2.1) (b := fun _ => bad)
        (w := fun z => z.2.2) measurable_snd.fst measurable_const measurable_snd.snd
  have hk : 0 < (base.apply A.first).arity := Nat.zero_lt_of_lt (base.apply A.first).first.isLt
  have eq (x : I) :
      withinMoveIntegral (D := D) ((u x).apply A.first).after (test.value (u x)) =
        rankedSourceEvaluation D (T x) (singleForkWithinTests (f x)) := by
    rw [(C x).integral_transport D]
    apply rankEval_congr D (T x) hk
    intro v hv
    simp only [Function.comp_apply, f, ite_eq_left hv]
  simp_rw [eq]
  have hm (i : Fin (H.vertices+1)) : Measurable (fun x => outgoingCount (T x) i) := by
    change Measurable (fun _ : I => outgoingCount H.skeleton i)
    exact measurable_const
  exact measurable_rankedEvaluation D hk T (fun i => he (H.skeleton.level i))
    (fun i => he (H.skeleton.level (H.skeleton.parent i))) hm _ measF

set_option maxHeartbeats 1000000 in
private theorem measurable_outerInput {I : Type} [MeasurableSpace I] {D : Trial}
    (A : ConnectedAppends D 2) (test : RetimedRead A) (row : SourceRow 2)
    {a b : I → AddressChoice A.base.vertices} {w : I → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hw : Measurable w) :
    Measurable (legalValue {x | LegalMove D A.base.skeleton (row.input (a x) (b x) (w x))}
      (fun x =>
        let u := row.input (a x) (b x) (w x)
        withinMoveIntegral (D := D) (u.apply A.first).after (test.value u))) := by
  let L := {x | LegalMove D A.base.skeleton (row.input (a x) (b x) (w x))}
  let T (_ : I) := A.base.skeleton
  have hL : MeasurableSet L := measurable_legalInput D T row
    (fun i => measurable_const (a := A.base.skeleton.level i))
    (fun i => measurable_const (a := A.base.skeleton.level (A.base.skeleton.parent i))) ha hb hw
  apply measurable_legalValue L hL
  let TS (_ : L) := A.base.skeleton
  let aa (x : L) := a x
  let bb (x : L) := b x
  let ww (x : L) := w x
  let u (x : L) : A.FirstChoice := row.input (aa x) (bb x) (ww x)
  apply measurable_on_moveCells D TS (fun i => measurable_const (a := A.base.skeleton.level i))
    (a := aa) (b := bb) (w := ww) (ha.comp measurable_subtype_coe) (hb.comp measurable_subtype_coe)
    (hw.comp measurable_subtype_coe) (fun x =>
      withinMoveIntegral (D := D) ((u x).apply A.first).after (test.value (u x)))
  intro c x₀ e he hme
  let Q := MoveCell D TS aa bb ww c
  let C (x : Q) := HistoryMatch.fixed A.base (e x) (fun i => he x (.inl i))
  have aMatch (x : Q) : MoveChoiceMatch D (C x) (aa x₀) (aa x) := by
    have hx := moveKey_left (x₀.2.trans x.2.symm)
    refine ⟨Prod.ext ?_ (he x (.inr 2)),hx.2⟩
    change (choiceAddress D A.base.skeleton (aa x₀)).1 = (choiceAddress D A.base.skeleton (aa x)).1
    rw [choiceAddress_owner,choiceAddress_owner,hx.1]
  have bMatch (x : Q) : MoveChoiceMatch D (C x) (bb x₀) (bb x) := by
    have hx := moveKey_right (x₀.2.trans x.2.symm)
    refine ⟨Prod.ext ?_ (he x (.inr 3)),hx.2⟩
    change (choiceAddress D A.base.skeleton (bb x₀)).1 = (choiceAddress D A.base.skeleton (bb x)).1
    rw [choiceAddress_owner,choiceAddress_owner,hx.1]
  have um (x : Q) : MoveMatch D (C x) (u x₀.1) (u x.1) := by
    have hq : e x (freeQuantile D (ww x₀)) = freeQuantile D (ww x) := he x (.inr 4)
    cases row
    · exact .old _ _ _
    · exact .fresh _ (aMatch x)
    · exact .separate (aMatch x) (bMatch x)
    · exact .same (aMatch x)
    · exact .branch (aMatch x) hq
  let P (x : Q) := Classical.choice (matchAppends (C x) A.first A.first A.firstGeometry A.firstGeometry
    (um x) x₀.1.property x.1.property)
  exact measurable_integral_on_firstCell A test (u x₀.1) (fun x : Q => u x.1)
    (fun x => x.1.property) e hme (fun x => (P x).after) (fun x i => (P x).old i) (fun x => (P x).first) (fun x => (P x).second)

private theorem measurable_innerSection {D : Trial}
    (A : ConnectedAppends D 2) (test : RetimedRead A)
    (u : A.FirstChoice) (hu : LegalMove D A.base.skeleton u) :
    Marked.RankedSourceSections D (u.apply A.first).after.skeleton
      (singleForkWithinTests (test.value u)) := by
  let H := (u.apply A.first).after
  apply rankSections_of_inputs D H.skeleton (Nat.zero_lt_of_lt (u.apply A.first).first.isLt)
  intro I _ row a b w ha hb hw
  let e := OrderIso.refl Level
  let C := HistoryMatch.fixed H e (fun _ => rfl)
  have hid (v : WithinMove H.vertices (u.apply A.first).arity) : C.move v = v := by
    cases v with
    | oldPair i j h => rfl
    | oldFresh i a => cases a <;> rfl
    | separate a b => cases a <;> cases b <;> rfl
    | same a => cases a <;> rfl
    | branch a w => cases a <;> rfl
  have hs : retimeSkeleton H.skeleton e = H.skeleton := by
    cases H.skeleton
    rfl
  have h := measurable_innerInput A test u (fun _ : I => u) (fun _ => hu)
    (fun _ => e) (fun _ => measurable_const) (fun _ => C)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) row ha hb hw
  change Measurable (legalValue {x | LegalMove D (retimeSkeleton H.skeleton e)
    (row.input (a x) (b x) (w x))}
    (fun x => test.value u (C.move (row.input (a x) (b x) (w x))))) at h
  simpa only [hs, hid] using h

private theorem legalFirst_ae {D : Trial} (H : HistoryTree 2) :
    SingleForkWithinAE (D := D) H (LegalMove D H.skeleton) := by
  let ν := addressRankMeasure D H.skeleton
  let _ := Marked.finite_addressRankMeasure D H.skeleton
  let _ := Marked.freeRanks_finite D
  have ha := ae_rankChoice D H.skeleton (by decide)
  have hm := measurable_legalChoice D H.skeleton
  refine ⟨fun _ _ _ => trivial, fun _ => ha, ?_, ha, ?_⟩
  · exact (Measure.ae_prod_iff_ae_ae (show MeasurableSet
      {z : AddressChoice H.vertices × AddressChoice H.vertices |
        legalChoice D H.skeleton z.1 ∧ legalChoice D H.skeleton z.2} from
        (measurable_fst hm).inter (measurable_snd hm))).2
      (ha.mono (fun _ h₁ => ha.mono fun _ h₂ => ⟨h₁,h₂⟩))
  · apply Filter.Eventually.mono
      ((Measure.ae_prod_iff_ae_ae (show MeasurableSet {z : AddressChoice H.vertices × ℝ |
        legalChoice D H.skeleton z.1 ∧ z.2 ∈ Ioo 0 (1-D.s)} from
        (measurable_fst hm).inter (measurable_snd measurableSet_Ioo))).2
      (ha.mono fun _ h₁ => (ae_freeRank D).mono fun _ h₂ => ⟨h₁,h₂⟩))
    intro z hz hfuture
    exact ⟨hz.1,hz.2,hfuture⟩

private theorem retimedRead_integrable {D : Trial} (A : ConnectedAppends D 2)
    (test : RetimedRead A) :
    singleForkRankedIntegrableV4 A test.value := by
  let f := test.value
  have hi (u : A.FirstChoice) (hu : LegalMove D A.base.skeleton u) :
      RankedSourceIntegrable D (u.apply A.first).after.skeleton (singleForkWithinTests (f u)) :=
    PrivateForkGeometry.withinMoveRankedIntegrableV6_of_bounded_sections _
      test.bound_nonneg (test.abs_le u) (measurable_innerSection A test u hu)
  obtain ⟨hOld,hFresh,hSeparate,hSame,hBranch⟩ := legalFirst_ae (D := D) A.base
  refine ⟨⟨fun i j hij => hi _ (hOld i j hij),
    fun i => (hFresh i).mono (fun u hu => hi _ hu),
    hSeparate.mono (fun u hu => hi _ hu), hSame.mono (fun u hu => hi _ hu),
    hBranch.mono (fun u hu h => hi _ (hu h))⟩,?_⟩
  let outer (u : A.FirstChoice) := withinMoveIntegral (D := D) (u.apply A.first).after (f u)
  have hOuter : Marked.RankedSourceSections D A.base.skeleton (singleForkWithinTests outer) := by
    apply rankSections_of_inputs D A.base.skeleton (by decide)
    intro I _ row a b w ha hb hw
    exact measurable_outerInput A test row ha hb hw
  apply PrivateForkGeometry.withinMoveRankedIntegrableV6_of_bounded_sections _
    (B := 73 * test.bound) (mul_nonneg (by norm_num) test.bound_nonneg) _ hOuter
  intro u
  let U := u.apply A.first
  have hb := Marked.withinMoveIntegral_abs_le (D := D) U.after (Nat.zero_lt_of_lt U.first.isLt)
    (f u) test.bound test.bound_nonneg (test.abs_le u)
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ test.bound_nonneg)
  have hU : (U.arity : ℝ) ≤ 4 := by exact_mod_cast (Marked.addressedAppend_arity_bounds U).2
  have hSq := pow_le_pow_left₀ (Nat.cast_nonneg U.arity) hU 2
  linarith only [hU, hSq]

end SKUpper.Route.MixedRank
