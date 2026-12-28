module
public import SKUpper.Route.Marked.NativeFiveLinear
public import SKUpper.Route.Marked.NativeFiveObservations
import all SKUpper.MarkedAdapters.FiniteAddressRankTransportV5
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativeFollowup
open scoped Classical BigOperators
open SKUpper.Marked SKUpper.Marked.FiveScore SKUpper.SourceConstruction
open private freeMeasure_round from SKUpper.MarkedAdapters.FiniteAddressRankTransportV5
open private appendLabel oldFreshLabel oldFresh_labelPattern freshLabels_injective
  contactTable measurable_contactTable from SKUpper.MarkedAdapters.RoundedRankLawV4

namespace SKUpper.Route.MarkedHeat

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

private theorem roundedQuantile_mem_range (D : Trial) {fixed : Set Level} (M : RetainedMesh fixed)
    (j : ℕ) (w : ℝ) (hw : w ∈ Ioo 0 (1-D.s)) :
    freeQuantile (roundedTrialV5 D M j) w ∈ Set.range (M.round j) := by
  let E := roundedTrialV5 D M j
  have hs : E.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hmem : freeQuantile E w ∈ (freeMeasure E).support :=
    parisiFreeQuantile_mem_support E.profile.val E.s hs ⟨hw.1,hw.2.le⟩
  rw [← freeMeasure_round D M j] at hmem
  exact ((freeMeasure D).map (M.round j)).support_subset_of_isClosed (M.finite j).isClosed
    (ae_map_mem_range (M.finite j).measurableSet (M.measurable j).aemeasurable) hmem

private theorem addressMeet_mem_levels {v k : ℕ} (T : MarkedSkeleton v k) (S : Set Level)
    (vertices : ∀ i, T.level i ∈ S) (p q : TreeAddress v) (hp : p.2 ∈ S) (hq : q.2 ∈ S) :
    addressMeet T p q ∈ S := by
  by_cases eq : p.1 = q.1
  · rw [addressMeet, ite_eq_left eq]
    rcases le_total p.2 q.2 with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  by_cases hpq : onAncestry T p.1 q.1
  · simpa only [addressMeet, ite_eq_right eq, ite_eq_left hpq] using hp
  by_cases hqp : onAncestry T q.1 p.1
  · simpa only [addressMeet, ite_eq_right eq, ite_eq_right hpq, ite_eq_left hqp] using hq
  let U : Set ℝ := {r | ∃ i, onAncestry T i p.1 ∧ onAncestry T i q.1 ∧ r = (T.level i : ℝ)}
  have hn : U.Nonempty := ⟨T.level 0,0,Subdivision.ancestry_root T _,Subdivision.ancestry_root T _,rfl⟩
  have hf : U.Finite := (Set.finite_range fun i => (T.level i : ℝ)).subset (by
    rintro _ ⟨i,_,_,rfl⟩
    exact ⟨i,rfl⟩)
  obtain ⟨i, _, _, hi⟩ := hn.csSup_mem hf
  simp only [addressMeet, ite_eq_right eq, ite_eq_right hpq, ite_eq_right hqp]
  change projIcc 0 1 (by norm_num) (sSup U) ∈ S
  rw [hi, projIcc_val]
  exact vertices i

private theorem measurable_pairedContactTable {I : Type} [MeasurableSpace I] {k : ℕ}
    (H : HistoryTree k) {p q : I → TreeAddress H.vertices} {pq qp : I → Level}
    (hp : Measurable p) (hq : Measurable q) (hpq : Measurable pq) (hqp : Measurable qp)
    (a b : Fin k ⊕ Bool) : Measurable (fun x => pairedContactTable H (p x) (q x) (pq x) (qp x) a b) := by
  have he (x : I) : pairedContactTable H (p x) (q x) (pq x) (qp x) a b =
      contactTable H (p x) (q x) (pq x) (qp x) (a,b) := by
    rcases a with a | (_|_) <;> rcases b with b | (_|_) <;> rfl
  simp_rw [he]
  exact measurable_contactTable H hp hq hpq hqp a b

private theorem pairedContact_mem_levels {k : ℕ} (H : HistoryTree k) (S : Set Level)
    (vertices : ∀ i, H.skeleton.level i ∈ S) (one : 1 ∈ S)
    {p q : TreeAddress H.vertices} {pq qp : Level} (hp : p.2 ∈ S) (hq : q.2 ∈ S)
    (hpq : pq ∈ S) (hqp : qp ∈ S) (a b : Fin k ⊕ Bool) : pairedContactTable H p q pq qp a b ∈ S := by
  rcases a with a | (_|_) <;> rcases b with b | (_|_) <;> dsimp only [pairedContactTable] <;>
    first | exact one | exact hpq | exact hqp |
      exact addressMeet_mem_levels H.skeleton S vertices _ _ (by first | exact hp | exact hq | exact one)
        (by first | exact hp | exact hq | exact one)

private theorem testedLabel_eq_append {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (a : Fin k ⊕ Bool) : testedLabel A a = appendLabel A a := by
  rcases a with a | (_|_) <;> rfl

private theorem observable_eq_of_contacts (D : Trial) {k : ℕ} {H : HistoryTree k}
    (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R) (A B : AddressedAppend H)
    (F : Level → ((Fin k ⊕ Bool) → SourceSpin D) → ℝ)
    (labels : ∀ i l, testedLabel A i = testedLabel A l ↔ testedLabel B i = testedLabel B l)
    (contacts : ∀ i l, nativeTestedMeet A i l = nativeTestedMeet B i l) :
    graftMeetObservation D R A A.after.original F = graftMeetObservation D R B B.after.original F := by
  have time := contacts (.inr false) (.inr true)
  change meetLevel A.after.original.level (A.after.original.labels A.first) (A.after.original.labels A.second) =
    meetLevel B.after.original.level (B.after.original.labels B.first) (B.after.original.labels B.second) at time
  unfold graftMeetObservation
  rw [time]
  exact labeledGraftObservation_eq D R hR A B _ _ _ labels contacts

private theorem finiteContactChart {I : Type} [MeasurableSpace I] (D : Trial) {k : ℕ}
    {H : HistoryTree k} (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R)
    (A : I → AddressedAppend H) (F : Level → ((Fin k ⊕ Bool) → SourceSpin D) → ℝ)
    (S : Set Level) (hf : S.Finite) {t : I → (Fin k ⊕ Bool) → (Fin k ⊕ Bool) → Level}
    (ht : ∀ i l, Measurable (fun x => t x i l)) (hs : ∀ x i l, t x i l ∈ S)
    (labels : ∀ x y i l, testedLabel (A x) i = testedLabel (A x) l ↔
      testedLabel (A y) i = testedLabel (A y) l)
    (contacts : ∀ x i l, nativeTestedMeet (A x) i l = t x i l) :
    let f := fun x => graftMeetObservation D R (A x) (A x).after.original F
    Measurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  let _ : Finite S := hf.to_subtype
  let Code := (Fin k ⊕ Bool) × (Fin k ⊕ Bool) → S
  let _ : Fintype Code := Fintype.ofFinite _
  let obs (x : I) := graftMeetObservation D R (A x) (A x).after.original F
  let code (x : I) : Code := fun p => ⟨t x p.1 p.2,hs x p.1 p.2⟩
  let read (c : Code) : ℝ := if h : ∃ x, code x = c then obs h.choose else 0
  have hcode : Measurable code := Measurable.of_eval fun p => (ht p.1 p.2).subtype_mk
  have he : obs = read ∘ code := by
    funext x
    change _ = read (code x)
    have h : ∃ y, code y = code x := ⟨x,rfl⟩
    rw [show read (code x) = obs h.choose from dite_eq_left h]
    apply observable_eq_of_contacts D R hR _ _ F (labels x h.choose)
    intro i l
    rw [contacts, contacts]
    exact (congrArg (fun c : Code => (c (i,l)).val) h.choose_spec).symm
  let C : ℝ := ∑ c : Code, |read c|
  change Measurable obs ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |obs x| ≤ C
  refine ⟨?_, C, Finset.sum_nonneg (fun c _ => abs_nonneg (read c)), ?_⟩
  · rw [he]
    exact (measurable_of_finite read).comp hcode
  · intro x
    rw [he]
    exact Finset.single_le_sum (fun c _ => abs_nonneg (read c)) (Finset.mem_univ (code x))

private theorem pairedContactChart {I : Type} [MeasurableSpace I] (D : Trial) {k : ℕ}
    {H : HistoryTree k} (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R)
    (A : I → AddressedAppend H) (F : Level → ((Fin k ⊕ Bool) → SourceSpin D) → ℝ)
    (S : Set Level) (hf : S.Finite) (vertices : ∀ i, H.skeleton.level i ∈ S) (one : 1 ∈ S)
    {p q : I → TreeAddress H.vertices} {pq qp : I → Level}
    (hp : Measurable p) (hq : Measurable q) (hpq : Measurable pq) (hqp : Measurable qp)
    (sp : ∀ x, (p x).2 ∈ S) (sq : ∀ x, (q x).2 ∈ S)
    (spq : ∀ x, pq x ∈ S) (sqp : ∀ x, qp x ∈ S)
    (labels : ∀ x y i l, testedLabel (A x) i = testedLabel (A x) l ↔
      testedLabel (A y) i = testedLabel (A y) l)
    (contacts : ∀ x i l, nativeTestedMeet (A x) i l = pairedContactTable H (p x) (q x) (pq x) (qp x) i l) :
    let f := fun x => graftMeetObservation D R (A x) (A x).after.original F
    Measurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C :=
  finiteContactChart D R hR A F S hf (measurable_pairedContactTable H hp hq hpq hqp)
    (fun x => pairedContact_mem_levels H S vertices one (sp x) (sq x) (spq x) (sqp x)) labels contacts

private theorem integrable_on_conull_chart {I : Type} [MeasurableSpace I] {μ : Measure I} [IsFiniteMeasure μ]
    {S : Set I} (hS : MeasurableSet S) (aeS : ∀ᵐ x ∂μ, x ∈ S) {f : I → ℝ}
    (hf : Measurable (fun x : S => f x.val)) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ x : S, |f x.val| ≤ C) : Integrable f μ := by
  let F (x : I) := if h : x ∈ S then f (⟨x,h⟩ : S).val else 0
  have hm : Measurable F := hf.dite measurable_const hS
  have hi : Integrable F μ := Integrable.of_bound hm.aestronglyMeasurable C (.of_forall fun x => by
    by_cases h : x ∈ S
    · rw [Real.norm_eq_abs, show F x = f (⟨x,h⟩ : S).val from dite_eq_left h]
      exact bound ⟨x,h⟩
    · rw [show F x = 0 from dite_eq_right h, norm_zero]
      exact hC)
  exact hi.congr (aeS.mono fun x hx => dite_eq_left hx)

public theorem nativePayIntegrable_graftMeetObservation (D : Trial) {fixed : Set Level}
    (M : RetainedMesh fixed) (j : ℕ) {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R)
    (B : AddressedSource (roundedTrialV5 D M j) H) (geometry : CanonicalAppendGeometry B)
    (F : Level → ((Fin k ⊕ Bool) → SourceSpin D) → ℝ) :
    NativePayIntegrable B (fun C => graftMeetObservation D R C C.after.original F) := by
  let E := roundedTrialV5 D M j
  let T := H.skeleton
  let ω := addressRankMeasure E T
  let ν := freeRanks E.s
  let addr := choiceAddress E T
  let q := freeQuantile E
  let obs (C : AddressedAppend H) := graftMeetObservation D R C C.after.original F
  let levels : Set Level := (Set.range (M.round j) ∪ Set.range T.level) ∪ {1}
  have finiteLevels : levels.Finite := ((M.finite j).union (Set.finite_range T.level)).union (Set.finite_singleton 1)
  have vertices (i) : T.level i ∈ levels := Or.inl (Or.inr ⟨i,rfl⟩)
  have one : (1 : Level) ∈ levels := Or.inr rfl
  have inRange {w : ℝ} (hw : w ∈ Ioo 0 (1-E.s)) : q w ∈ levels :=
    Or.inl (Or.inl (roundedQuantile_mem_range D M j w hw))
  have addrLevel (a) (ha : legalChoice E T a) : (addr a).2 ∈ levels := by
    rcases a with i | ⟨i,w⟩
    · exact vertices i
    · exact inRange ha.1
  have hAddr : Measurable addr := measurable_choiceAddress E T
  have hQ : Measurable q := parisiFreeQuantile_measurable E.profile.val E.s
  have hMeet := measurable_addressMeetV4 T
  have meetLevels {p q : TreeAddress H.vertices} (hp : p.2 ∈ levels) (hq : q.2 ∈ levels) :
      addressMeet T p q ∈ levels := addressMeet_mem_levels T levels vertices p q hp hq
  let L : Set (AddressChoice H.vertices) := {a | legalChoice E T a}
  let W : Set ℝ := Ioo 0 (1-E.s)
  let mask : Set (AddressChoice H.vertices × ℝ) := {z | (addr z.1).2 < q z.2}
  let active := (L ×ˢ W) ∩ mask
  have hL : MeasurableSet L := measurable_legalChoice E T
  have hW : MeasurableSet W := measurableSet_Ioo
  have hMask : MeasurableSet mask := measurableSet_lt (hAddr.snd.comp measurable_fst) (hQ.comp measurable_snd)
  have hActive : MeasurableSet active := (hL.prod hW).inter hMask
  let _ : IsFiniteMeasure ω := finite_addressRankMeasure E T
  let _ : IsFiniteMeasure ν := Marked.freeRanks_finite E
  have aeL : ∀ᵐ a ∂ω, a ∈ L := (addressRankMeasureLaw E _ _ T hk).2.1
  have aeW : ∀ᵐ w ∂ν, w ∈ W := ae_restrict_mem hW
  have aeLL : ∀ᵐ z ∂ω.prod ω, z ∈ L ×ˢ L := (Measure.ae_prod_mem_iff_ae_ae_mem (hL.prod hL)).mpr
    (aeL.mono fun _ ha => aeL.mono fun _ hb => ⟨ha,hb⟩)
  have aeLW : ∀ᵐ z ∂ω.prod ν, z ∈ L ×ˢ W := (Measure.ae_prod_mem_iff_ae_ae_mem (hL.prod hW)).mpr
    (aeL.mono fun _ ha => aeW.mono fun _ hw => ⟨ha,hw⟩)
  have injectiveLabels {C : AddressedAppend H} {p q : Fin (C.after.vertices+1)}
      (hp : FreshExit C p C.first) (hq : FreshExit C q C.second) : Function.Injective (testedLabel C) := by
    intro a b hab
    apply freshLabels_injective C hp hq
    simpa only [testedLabel_eq_append] using hab
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    let p (_ : L) : TreeAddress H.vertices := (T.terminal i,1)
    let q (x : L) := addr x.val
    have hp : Measurable p := measurable_const
    have hq : Measurable q := hAddr.comp measurable_subtype_coe
    have sp (x : L) : (p x).2 ∈ levels := one
    have sq (x : L) : (q x).2 ∈ levels := addrLevel x.val x.property
    have label (x : L) (a b : Fin k ⊕ Bool) :
        testedLabel (B.oldFresh i x.val) a = testedLabel (B.oldFresh i x.val) b ↔
          oldFreshLabel i a = oldFreshLabel i b := by
      obtain ⟨_,_,keep,fresh,_,_⟩ := geometry.2.1 i x.val x.property
      simp only [testedLabel_eq_append]
      exact oldFresh_labelPattern _ keep fresh a b
    obtain ⟨hm,C,hC,bd⟩ := pairedContactChart D R hR (fun x : L => B.oldFresh i x.val) F levels
      finiteLevels vertices one hp hq (hMeet.comp (hp.prodMk hq)) (hMeet.comp (hq.prodMk hp)) sp sq
      (fun x => meetLevels (sp x) (sq x)) (fun x => meetLevels (sq x) (sp x))
      (fun x y a b => (label x a b).trans (label y a b).symm)
      (fun x a b => oldFresh_native_contacts E B geometry i x.val x.property a b)
    exact integrable_on_conull_chart hL aeL hm hC bd
  · let p (x : L ×ˢ L) := addr x.val.1
    let q (x : L ×ˢ L) := addr x.val.2
    have hp : Measurable p := hAddr.comp measurable_subtype_coe.fst
    have hq : Measurable q := hAddr.comp measurable_subtype_coe.snd
    have sp (x : L ×ˢ L) := addrLevel x.val.1 x.property.1
    have sq (x : L ×ˢ L) := addrLevel x.val.2 x.property.2
    have inj (x : L ×ˢ L) : Function.Injective (testedLabel (B.separate x.val.1 x.val.2)) := by
      obtain ⟨_,_,_,_,old,fresh,_,_,_⟩ := geometry.2.2.1 x.val.1 x.val.2 x.property.1 x.property.2
      exact injectiveLabels old fresh
    obtain ⟨hm,C,hC,bd⟩ := pairedContactChart D R hR (fun x : L ×ˢ L => B.separate x.val.1 x.val.2) F levels
      finiteLevels vertices one hp hq (hMeet.comp (hp.prodMk hq)) (hMeet.comp (hq.prodMk hp)) sp sq
      (fun x => meetLevels (sp x) (sq x)) (fun x => meetLevels (sq x) (sp x))
      (fun x y a b => (inj x).eq_iff.trans (inj y).eq_iff.symm)
      (fun x a b => separate_native_contacts E B geometry x.val.1 x.val.2 x.property.1 x.property.2 a b)
    exact integrable_on_conull_chart (hL.prod hL) aeLL hm hC bd
  · let p (x : L) := addr x.val
    have hp : Measurable p := hAddr.comp measurable_subtype_coe
    have sp (x : L) := addrLevel x.val x.property
    have inj (x : L) : Function.Injective (testedLabel (B.same x.val)) := by
      obtain ⟨_,_,first,second,_,_,_⟩ := geometry.2.2.2.1 x.val x.property
      exact injectiveLabels first second
    obtain ⟨hm,C,hC,bd⟩ := pairedContactChart D R hR (fun x : L => B.same x.val) F levels
      finiteLevels vertices one hp hp (hMeet.comp (hp.prodMk hp)) (hMeet.comp (hp.prodMk hp)) sp sp
      (fun x => meetLevels (sp x) (sp x)) (fun x => meetLevels (sp x) (sp x))
      (fun x y a b => (inj x).eq_iff.trans (inj y).eq_iff.symm)
      (fun x a b => same_native_contacts E B geometry x.val x.property a b)
    have hcdf : Measurable (fun x : L => cdf E (p x).2) :=
      (Paper.parisiCDF_measurable E.profile.val).comp (measurable_subtype_coe.comp hp.snd)
    refine integrable_on_conull_chart hL aeL (hcdf.mul hm) hC (fun x => ?_)
    have nonneg : 0 ≤ cdf E (p x).2 := Paper.parisiCDF_nonneg _ _
    have leOne : cdf E (p x).2 ≤ 1 := Paper.parisiCDF_le_one _ _
    change |cdf E (p x).2 * obs (B.same x.val)| ≤ C
    rw [abs_mul, abs_of_nonneg nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) leOne).trans (bd x)
  · let p (x : active) := addr x.val.1
    let z (x : active) := q x.val.2
    have hp : Measurable p := hAddr.comp measurable_subtype_coe.fst
    have hz : Measurable z := hQ.comp measurable_subtype_coe.snd
    have sp (x : active) := addrLevel x.val.1 x.property.1.1
    have sz (x : active) := inRange x.property.1.2
    have inj (x : active) : Function.Injective (testedLabel (B.branch x.val.1 x.val.2)) := by
      obtain ⟨_,_,_,_,_,_,_,first,second,_,_,_⟩ := geometry.2.2.2.2.1 x.val.1 x.val.2
        x.property.1.1 x.property.1.2 x.property.2
      exact injectiveLabels first second
    obtain ⟨hm,C,hC,bd⟩ := pairedContactChart D R hR (fun x : active => B.branch x.val.1 x.val.2) F levels
      finiteLevels vertices one hp hp hz hz sp sp sz sz
      (fun x y a b => (inj x).eq_iff.trans (inj y).eq_iff.symm)
      (fun x a b => future_native_contacts E B geometry x.val.1 x.val.2 x.property.1.1 x.property.1.2 x.property.2 a b)
    let f (x : AddressChoice H.vertices × ℝ) := if h : x ∈ active then obs (B.branch x.1 x.2) else 0
    have hf : Measurable f := hm.dite measurable_const hActive
    have hi : Integrable f (ω.prod ν) := Integrable.of_bound hf.aestronglyMeasurable C (.of_forall fun x => by
      by_cases h : x ∈ active
      · rw [Real.norm_eq_abs, show f x = obs (B.branch x.1 x.2) from dite_eq_left h]
        exact bd ⟨x,h⟩
      · rw [show f x = 0 from dite_eq_right h, norm_zero]
        exact hC)
    apply hi.congr
    filter_upwards [aeLW] with x hx
    change f x = if (addr x.1).2 < q x.2 then obs (B.branch x.1 x.2) else 0
    by_cases h : (addr x.1).2 < q x.2
    · rw [show f x = obs (B.branch x.1 x.2) from dite_eq_left (show x ∈ active from ⟨hx,h⟩), ite_eq_left h]
    · rw [show f x = 0 from dite_eq_right (show x ∉ active from fun hz => h hz.2), ite_eq_right h]

end SKUpper.Route.MarkedHeat
