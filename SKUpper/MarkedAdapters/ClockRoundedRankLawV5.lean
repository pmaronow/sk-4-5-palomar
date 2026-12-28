module
public import SKUpper.MarkedAdapters.ClockRetainedScoresV5
public import SKUpper.MarkedAdapters.RetainedIndependentPairV4
public import SKUpper.MarkedAdapters.RoundedRankLawV4
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import all SKUpper.MarkedAdapters.RetainedIndependentPairV4
import SKUpper.Joint.ContractedMeets
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical

set_option maxHeartbeats 1200000

namespace SKUpper.Marked.ClockRetained
open SKUpper.Marked.FiveScore SourceConstruction

open private AppendLabel appendLabel appendLabel_surjective appendixRelabel appendixRelabel_apply
  relabelOriginal rowTestValue_relabel rowTestValue_eq_of_meets roundedAppendMeet
  oldTerminal measurable_contactTable oldFreshLabel oldFresh_labelPattern freshLabels_injective
  oldFresh_contactTable twoExit_contactTable future_contactTable choice_legalAddress
  roundedGraft_ae_of_chart from SKUpper.MarkedAdapters.RoundedRankLawV4
open private meets_two from SKUpper.MarkedAdapters.RetainedIndependentPairV4

private def clockGraft (D : Trial) {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (R : CascadeRow ((D.N - 1) + 2)) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) : ℝ :=
  extendedMean D (roundedAppendMeet A M j (.inr false) (.inr true)) *
    rowTestValue D R (M.tree A.after.original j) (insertedTest A P (pairSpins D color))

private theorem clockGraft_eq_of_meets (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A B : AddressedAppend H) (R : CascadeRow ((D.N - 1) + 2)) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) (hR : AdmissibleRow R)
    (sameLabels : ∀ i l, appendLabel A i = appendLabel A l ↔ appendLabel B i = appendLabel B l)
    (sameMeets : ∀ i l, roundedAppendMeet A M j i l = roundedAppendMeet B M j i l) :
    clockGraft D A R color P M j = clockGraft D B R color P M j := by
  let G := M.tree A.after.original j
  let K := M.tree B.after.original j
  let e := appendixRelabel A B sameLabels
  let J := relabelOriginal K e
  let F := insertedTest A P (pairSpins D color)
  have eOld (i : Fin k) : e (A.keep.spin i) = B.keep.spin i :=
    appendixRelabel_apply A B sameLabels (.inl i)
  have eFirst : e A.first = B.first := appendixRelabel_apply A B sameLabels (.inr false)
  have eSecond : e A.second = B.second := appendixRelabel_apply A B sameLabels (.inr true)
  have hmeet (i l : Fin A.arity) :
      meetLevel G.level (G.labels i) (G.labels l) = meetLevel J.level (J.labels i) (J.labels l) := by
    obtain ⟨u, rfl⟩ := appendLabel_surjective A i
    obtain ⟨w, rfl⟩ := appendLabel_surjective A l
    change roundedAppendMeet A M j u w = meetLevel K.level
      (K.labels (e (appendLabel A u))) (K.labels (e (appendLabel A w)))
    simp only [e, appendixRelabel_apply]
    exact sameMeets u w
  have hF : (fun σ => F (σ ∘ e)) = insertedTest B P (pairSpins D color) := by
    funext σ
    have hOld : (σ ∘ e) ∘ A.keep.spin = σ ∘ B.keep.spin :=
      funext fun i => congrArg σ (eOld i)
    dsimp only [F, insertedTest, pairSpins, sourcePairTest]
    rw [hOld]
    change _ * (sourceProbeFeature D color (σ (e A.first)) *
      sourceProbeFeature D color (σ (e A.second)) * 1) = _
    rw [eFirst, eSecond]
  have hV : rowTestValue D R G F = rowTestValue D R K (insertedTest B P (pairSpins D color)) := by
    calc
      _ = rowTestValue D R J F := rowTestValue_eq_of_meets D hR G J hmeet F
      _ = rowTestValue D R K (fun σ => F (σ ∘ e)) := rowTestValue_relabel D R K e F
      _ = _ := congrArg (rowTestValue D R K) hF
  exact congrArg₂ (· * ·) (congrArg (extendedMean D) (sameMeets (.inr false) (.inr true))) hV

private theorem measurable_clockGraft_of_contactTable {I : Type} [MeasurableSpace I]
    (D : Trial) {k : ℕ} {H : HistoryTree k} (A : I → AddressedAppend H)
    (R : CascadeRow ((D.N - 1) + 2)) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (hR : AdmissibleRow R)
    {table : I → AppendLabel k × AppendLabel k → Level}
    (hm : ∀ i l, Measurable (fun x => table x (i,l)))
    (hlabels : ∀ x y i l, appendLabel (A x) i = appendLabel (A x) l ↔
      appendLabel (A y) i = appendLabel (A y) l)
    (hmeets : ∀ x i l, roundedAppendMeet (A x) M j i l = M.round j (table x (i,l))) :
    Measurable (fun x => clockGraft D (A x) R color P M j) := by
  classical
  let _ : Finite (Set.range (M.round j)) := (M.finite j).to_subtype
  let code (x : I) : (AppendLabel k × AppendLabel k) → Set.range (M.round j) :=
    fun p => ⟨M.round j (table x p), ⟨table x p, rfl⟩⟩
  let decode (c : (AppendLabel k × AppendLabel k) → Set.range (M.round j)) :=
    if h : ∃ x, code x = c then clockGraft D (A h.choose) R color P M j else 0
  have hcode : Measurable code := Measurable.of_eval fun p =>
    ((M.measurable j).comp (hm p.1 p.2)).subtype_mk
  have heq : (fun x => clockGraft D (A x) R color P M j) = decode ∘ code := by
    funext x
    change _ = decode (code x)
    have h : ∃ y, code y = code x := ⟨x,rfl⟩
    have hd : decode (code x) = clockGraft D (A h.choose) R color P M j := dite_eq_left h
    rw [hd]
    apply clockGraft_eq_of_meets D (A x) (A h.choose) R color P M j hR (hlabels x h.choose)
    intro i l
    rw [hmeets, hmeets]
    exact (congrArg (fun c => (c (i,l)).val) h.choose_spec).symm
  rw [heq]
  exact (measurable_of_finite decode).comp hcode

private theorem clockIndependent_ae (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geom : CanonicalAppendGeometry A)
    (R : CascadeRow ((D.N - 1) + 2)) (hR : AdmissibleRow R)
    (color : Fin 2) {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) :
    AEStronglyMeasurable (fun w =>
      pairWeight (A.independent w).original 0 1 (extendedMean D ∘ M.round j) *
        rowTestValue D R (M.tree (A.independent w).original j)
          (rawIndependentTest D (A.independent w) (pairSpins D color)).test) (freeRanks D.s) := by
  classical
  let r : Set ℝ := Ioo 0 (1-D.s)
  apply roundedGraft_ae_of_chart (s:=r) measurableSet_Ioo (ae_restrict_mem measurableSet_Ioo)
  let Q := Set.range (M.round j)
  let _ : Finite Q := (M.finite j).to_subtype
  let code (w : r) : Q := ⟨M.round j (freeQuantile D w.val),⟨freeQuantile D w.val,rfl⟩⟩
  let test : SourceTest D 2 := fun σ => pairSpins D color 0 (σ 0) (σ 1)
  let decode (q : Q) := extendedMean D q.val * rowTestValue D R (independentPairTreeV4 q.val) test
  have hCode : Measurable code := (((M.measurable j).comp
    (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)).comp measurable_subtype_coe).subtype_mk
  have hDecode : Measurable (decode ∘ code) := (measurable_of_finite decode).comp hCode
  have heq : (fun w : r =>
      pairWeight (A.independent w.val).original 0 1 (extendedMean D ∘ M.round j) *
        rowTestValue D R (M.tree (A.independent w.val).original j)
          (rawIndependentTest D (A.independent w.val) (pairSpins D color)).test) = decode ∘ code := by
    funext w
    let J := A.independent w.val
    obtain ⟨z,_,hcut,_⟩ := geom.2.2.2.2.2 w.val w.property
    have hOld : meetLevel J.original.level (J.original.labels 0) (J.original.labels 1) = freeQuantile D w.val :=
      (sameOriginalTerminal_of_contraction _ _ _ _ ⟨J.contraction⟩ 0 1).trans hcut
    have hNew : meetLevel (M.tree J.original j).level
        ((M.tree J.original j).labels 0) ((M.tree J.original j).labels 1) = (code w).val :=
      congrArg (M.round j) hOld
    have ht : (rawIndependentTest D J (pairSpins D color)).test = test := rfl
    change extendedMean D (M.round j _) * rowTestValue D R _ _ = decode (code w)
    rw [ht,hOld]
    exact congrArg (fun y => extendedMean D (code w).val * y)
      (rowTestValue_eq_of_labelled_meetsV4 D R hR _ _ test (meets_two hNew))
  rw [heq]
  exact hDecode

theorem clockRoundedRankSectionsV5 : ClockRoundedRankSectionsV5 := by
  classical
  intro D K tag domain _ ζ color X hk A geom j x _
  let H := X.history
  let T := H.skeleton
  let M := sourceMesh H.original
  let ω := addressRankMeasure D T
  let ν := freeRanks D.s
  let addr := choiceAddress D T
  let b : Set (AddressChoice H.vertices) := {x | legalChoice D T x}
  let r : Set ℝ := Ioo 0 (1-D.s)
  let R := M.row (PartialVarianceDirection.clock.row D ζ color x) j
  let P := X.test
  let graft := fun B : AddressedAppend H => clockGraft D B R color P M j
  let _ := finite_addressRankMeasure D T
  let _ := freeRanks_finite D
  have hR : AdmissibleRow R := SKUpper.admissible_rounded _
    (PartialVarianceDirection.clock.admissible D K tag domain ζ color x) M j
  have hb : MeasurableSet b := measurable_legalChoice D T
  have hr : MeasurableSet r := measurableSet_Ioo
  have hbAe : ∀ᵐ x ∂ω, x ∈ b := (addressRankMeasureLaw D _ _ T hk).2.1
  have hrAe : ∀ᵐ x ∂ν, x ∈ r := ae_restrict_mem hr
  have hpAe : ∀ᵐ x ∂ω.prod ω, x ∈ b ×ˢ b := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hb.prod hb)).mpr
    filter_upwards [hbAe] with a ha
    filter_upwards [hbAe] with c hc
    exact ⟨ha,hc⟩
  have hprAe : ∀ᵐ x ∂ω.prod ν, x ∈ b ×ˢ r := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hb.prod hr)).mpr
    filter_upwards [hbAe] with a ha
    filter_upwards [hrAe] with w hw
    exact ⟨ha,hw⟩
  have ha : Measurable addr := measurable_choiceAddress D T
  have meet := measurable_addressMeetV4 T
  have fresh (i : Fin X.arity) : Measurable (fun x : b => graft (A.oldFresh i x.val)) := by
    let p := fun _ : b => oldTerminal H i
    let q := fun x : b => addr x.val
    have hp : Measurable p := measurable_const
    have hq : Measurable q := ha.comp measurable_subtype_coe
    have geo (x : b) : OldFreshGeometry D H i x.val (A.oldFresh i x.val) :=
      geom.2.1 i x.val x.property
    have hPattern (x : b) (a c : AppendLabel X.arity) :
        appendLabel (A.oldFresh i x.val) a = appendLabel (A.oldFresh i x.val) c ↔
          oldFreshLabel i a = oldFreshLabel i c := by
      obtain ⟨_, _, same, fr, _, _⟩ := geo x
      exact oldFresh_labelPattern _ same fr a c
    exact measurable_clockGraft_of_contactTable D _ R color P M j hR
      (measurable_contactTable H hp hq (meet.comp (hp.prodMk hq)) (meet.comp (hq.prodMk hp)))
      (fun x y a c => (hPattern x a c).trans (hPattern y a c).symm)
      (fun x a c => oldFresh_contactTable D _ i x.val x.property (geo x) M j a c)
  have separate : Measurable (fun x : b ×ˢ b => graft (A.separate x.val.1 x.val.2)) := by
    let p := fun x : b ×ˢ b => addr x.val.1
    let q := fun x : b ×ˢ b => addr x.val.2
    have hp : Measurable p := ha.comp (measurable_fst.comp measurable_subtype_coe)
    have hq : Measurable q := ha.comp (measurable_snd.comp measurable_subtype_coe)
    have geo (x : b ×ˢ b) : SeparateGeometry D H x.val.1 x.val.2 (A.separate x.val.1 x.val.2) :=
      geom.2.2.1 _ _ x.property.1 x.property.2
    have inj (x : b ×ˢ b) : Function.Injective (appendLabel (A.separate x.val.1 x.val.2)) := by
      obtain ⟨_,_,_,_,f₁,f₂,_,_,_⟩ := geo x
      exact freshLabels_injective _ f₁ f₂
    apply measurable_clockGraft_of_contactTable D _ R color P M j hR
      (measurable_contactTable H hp hq (meet.comp (hp.prodMk hq)) (meet.comp (hq.prodMk hp)))
      (fun x y a c => ⟨fun h => congrArg _ (inj x h), fun h => congrArg _ (inj y h)⟩)
    intro x a c
    obtain ⟨_,_,placedP,placedQ,f₁,f₂,dist,_,_⟩ := geo x
    exact twoExit_contactTable _ (choice_legalAddress x.property.1) (choice_legalAddress x.property.2)
      placedP placedQ f₁ f₂ dist M j a c
  have same : Measurable (fun x : b => graft (A.same x.val)) := by
    let q := fun x : b => addr x.val
    have hq : Measurable q := ha.comp measurable_subtype_coe
    have geo (x : b) : SameGeometry D H x.val (A.same x.val) := geom.2.2.2.1 x.val x.property
    have inj (x : b) : Function.Injective (appendLabel (A.same x.val)) := by
      obtain ⟨_,_,f₁,f₂,_,_,_⟩ := geo x
      exact freshLabels_injective _ f₁ f₂
    apply measurable_clockGraft_of_contactTable D _ R color P M j hR
      (measurable_contactTable H hq hq (meet.comp (hq.prodMk hq)) (meet.comp (hq.prodMk hq)))
      (fun x y a c => ⟨fun h => congrArg _ (inj x h), fun h => congrArg _ (inj y h)⟩)
    intro x a c
    obtain ⟨_,placed,f₁,f₂,dist,_,_⟩ := geo x
    have legal := choice_legalAddress x.property
    exact twoExit_contactTable _ legal legal placed placed f₁ f₂ dist M j a c
  let mask : Set (AddressChoice H.vertices × ℝ) :=
    {x | M.round j (addr x.1).2 < M.round j (freeQuantile D x.2)}
  let strict := (b ×ˢ r) ∩ mask
  have hq : Measurable (freeQuantile D) := QuantitativeFollowup.parisiFreeQuantile_measurable _ _
  have hmask : MeasurableSet mask := measurableSet_lt
    ((M.measurable j).comp (measurable_snd.comp (ha.comp measurable_fst)))
    ((M.measurable j).comp (hq.comp measurable_snd))
  have hstrict : MeasurableSet strict := (hb.prod hr).inter hmask
  have branch : Measurable (fun x : strict => graft (A.branch x.val.1 x.val.2)) := by
    let p := fun x : strict => addr x.val.1
    let q := fun x : strict => freeQuantile D x.val.2
    have hp : Measurable p := ha.comp (measurable_fst.comp measurable_subtype_coe)
    have hq' : Measurable q := hq.comp (measurable_snd.comp measurable_subtype_coe)
    have geo (x : strict) : FutureGeometry D H x.val.1 x.val.2 (A.branch x.val.1 x.val.2) :=
      geom.2.2.2.2.1 _ _ x.property.1.1 x.property.1.2
        (lt_of_not_ge fun h => x.property.2.not_ge (M.monotone j h))
    have inj (x : strict) : Function.Injective (appendLabel (A.branch x.val.1 x.val.2)) := by
      obtain ⟨_,_,_,_,_,_,_,f₁,f₂,_,_,_⟩ := geo x
      exact freshLabels_injective _ f₁ f₂
    exact measurable_clockGraft_of_contactTable D _ R color P M j hR
      (measurable_contactTable H hp hp hq' hq')
      (fun x y a c => ⟨fun h => congrArg _ (inj x h), fun h => congrArg _ (inj y h)⟩)
      (fun x a c => future_contactTable D _ _ _ x.property.1.1 (geo x) M j a c)
  unfold RoundedClockSectionsV5 ClockSections
  dsimp only
  refine ⟨fun i => roundedGraft_ae_of_chart hb hbAe (fresh i),
    roundedGraft_ae_of_chart (hb.prod hb) hpAe separate, ?_, ?_, ?_⟩
  · exact ((Paper.parisiCDF_monotone (D.profile.val.map (M.round j))).measurable.comp
      (measurable_subtype_coe.comp ((M.measurable j).comp (measurable_snd.comp ha)))).aestronglyMeasurable.mul
        (roundedGraft_ae_of_chart hb hbAe same)
  · have hExt := branch.dite (measurable_const (a := (0 : ℝ))) hstrict
    apply hExt.aestronglyMeasurable.congr
    filter_upwards [hprAe] with x hx
    change (if h : x ∈ strict then graft (A.branch (⟨x,h⟩ : strict).val.1 (⟨x,h⟩ : strict).val.2)
      else 0) = if M.round j (addr x.1).2 < M.round j (freeQuantile D x.2) then
        graft (A.branch x.1 x.2) else 0
    by_cases hm : M.round j (addr x.1).2 < M.round j (freeQuantile D x.2)
    · have h : x ∈ strict := ⟨hx,hm⟩
      rw [dite_eq_left h, ite_eq_left hm]
    · have h : x ∉ strict := fun hx => hm hx.2
      rw [dite_eq_right h, ite_eq_right hm]

  · exact (clockIndependent_ae D A geom R hR color M j).const_mul
      (roundedValue (PartialVarianceDirection.clock.row D ζ color x) M j X)

end SKUpper.Marked.ClockRetained
