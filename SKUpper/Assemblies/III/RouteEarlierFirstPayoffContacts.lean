module
public import SKUpper.Assemblies.III.RouteEarlierFirstLaterTagCrop
public import SKUpper.Statements.III.RetainedStemLaw
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterTagCrop
import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
import all SKUpper.Marked.GenealogyObservations
import SKUpper.MarkedAdapters.ObservedRecordSubdivisionV3
import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import all SKUpper.Assemblies.III.OriginalThermalSquaresV6
import all SKUpper.Assemblies.III.OriginalThermalClassFiveV6
import all SKUpper.Assemblies.III.PhysicalSourceNativePairV3
import all SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.Assemblies.III.CrossedReusePhysical
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterSubtree
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open FourPapersCommon QuantitativePaper QuantitativeFollowup
open SKUpper.Marked
open scoped Classical

namespace SKUpper.Route.EarlierFirstPayoffContacts

open EarlierFirstLaterTagCrop (rankedAppendMarks classTwoParts)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

private theorem base_originalTag_vertex {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (hqp : q < p) :
    let H := A.val.base
    (∀ a, H.skeleton.level a = q → originalMark H a → a = H.testedVertex (2, 3)) ∧
    (∀ a, H.skeleton.level a = p → originalMark H a → a = H.testedVertex (0, 1)) := by
  intro H
  obtain ⟨_, hG⟩ := A.property.1
  obtain ⟨m₀, hm₀, hn₀, _, hloc₀⟩ := A.property.2.1
  obtain ⟨m₁, hm₁, hn₁, _, hloc₁⟩ := A.property.2.2.1
  have early : H.testedVertex (2, 3) = m₀.vertex := by
    have hc : commonFieldPath H.original.tree (H.original.labels 2) (H.original.labels 3) =
        [.advance, .right] := by rw [hG]; rfl
    have ha : fieldNodeDepth H.original.tree [.advance] = some 2 := by rw [hG]; rfl
    have hb : fieldNodeDepth H.original.tree [.advance, .right] = some 2 := by rw [hG]; rfl
    have he := H.contraction.edge [.advance] .right 2 2 ha hb
    rw [ite_eq_left rfl] at he
    change H.contraction.point [.advance, .right] = H.contraction.point [.advance] at he
    unfold HistoryTree.testedVertex
    simp only [hc, he]
    exact congrArg Prod.fst hloc₀
  have late : H.testedVertex (0, 1) = m₁.vertex := by
    have hc : commonFieldPath H.original.tree (H.original.labels 0) (H.original.labels 1) =
        [.advance, .left, .advance] := by rw [hG]; rfl
    unfold HistoryTree.testedVertex
    simp only [hc]
    exact congrArg Prod.fst hloc₁
  have e₀ : H.skeleton.level m₀.vertex = q := by
    rw [← early, testedVertex_level, pairMeet, hG]
    rfl
  have e₁ : H.skeleton.level m₁.vertex = p := by
    rw [← late, testedVertex_level, pairMeet, hG]
    rfl
  have locate (a : Fin (H.vertices + 1)) (h : originalMark H a) :
      a = m₀.vertex ∨ a = m₁.vertex := by
    obtain ⟨m, hh, _⟩ := h
    have hm := List.mem_of_find?_eq_some hh
    have ha : m.vertex = a := of_decide_eq_true
      (List.find?_some (p := fun m : HistoryMark H.vertices => decide (m.vertex = a)) hh)
    have hb : m.name < A.val.base.nextMark := H.marksBelow m hm
    rw [A.property.2.2.2] at hb
    have hn : m.name = 0 ∨ m.name = 1 := by omega
    rcases hn with hn | hn
    · exact Or.inl (ha.symm.trans (congrArg HistoryMark.vertex
        (H.marksNamed m hm m₀ hm₀ (hn.trans hn₀.symm))))
    · exact Or.inr (ha.symm.trans (congrArg HistoryMark.vertex
        (H.marksNamed m hm m₁ hm₁ (hn.trans hn₁.symm))))
  constructor
  · intro a h ha
    rw [early]
    rcases locate a ha with h₀ | h₁
    · exact h₀
    · exact (hqp.ne (h.symm.trans ((congrArg H.skeleton.level h₁).trans e₁))).elim
  · intro a h ha
    rw [late]
    rcases locate a ha with h₀ | h₁
    · exact (hqp.ne (e₀.symm.trans ((congrArg H.skeleton.level h₀).symm.trans h))).elim
    · exact h₁

private theorem keep_testedVertex {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (i j : Fin k) :
    B.after.testedVertex (B.keep.spin i, B.keep.spin j) = B.keep.vertex (H.testedVertex (i, j)) := by
  let S := B.after.skeleton
  let a := H.testedVertex (i, j)
  let b := B.after.testedVertex (B.keep.spin i, B.keep.spin j)
  have ha : onAncestry H.skeleton a (H.skeleton.terminal i) :=
    (commonPoint_ancestry H i j).1
  have h₁ : onAncestry S (B.keep.vertex a) (S.terminal (B.keep.spin i)) := by
    change onAncestry B.after.skeleton (B.keep.vertex a) (B.after.skeleton.terminal (B.keep.spin i))
    rw [← B.keep.terminals]
    exact (EarlierFirstLaterSubtree.kept_ancestry B a (H.skeleton.terminal i)).2 ha
  have h₂ : onAncestry S b (S.terminal (B.keep.spin i)) :=
    (commonPoint_ancestry B.after (B.keep.spin i) (B.keep.spin j)).1
  have he : S.level b = S.level (B.keep.vertex a) := by
    change B.after.skeleton.level (B.after.testedVertex (B.keep.spin i,B.keep.spin j)) =
      B.after.skeleton.level (B.keep.vertex a)
    rw [keep_level B.keep a, testedVertex_level, pairMeet_keep]
    exact (testedVertex_level H (i,j)).symm
  by_contra hne
  rcases anc_linear S h₂ h₁ with h | h
  · exact (anc_lt S h hne).ne he
  · exact (anc_lt S h (Ne.symm hne)).ne he.symm

private theorem appended_tag_anchor {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : legalMove D A.val.base.skeleton u) (hv : legalMove D (u.apply A.val.first).after.skeleton v)
    (r : Level) (a b : Fin 4)
    (hBase : ∀ t, A.val.base.skeleton.level t = r → originalMark A.val.base t →
      t = A.val.base.testedVertex (a, b))
    (ab : Fin (A.val.summand u v).arity × Fin (A.val.summand u v).arity)
    (ht : atOriginalTag (A.val.summand u v).history ab r) :
    r ≤ pairMeet (A.val.summand u v).history.original (ab.1, (A.val.summand u v).original a) := by
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  let X := A.val.summand u v
  let s := X.history.testedVertex ab
  have hs : X.history.skeleton.level s = r := (testedVertex_level _ _).trans ht.1
  have hm : originalMark X.history s := (isOriginal_iff _ _ _).1 ht.2
  obtain ⟨_, hV, hrV⟩ := rankedAppendMarks (A.val.secondGeometry u) v hv
  obtain ⟨_, hU, hrU⟩ := rankedAppendMarks A.val.firstGeometry u hu
  obtain ⟨j, hj, mj⟩ := (mark_transport V hV hrV s).1 hm
  obtain ⟨t, htj, mt⟩ := (mark_transport U hU hrU j).1 mj
  have he : A.val.base.skeleton.level t = r := by
    rw [← keep_level U.keep t, htj, ← keep_level V.keep j, hj]
    exact hs
  have old : s = X.history.testedVertex (X.original a, X.original b) := by
    change s = V.after.testedVertex (V.keep.spin (U.keep.spin a), V.keep.spin (U.keep.spin b))
    rw [keep_testedVertex, keep_testedVertex, ← hBase t he mt, htj, hj]
  have anc := (commonPoint_ancestry X.history (X.original a) (X.original b)).1
  change onAncestry X.history.skeleton (X.history.testedVertex (X.original a, X.original b))
    (X.history.skeleton.terminal (X.original a)) at anc
  rw [← old] at anc
  have h := commonPoint_max X.history (commonPoint_ancestry X.history ab.1 ab.2).1 anc
  rw [commonPoint_time] at h
  change X.history.skeleton.level s ≤ _ at h
  rw [hs] at h
  exact h

private theorem measurable_enteringClip (D : Trial) (q : Level) :
    Measurable (fun z : Couplings D.N × (Fin D.N → ℝ) => enteringClip D q z.1 z.2) := by
  let κ := cavityVectorEndpointSpinKernel (n := D.N)
    D.profile.val D.β (oldTime D) (oldTimeBound D) q
  let f := fun z : Couplings D.N × (Fin D.N → ℝ) => ((z.1, (0 : ℝ)), WithLp.toLp 2 z.2)
  have hf : Measurable f := (measurable_fst.prodMk measurable_const).prodMk
    ((WithLp.measurable_toLp 2 _).comp measurable_snd)
  have w (σ : Configuration D.N) : Measurable (fun z => (κ (f z)).real {σ}) :=
    ((κ.measurable_coe (measurableSet_singleton σ)).comp hf).ennreal_toReal
  unfold enteringClip
  exact Finset.measurable_sum _ fun σ _ => Finset.measurable_sum _ fun τ _ =>
    ((w σ).mul (w τ)).mul_const _

private def projectedMixedReadout (D : Trial) (p q : Level) {k l : ℕ}
    (ab : Fin k × Fin k) (clipSlot early late : Fin l) (y : ObservedTreeSample D.N k l) : ℝ :=
  enteringClip D q y.1 (y.2.2 clipSlot) *
    (overlap D.N (y.2.1 ab.1) (y.2.1 ab.2) - enteringSelf D q y.1 (y.2.2 early)) *
    (enteringSelf D p y.1 (y.2.2 late) - expectedSelfOverlap D p)

private theorem measurable_projectedMixedReadout (D : Trial) (p q : Level) {k l : ℕ}
    (ab : Fin k × Fin k) (clipSlot early late : Fin l) :
    Measurable (projectedMixedReadout D p q ab clipSlot early late) := by
  let Ω := ObservedTreeSample D.N k l
  have hE (i : Fin l) : Measurable (fun y : Ω => (y.1, y.2.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.snd)
  have hS (i : Fin k) : Measurable (fun y : Ω => y.2.1 i) :=
    (measurable_pi_apply i).comp measurable_snd.fst
  have hO : Measurable (fun y : Ω => overlap D.N (y.2.1 ab.1) (y.2.1 ab.2)) :=
    (measurable_of_finite (fun z : Configuration D.N × Configuration D.N =>
      overlap D.N z.1 z.2)).comp ((hS _).prodMk (hS _))
  exact (((measurable_enteringClip D q).comp (hE clipSlot)).mul
    (hO.sub ((measurable_enteringSelf_uncurry D q).comp (hE early)))).mul
    (((measurable_enteringSelf_uncurry D p).comp (hE late)).sub_const _)

private def prefixPath {k : ℕ} (f : Fin 4 → Fin k) : Fin 2 → Fin k :=
  fun i => if i = 0 then f 2 else f 0

private def prefixMark (p q : Level) : Fin 2 → Level := fun i => if i = 0 then q else p

private theorem projectedMixedMoment_anchor {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (hqp : q < p)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : legalMove D A.val.base.skeleton u)
    (hv : legalMove D (u.apply A.val.first).after.skeleton v) (reverse : Bool)
    (he : let X := A.val.summand u v
      atOriginalTag X.history (if reverse then X.second else X.first) q)
    (hl : let X := A.val.summand u v
      atOriginalTag X.history (if reverse then X.first else X.second) p) :
    let X := A.val.summand u v
    physicalComponentMoment (D := D) q X (if reverse then .prefix else .thermal)
      (if reverse then .thermal else .prefix) .projected =
        ∫ y, projectedMixedReadout D p q (if reverse then X.second else X.first) 0 0 1 y
          ∂observedTreeLaw (physicalRow D) X.history.original (prefixPath X.original) (prefixMark p q) := by
  intro X
  let early : Fin X.arity × Fin X.arity := if reverse then X.second else X.first
  let late : Fin X.arity × Fin X.arity := if reverse then X.first else X.second
  let i : Fin 3 := if reverse then 2 else 1
  let j : Fin 3 := if reverse then 1 else 2
  let G := X.history.original
  let R := physicalRow D
  have heq : pairMeet G early = q := he.1
  have hlp : pairMeet G late = p := hl.1
  obtain ⟨hq, hp⟩ := base_originalTag_vertex A hqp
  have hEarly : q ≤ pairMeet G (early.1, X.original 2) :=
    appended_tag_anchor A u v hu hv q 2 3 hq early he
  have hLate : p ≤ pairMeet G (late.1, X.original 0) :=
    appended_tag_anchor A u v hu hv p 0 1 hp late hl
  have hProt : pairMeet G (X.original 2, X.original 3) = q := protectedAppend_protectedMeetV6 A u v
  let path (a : Fin 3) := if a = 0 then X.original 2 else if a = 1 then X.first.1 else X.second.1
  let mark (a : Fin 3) := if a = 0 then pairMeet G (X.original 2, X.original 3)
    else if a = 1 then pairMeet G X.first else pairMeet G X.second
  let read := nativeObservation R G path mark
  let fixed := nativeObservation R G (prefixPath X.original) (prefixMark p q)
  change _ = ∫ y, projectedMixedReadout D p q early 0 0 1 y ∂(rawLaw R G.level G.tree).map fixed
  calc
    _ = ∫ y, projectedMixedReadout D p q early 0 i j y
        ∂(rawLaw R G.level G.tree).map read := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro y
      unfold physicalProtectedPart physicalPairPart projectedMixedReadout
      cases reverse
      · have h₁ : pairMeet X.history.original X.first = q := heq
        have h₂ : pairMeet X.history.original X.second = p := hlp
        simp [early, i, j, h₁, h₂]
      · have h₁ : pairMeet X.history.original X.first = p := hlp
        have h₂ : pairMeet X.history.original X.second = q := heq
        simp [early, i, j, h₁, h₂, mul_right_comm]
    _ = _ := by
      rw [integral_map (measurable_nativeObservation R G path mark).aemeasurable
        (measurable_projectedMixedReadout D p q early 0 i j).aestronglyMeasurable,
        integral_map (measurable_nativeObservation R G _ _).aemeasurable
          (measurable_projectedMixedReadout D p q early 0 0 1).aestronglyMeasurable]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      have eqEarly := fieldAlong_agree_before_meet R G.level G.schedule.1 G.tree
        (G.labels early.1) (G.labels (X.original 2)) 0 z.2 q hEarly
      have eqLate := fieldAlong_agree_before_meet R G.level G.schedule.1 G.tree
        (G.labels late.1) (G.labels (X.original 0)) 0 z.2 p hLate
      have hpathEarly : path i = early.1 := by
        cases reverse <;> simp [path, i, early, show (2 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 1 by decide]
      have hpathLate : path j = late.1 := by
        cases reverse <;> simp [path, j, late, show (2 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 1 by decide]
      have hmarkEarly : mark i = q := by
        cases reverse <;> simpa [mark, i, early] using heq
      have hmarkLate : mark j = p := by
        cases reverse <;> simpa [mark, j, late] using hlp
      have hPath0 : path 0 = X.original 2 := by simp [path]
      have hMark0 : mark 0 = q := by simp [mark, hProt]
      simp only [projectedMixedReadout, nativeObservation, hPath0, hMark0, hpathEarly, hpathLate,
        hmarkEarly, hmarkLate, prefixPath, prefixMark, ite_true, ite_false,
        eqEarly, eqLate, show (1 : Fin 2) ≠ 0 by decide]

private def pullObserved {m k n l : ℕ} (f : Fin n → Fin k) :
    ObservedTreeSample m k l → ObservedTreeSample m n l :=
  fun s => (s.1, s.2.1 ∘ f, s.2.2)

private theorem measurable_pullObserved {m k n l : ℕ} (f : Fin n → Fin k) :
    Measurable (pullObserved (m := m) (l := l) f) :=
  measurable_fst.prodMk
    ((Measurable.of_eval (fun i => (measurable_pi_apply (f i)).comp measurable_snd.fst)).prodMk
      measurable_snd.snd)

private theorem selectedObservedLaw_eq_of_meets {m k n d l : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (G : OriginalTree k) (J : OriginalTree n)
    (f : Fin d → Fin k) (g : Fin d → Fin n) (hd : 0 < d)
    (hEq : ∀ i j, f i = f j ↔ g i = g j)
    (hMeet : ∀ i j, pairMeet G (f i, f j) = pairMeet J (g i, g j))
    (path : Fin l → Fin d) (mark : Fin l → Level) :
    (observedTreeLaw R G (f ∘ path) mark).map (pullObserved f) =
      (observedTreeLaw R J (g ∘ path) mark).map (pullObserved g) := by
  let S := Finset.univ.image f
  let t := Fintype.card {k // k ∈ S}
  let e : Fin t ≃ {k // k ∈ S} := (Fintype.equivFin _).symm
  let a : Fin t → Fin k := fun i => (e i).val
  have hf (i : Fin d) : f i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  let index : Fin d → Fin t := fun i => e.symm ⟨f i, hf i⟩
  have ha (i : Fin d) : a (index i) = f i := congrArg Subtype.val (e.apply_symm_apply _)
  have hPre (i : Fin t) : ∃ j, f j = a i := by
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp (e i).property
    exact ⟨j, h⟩
  choose ix hix using hPre
  let b : Fin t → Fin n := fun j => g (ix j)
  have hb (i : Fin d) : b (index i) = g i := (hEq _ _).1 ((hix _).trans (ha i))
  have hai : Function.Injective a := Subtype.val_injective.comp e.injective
  have hbi : Function.Injective b := by
    intro i j hij
    apply hai
    exact (hix i).symm.trans (((hEq _ _).2 hij).trans (hix j))
  have ht : 0 < t := Nat.zero_lt_of_lt (index ⟨0, hd⟩).isLt
  obtain ⟨G', _, _, hG, hg⟩ := fixedScheduleObservedPruningV3 m t k R hR G a hai ht
  obtain ⟨J', _, _, hJ, hj⟩ := fixedScheduleObservedPruningV3 m t n R hR J b hbi ht
  have hm (i j : Fin t) : pairMeet G' (i, j) = pairMeet J' (i, j) := by
    rw [show pairMeet G' (i, j) = pairMeet G (a i, a j) from hG i j,
      show pairMeet J' (i, j) = pairMeet J (b i, b j) from hJ i j, ← hix i, ← hix j]
    exact hMeet _ _
  let path' := index ∘ path
  have hG' := hg l path' mark
  have hJ' := hj l path' mark
  change (observedTreeLaw R G (a ∘ path') mark).map (pullObserved a) = _ at hG'
  change (observedTreeLaw R J (b ∘ path') mark).map (pullObserved b) = _ at hJ'
  have hfa : a ∘ index = f := funext ha
  have hgb : b ∘ index = g := funext hb
  have hPa : a ∘ path' = f ∘ path := funext fun i => ha (path i)
  have hPb : b ∘ path' = g ∘ path := funext fun i => hb (path i)
  rw [hPa] at hG'
  rw [hPb] at hJ'
  have hMapG : ((observedTreeLaw R G (f ∘ path) mark).map (pullObserved a)).map
      (pullObserved index) = (observedTreeLaw R G (f ∘ path) mark).map (pullObserved f) := by
    rw [Measure.map_map (measurable_pullObserved _) (measurable_pullObserved _), ← hfa]
    rfl
  have hMapJ : ((observedTreeLaw R J (g ∘ path) mark).map (pullObserved b)).map
      (pullObserved index) = (observedTreeLaw R J (g ∘ path) mark).map (pullObserved g) := by
    rw [Measure.map_map (measurable_pullObserved _) (measurable_pullObserved _), ← hgb]
    rfl
  rw [← hMapG, ← hMapJ, hG', hJ', observedRecordSubdivisionV3 m t l R hR G' J' hm path' mark]

private def scalarElapsedTree (D : Trial) (clock : VarianceClockGeometry D)
    {k : ℕ} (G : OriginalTree k) : OriginalTree k :=
  ⟨G.depth, G.tree, varianceMap D ∘ G.level,
    ⟨clock.2.2.2.2.1.monotone.comp_antitone G.schedule.1,
      (congrArg (varianceMap D) G.schedule.2.1).trans clock.2.2.2.2.2.2.1,
      (congrArg (varianceMap D) G.schedule.2.2).trans clock.2.2.2.2.2.1⟩, G.labels⟩

def scalarEndpoints {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H)
    (a b : Fin k) : Fin 6 → Fin X.arity :=
  ![X.original a, X.original b, X.first.1, X.first.2, X.second.1, X.second.2]

private def endpointIndex (b : Fin 3) (second : Bool) : Fin 6 :=
  ⟨2 * b.val + (if second then 1 else 0), by have := b.isLt; cases second <;> simp <;> omega⟩

private theorem scalarEndpoints_pair {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H)
    (a b : Fin k) (i : Fin 3) :
    (scalarEndpoints X a b (endpointIndex i false), scalarEndpoints X a b (endpointIndex i true)) =
      X.pair a b i := by
  fin_cases i <;> rfl

private def scalarReadout (B : Finset (Fin 3)) (z : ObservedTreeSample 1 6 0) : ℝ :=
  ∏ i ∈ B, Paper.spinSign (z.2.1 (endpointIndex i false) 0) *
    Paper.spinSign (z.2.1 (endpointIndex i true) 0)

theorem scalarCumulant_eq_of_contacts {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {k n : ℕ} {H : HistoryTree k} {J : HistoryTree n}
    (X : ConnectedSummand H) (Y : ConnectedSummand J) (a b : Fin k) (c d : Fin n)
    (hEq : ∀ i j, scalarEndpoints X a b i = scalarEndpoints X a b j ↔
      scalarEndpoints Y c d i = scalarEndpoints Y c d j)
    (hMeet : ∀ i j, pairMeet X.history.original (scalarEndpoints X a b i, scalarEndpoints X a b j) =
      pairMeet Y.history.original (scalarEndpoints Y c d i, scalarEndpoints Y c d j)) :
    scalarSourceCumulant D X a b = scalarSourceCumulant D Y c d := by
  let R := responseScalarRow D
  let E := scalarElapsedTree D clock X.history.original
  let F := scalarElapsedTree D clock Y.history.original
  let f := scalarEndpoints X a b
  let g := scalarEndpoints Y c d
  let path : Fin 0 → Fin 6 := Fin.elim0
  let mark : Fin 0 → Level := Fin.elim0
  have hLaw := selectedObservedLaw_eq_of_meets R (responseScalarRow_admissible D mass)
    E F f g (by decide) hEq (fun i j => congrArg (varianceMap D) (hMeet i j)) path mark
  have eval {r : ℕ} {L : HistoryTree r} (Z : ConnectedSummand L) (j k : Fin r)
      (B : Finset (Fin 3)) :
      scalarPairMoment D Z j k B =
        ∫ y, scalarReadout B y ∂(observedTreeLaw R (scalarElapsedTree D clock Z.history.original)
          (scalarEndpoints Z j k ∘ path) mark).map (pullObserved (scalarEndpoints Z j k)) := by
    let T := scalarElapsedTree D clock Z.history.original
    let h := scalarEndpoints Z j k
    let read := nativeObservation R T (h ∘ path) mark
    have hm : Measurable (scalarReadout B) :=
      (measurable_of_finite (fun s : Fin 6 → Configuration 1 =>
        ∏ i ∈ B, Paper.spinSign (s (endpointIndex i false) 0) *
          Paper.spinSign (s (endpointIndex i true) 0))).comp measurable_snd.fst
    change _ = ∫ y, scalarReadout B y ∂((rawLaw R T.level T.tree).map read).map (pullObserved h)
    rw [Measure.map_map (measurable_pullObserved h) (measurable_nativeObservation R T _ _),
      integral_map ((measurable_pullObserved h).comp (measurable_nativeObservation R T _ _)).aemeasurable
        hm.aestronglyMeasurable]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    unfold scalarReadout
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [Function.comp_apply, pullObserved, read, nativeObservation, T, scalarElapsedTree]
    have h₁ := congrArg Prod.fst (scalarEndpoints_pair Z j k i)
    have h₂ := congrArg Prod.snd (scalarEndpoints_pair Z j k i)
    change scalarEndpoints Z j k (endpointIndex i false) = (Z.pair j k i).1 at h₁
    change scalarEndpoints Z j k (endpointIndex i true) = (Z.pair j k i).2 at h₂
    change _ = Paper.spinSign (spinAt (Z.history.original.labels (scalarEndpoints Z j k
      (endpointIndex i false))) y.2 0) *
      Paper.spinSign (spinAt (Z.history.original.labels (scalarEndpoints Z j k
        (endpointIndex i true))) y.2 0)
    rw [h₁, h₂]
  have hMoment (B : Finset (Fin 3)) : scalarPairMoment D X a b B = scalarPairMoment D Y c d B := by
    rw [eval, eval]
    exact congrArg (fun μ : Measure (ObservedTreeSample 1 6 0) => ∫ y, scalarReadout B y ∂μ) hLaw
  simp only [scalarSourceCumulant, hMoment]

private theorem projectedReadout_eq_of_contacts (D : Trial) (p q : Level)
    {k l : ℕ} (G : OriginalTree k) (J : OriginalTree l)
    (f : Fin 3 → Fin k) (g : Fin 3 → Fin l)
    (hEq : ∀ i j, f i = f j ↔ g i = g j)
    (hMeet : ∀ i j, pairMeet G (f i, f j) = pairMeet J (g i, g j)) :
    (∫ y, projectedMixedReadout D p q (f 1, f 2) 0 0 1 y ∂
      observedTreeLaw (physicalRow D) G (fun _ : Fin 2 => f 0) (prefixMark p q)) =
    (∫ y, projectedMixedReadout D p q (g 1, g 2) 0 0 1 y ∂
      observedTreeLaw (physicalRow D) J (fun _ : Fin 2 => g 0) (prefixMark p q)) := by
  let R := physicalRow D
  let P := projectedMixedReadout D p q (1, 2) (k := 3) (l := 2) 0 0 1
  have hP := measurable_projectedMixedReadout D p q (1, 2) (k := 3) (l := 2) 0 0 1
  have h := selectedObservedLaw_eq_of_meets R (physicalSourceRow_admissible D) G J f g
    (by decide) hEq hMeet (fun _ : Fin 2 => 0) (prefixMark p q)
  calc
    _ = ∫ y, P y ∂(observedTreeLaw R G (fun _ : Fin 2 => f 0) (prefixMark p q)).map
        (pullObserved f) :=
      (integral_map (measurable_pullObserved f).aemeasurable hP.aestronglyMeasurable).symm
    _ = ∫ y, P y ∂(observedTreeLaw R J (fun _ : Fin 2 => g 0) (prefixMark p q)).map
        (pullObserved g) :=
      congrArg (fun μ : Measure (ObservedTreeSample D.N 3 2) => ∫ y, P y ∂μ) h
    _ = _ := integral_map (measurable_pullObserved g).aemeasurable hP.aestronglyMeasurable

private theorem prefixLaw_on_stem {D : Trial} {p q : Level}
    {k : ℕ} (G : OriginalTree k) (f : Fin 4 → Fin k)
    (hq : q ≤ pairMeet G (f 2, f 0)) :
    observedTreeLaw (physicalRow D) G (prefixPath f) (prefixMark p q) =
      observedTreeLaw (physicalRow D) G (fun _ : Fin 2 => f 0) (prefixMark p q) := by
  unfold observedTreeLaw
  apply congrArg (fun read => (rawLaw (physicalRow D) G.level G.tree).map read)
  funext z
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  fin_cases i
  · exact fieldAlong_agree_before_meet (physicalRow D) G.level G.schedule.1 G.tree
      (G.labels (f 2)) (G.labels (f 0)) 0 z.2 q hq
  · rfl

private theorem protectedAppend_crossMeet {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (u : A.val.FirstChoice) (v : A.val.SecondChoice u) :
    let X := A.val.summand u v
    pairMeet X.history.original (X.original 2, X.original 0) = q := by
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  change pairMeet V.after.original (V.keep.spin (U.keep.spin 2), V.keep.spin (U.keep.spin 0)) = _
  rw [pairMeet_keep, pairMeet_keep]
  obtain ⟨_, hG⟩ := A.property.1
  rw [pairMeet, hG]
  rfl

theorem projectedMixedMoment_eq_of_contacts {D : Trial} {p q : Level}
    (A B : protectedAppendsChoice D p q) (hqp : q < p) (reverse : Bool)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (a : B.val.FirstChoice) (b : B.val.SecondChoice a)
    (hu : legalMove D A.val.base.skeleton u)
    (hv : legalMove D (u.apply A.val.first).after.skeleton v)
    (ha : legalMove D B.val.base.skeleton a)
    (hb : legalMove D (a.apply B.val.first).after.skeleton b)
    (heX : let X := A.val.summand u v
      atOriginalTag X.history (if reverse then X.second else X.first) q)
    (hlX : let X := A.val.summand u v
      atOriginalTag X.history (if reverse then X.first else X.second) p)
    (heY : let Y := B.val.summand a b
      atOriginalTag Y.history (if reverse then Y.second else Y.first) q)
    (hlY : let Y := B.val.summand a b
      atOriginalTag Y.history (if reverse then Y.first else Y.second) p)
    (hEq : ∀ i j, scalarEndpoints (A.val.summand u v) 0 1 i = scalarEndpoints (A.val.summand u v) 0 1 j ↔
      scalarEndpoints (B.val.summand a b) 0 1 i = scalarEndpoints (B.val.summand a b) 0 1 j)
    (hMeet : ∀ i j,
      let X := A.val.summand u v
      let Y := B.val.summand a b
      pairMeet X.history.original (scalarEndpoints X 0 1 i, scalarEndpoints X 0 1 j) =
        pairMeet Y.history.original (scalarEndpoints Y 0 1 i, scalarEndpoints Y 0 1 j)) :
    physicalComponentMoment (D := D) q (A.val.summand u v)
      (if reverse then .prefix else .thermal) (if reverse then .thermal else .prefix) .projected =
    physicalComponentMoment (D := D) q (B.val.summand a b)
      (if reverse then .prefix else .thermal) (if reverse then .thermal else .prefix) .projected := by
  let X := A.val.summand u v
  let Y := B.val.summand a b
  let R := physicalRow D
  let G := X.history.original
  let J := Y.history.original
  let slot : Fin 3 → Fin 6 := ![0, if reverse then 4 else 2, if reverse then 5 else 3]
  let f := scalarEndpoints X 0 1 ∘ slot
  let g := scalarEndpoints Y 0 1 ∘ slot
  have hF := projectedReadout_eq_of_contacts D p q G J f g
    (fun i j => hEq (slot i) (slot j)) (fun i j => hMeet (slot i) (slot j))
  have hX := projectedMixedMoment_anchor A hqp u v hu hv reverse heX hlX
  have hY := projectedMixedMoment_anchor B hqp a b ha hb reverse heY hlY
  have hx := prefixLaw_on_stem (D := D) (p := p) G X.original (protectedAppend_crossMeet A u v).ge
  have hy := prefixLaw_on_stem (D := D) (p := p) J Y.original (protectedAppend_crossMeet B a b).ge
  refine hX.trans (Eq.trans ?_ hY.symm)
  cases reverse <;> simpa [f, g, slot, scalarEndpoints, G, J, ← hx, ← hy] using hF

theorem classTwoPayoff_eq_of_contacts {D : Trial} {p q : Level}
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (A B : protectedAppendsChoice D p q) (hqp : q < p)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (a : B.val.FirstChoice) (b : B.val.SecondChoice a)
    (hu : legalMove D A.val.base.skeleton u)
    (hv : legalMove D (u.apply A.val.first).after.skeleton v)
    (ha : legalMove D B.val.base.skeleton a)
    (hb : legalMove D (a.apply B.val.first).after.skeleton b) :
    let X := A.val.summand u v
    let Y := B.val.summand a b
    atOriginalTag X.history X.first q → atOriginalTag Y.history Y.first q →
    (atOriginalTag X.history X.second p ↔ atOriginalTag Y.history Y.second p) →
    (∀ i j, scalarEndpoints X 0 1 i = scalarEndpoints X 0 1 j ↔
      scalarEndpoints Y 0 1 i = scalarEndpoints Y 0 1 j) →
    (∀ i j, pairMeet X.history.original (scalarEndpoints X 0 1 i, scalarEndpoints X 0 1 j) =
      pairMeet Y.history.original (scalarEndpoints Y 0 1 i, scalarEndpoints Y 0 1 j)) →
    strictOriginalThermalPayoffV6 D q 2 X = strictOriginalThermalPayoffV6 D q 2 Y := by
  intro X Y hX hY hSecond hEq hMeet
  have origX := protectedAppend_originalMeetLevelsV6 A u v hu hv
  have origY := protectedAppend_originalMeetLevelsV6 B a b ha hb
  have firstX : X.history.testedOrigin X.first = .earlier := by
    rcases hX.2 with h | h
    · exact h
    · exact (hqp.ne (hX.1.symm.trans ((origX X.first).2 h))).elim
  have firstY : Y.history.testedOrigin Y.first = .earlier := by
    rcases hY.2 with h | h
    · exact h
    · exact (hqp.ne (hY.1.symm.trans ((origY Y.first).2 h))).elim
  have lateX : atOriginalTag X.history X.second p ↔ X.history.testedOrigin X.second = .later := by
    refine ⟨?_,fun h => ⟨(origX X.second).2 h,Or.inr h⟩⟩
    rintro ⟨h,ho | ho⟩
    · exact (hqp.ne (((origX X.second).1 ho).symm.trans h)).elim
    · exact ho
  have lateY : atOriginalTag Y.history Y.second p ↔ Y.history.testedOrigin Y.second = .later := by
    refine ⟨?_,fun h => ⟨(origY Y.second).2 h,Or.inr h⟩⟩
    rintro ⟨h,ho | ho⟩
    · exact (hqp.ne (((origY Y.second).1 ho).symm.trans h)).elim
    · exact ho
  unfold strictOriginalThermalPayoffV6
  have earlyNe : TestedOrigin.earlier ≠ TestedOrigin.later := by decide
  simp only [classTwoParts,firstX,firstY,true_and,earlyNe,false_and,ite_false]
  by_cases hLate : atOriginalTag X.history X.second p
  · have hp := projectedMixedMoment_eq_of_contacts A B hqp false u v a b hu hv ha hb
      hX hLate hY (hSecond.1 hLate) hEq hMeet
    simp only [lateX.1 hLate,lateY.1 (hSecond.1 hLate),ite_true]
    rw [scalarCumulant_eq_of_contacts clock mass X Y 0 1 0 1 hEq hMeet]
    exact congrArg (scalarSourceCumulant D Y 0 1 * ·) hp
  · have hnX : X.history.testedOrigin X.second ≠ .later := fun e => hLate (lateX.2 e)
    have hnY : Y.history.testedOrigin Y.second ≠ .later := fun e => hLate (hSecond.2 (lateY.2 e))
    simp [hnX,hnY]

end SKUpper.Route.EarlierFirstPayoffContacts
