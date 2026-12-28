module
public import SKUpper.Assemblies.III.TaggedEarlierV3
public import SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.III.MatchedReuseRankSumV6
import SKUpper.Marked.GenealogyAttach
import SKUpper.Marked.GenealogyRanks
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open Set MeasureTheory Filter QuantitativeFollowup
open scoped Classical ENNReal BigOperators

namespace SKUpper.Route
open Marked TaggedEarlierV3
open private addressRanks_ae from SKUpper.Assemblies.III.MatchedReuseRankSumV6

private theorem measurableSet_structural {v : ℕ} (i : Fin (v+1)) :
    MeasurableSet ({Sum.inl i} : Set (AddressChoice v)) := by
  rw [measurableSet_sum_iff]
  refine ⟨?_, ?_⟩
  · have h : Sum.inl ⁻¹' ({Sum.inl i} : Set (AddressChoice v)) = {i} := by ext a; simp
    rw [h]
    exact measurableSet_singleton _
  · have h : Sum.inr ⁻¹' ({Sum.inl i} : Set (AddressChoice v)) = ∅ := by ext a; simp
    rw [h]
    exact MeasurableSet.empty

@[expose] def OriginalNamesAt {k : ℕ} (H : HistoryTree k) (i : Fin (H.vertices+1)) : Prop :=
  (∃ m, H.marks.find? (fun m => decide (m.vertex = i)) = some m ∧ m.rank = none) ∧
    ∀ m ∈ H.marks, m.rank = none → m.vertex = i

private theorem OriginalNamesAt.keep {k : ℕ} {H : HistoryTree k} {i : Fin (H.vertices+1)}
    (named : OriginalNamesAt H i) (B : AddressedAppend H)
    {extras : List (HistoryMark B.after.vertices)} (hmarks : AppendMarks B extras)
    (drawn : ∀ m ∈ extras, m.rank ≠ none) : OriginalNamesAt B.after (B.keep.vertex i) := by
  let lift : HistoryMark H.vertices → HistoryMark B.after.vertices :=
    fun m => ⟨m.name,m.rank,B.keep.vertex m.vertex⟩
  let pred := fun m : HistoryMark B.after.vertices => decide (m.vertex = B.keep.vertex i)
  have inj : Function.Injective B.keep.vertex :=
    fun _ _ h => H.vertexKeyInjective (by rw [← B.keep.vertex_key, h, B.keep.vertex_key])
  have hpred : pred ∘ lift = fun m : HistoryMark H.vertices => decide (m.vertex = i) := by
    funext m
    simp [pred,lift,inj.eq_iff]
  obtain ⟨m,hm,hnone⟩ := named.1
  constructor
  · refine ⟨lift m, ?_, hnone⟩
    rw [hmarks.2]
    change (H.marks.map lift ++ extras).find? pred = some (lift m)
    rw [List.find?_append, List.find?_map, hpred, hm]
    simp
  · intro m' hm' hnone'
    rw [hmarks.2] at hm'
    rcases List.mem_append.mp hm' with old | new
    · obtain ⟨m₀,hm₀,rfl⟩ := List.mem_map.mp old
      exact congrArg B.keep.vertex (named.2 m₀ hm₀ hnone')
    · exact (drawn m' new hnone').elim

private theorem OriginalNamesAt.tag_iff {k : ℕ} {H : HistoryTree k}
    {i : Fin (H.vertices+1)} (named : OriginalNamesAt H i) (a b : Fin k) (p : Level) :
    atOriginalTag H (a,b) p ↔ pairMeet H.original (a,b) = p ∧ H.testedVertex (a,b) = i := by
  rw [atOriginalTag_iff]
  constructor
  · rintro ⟨hp,m,hm,none⟩
    have hv : m.vertex = H.testedVertex (a,b) := by
      simpa only [decide_eq_true_eq] using (List.find?_some hm)
    exact ⟨hp,hv.symm.trans (named.2 m (List.mem_of_find?_eq_some hm) none)⟩
  · rintro ⟨hp,hv⟩
    rw [hv]
    exact ⟨hp,named.1⟩

private theorem same_pairMeet_testedVertex {D : Trial} {k : ℕ} {H : HistoryTree k}
    {S : AddressedSource D H} (hg : CanonicalAppendGeometry S) (a : AddressChoice H.vertices)
    (ha : legalChoice D H.skeleton a) :
    let B := S.same a
    Located B (choiceAddress D H.skeleton a) (B.after.testedVertex (B.first,B.second)) ∧
      pairMeet B.after.original (B.first,B.second) = (choiceAddress D H.skeleton a).2 := by
  intro B
  obtain ⟨j,loc,h₁,h₂,hdist,_,_⟩ := hg.2.2.2.1 a ha
  let T := B.after.skeleton
  change FreshExit B j B.first at h₁
  change FreshExit B j B.second at h₂
  have hlegal : legalAddress H.skeleton (choiceAddress D H.skeleton a) := by
    cases a with
    | inl i => exact Or.inl rfl
    | inr ia => exact ha.2
  have level : T.level j = (choiceAddress D H.skeleton a).2 :=
    (congrArg Prod.snd loc).symm.trans (B.keep.same_time _ hlegal)
  have hm : pairMeet B.after.original (B.first,B.second) = T.level j := by
    rw [pairMeet, terminalMeets_of_contraction _ _ _ _ ⟨B.after.contraction⟩]
    change addressMeet T (T.terminal B.first,1) (T.terminal B.second,1) = T.level j
    by_cases top : T.level j = 1
    · have h₁' : T.terminal B.first = j := by simpa only [FreshExit, T, top, ite_true] using h₁.2
      have h₂' : T.terminal B.second = j := by simpa only [FreshExit, T, top, ite_true] using h₂.2
      simp [h₁',h₂',addressMeet,top]
    · have h₁' := h₁.2
      have h₂' := h₂.2
      change (if T.level j = 1 then _ else _) at h₁' h₂'
      rw [ite_eq_right top] at h₁' h₂'
      exact addressMeet_fork T h₁'.1 (fun e => top (hdist e).2) h₁'.2.1 h₂'.2.1
        (T.ends _) (T.ends _) (lt_of_le_of_ne (T.level j).property.2 top)
  have anc : onAncestry T j (T.terminal B.first) := by
    by_cases top : T.level j = 1
    · have h₁' : T.terminal B.first = j := by simpa only [FreshExit, T, top, ite_true] using h₁.2
      rw [h₁']
      exact ⟨0,Nat.zero_le _,rfl⟩
    · have h₁' := h₁.2
      change (if T.level j = 1 then _ else _) at h₁'
      rw [ite_eq_right top] at h₁'
      have hV : 1 ≤ B.after.vertices := by
        have h := (T.terminal B.first).isLt
        have hn : (T.terminal B.first).val ≠ 0 := fun he => h₁'.1 (Fin.ext he)
        omega
      exact ⟨1,hV,h₁'.2.1⟩
  obtain ⟨testedLevel,testedAnc,_,_⟩ := commonPointGeometry B.after.contraction B.first B.second
  change T.level (B.after.testedVertex (B.first,B.second)) = _ at testedLevel
  change onAncestry T (B.after.testedVertex (B.first,B.second)) (T.terminal B.first) at testedAnc
  have eq := ancestor_eq_of_level_eq testedAnc anc (testedLevel.trans hm)
  exact ⟨eq.symm ▸ loc,hm.trans level⟩

private theorem same_atOriginalTag_iff {D : Trial} {k : ℕ} {H : HistoryTree k}
    {S : AddressedSource D H} (hg : CanonicalAppendGeometry S) {i : Fin (H.vertices+1)}
    (named : OriginalNamesAt H i) {p : Level} (hi : H.skeleton.level i = p)
    (a : AddressChoice H.vertices) (ha : legalChoice D H.skeleton a) :
    let B := S.same a
    atOriginalTag B.after (B.first,B.second) p ↔ choiceAddress D H.skeleton a = (i,p) := by
  intro B
  have hlegal : legalAddress H.skeleton (choiceAddress D H.skeleton a) := by
    cases a with
    | inl i => exact Or.inl rfl
    | inr ia => exact ha.2
  obtain ⟨loc,level⟩ := same_pairMeet_testedVertex hg a ha
  obtain ⟨j,_,_,_,_,_,marks⟩ := hg.2.2.2.1 a ha
  have named' := named.keep B marks (newMarks_haveRanks H.nextMark j a)
  rw [named'.tag_iff,level]
  change B.keep.point (choiceAddress D H.skeleton a) =
    (B.after.testedVertex (B.first,B.second), B.after.skeleton.level (B.after.testedVertex (B.first,B.second))) at loc
  have vertex : B.after.testedVertex (B.first,B.second) = B.keep.vertex i ↔
      choiceAddress D H.skeleton a = (i,H.skeleton.level i) := by
    constructor
    · intro h
      apply B.keep.point_injective _ _ hlegal (Or.inl rfl)
      rw [loc, h, B.keep.keep_vertex]
    · intro h
      rw [h, B.keep.keep_vertex] at loc
      exact (congrArg Prod.fst loc).symm
  rw [vertex,hi]
  exact and_iff_right_of_imp (fun h => congrArg Prod.snd h)

private theorem addressRankMeasure_structural_singleton {D : Trial} {v k : ℕ}
    (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    (addressRankMeasure D T).real {Sum.inl i} =
      ((outgoingCount T i : ℝ)-1) * cdf D (T.level i) := by
  let w (j : Fin (v+1)) := ((outgoingCount T j : ℝ)-1) * cdf D (T.level j)
  let point : Set (AddressChoice v) := {Sum.inl i}
  have hp : MeasurableSet point := measurableSet_structural i
  have hright (j : Fin (v+1)) : ((freeRanks D.s).restrict
      {z | legalAddress T (j, freeQuantile D z)}).map
        (fun z => (Sum.inr (j, z) : AddressChoice v)) {Sum.inl i} = 0 := by
    have hm : Measurable (fun z : ℝ => (Sum.inr (j, z) : AddressChoice v)) :=
      measurable_inr.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hm hp]
    have he : (fun z : ℝ => (Sum.inr (j, z) : AddressChoice v)) ⁻¹' point = ∅ := by
      ext z
      simp [point]
    rw [he, measure_empty]
  have hleft (j : Fin (v+1)) :
      (ENNReal.ofReal (w j) • Measure.dirac (Sum.inl j : AddressChoice v)) {Sum.inl i} =
        if j = i then ENNReal.ofReal (w j) else 0 := by
    rw [Measure.smul_apply, Measure.dirac_apply' _ hp]
    by_cases h : j = i <;> simp [h, point]
  have hw : 0 ≤ w i := mul_nonneg
    (sub_nonneg.mpr (by exact_mod_cast outgoingCount_pos T i)) (Paper.parisiCDF_nonneg _ _)
  unfold Measure.real addressRankMeasure
  simp_rw [Measure.finsetSum_apply, Measure.add_apply, hright, add_zero]
  change (∑ j, (ENNReal.ofReal (w j) • Measure.dirac (Sum.inl j : AddressChoice v))
    {Sum.inl i}).toReal = w i
  simp_rw [hleft]
  simp [ENNReal.toReal_ofReal hw]

theorem taggedSameIntegral_eq_structuralAtom {D : Trial} {k : ℕ} {H : HistoryTree k}
    (hk : 0 < k) {S : AddressedSource D H} (hg : CanonicalAppendGeometry S)
    {i : Fin (H.vertices+1)} (named : OriginalNamesAt H i)
    {p : Level} (hi : H.skeleton.level i = p) (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ p)
    (F : AddressChoice H.vertices → ℝ) :
    (∫ a, cdf D (choiceAddress D H.skeleton a).2 *
      (let B := S.same a
      if atOriginalTag B.after (B.first,B.second) p then F a else 0)
      ∂addressRankMeasure D H.skeleton) =
      ((outgoingCount H.skeleton i : ℝ) - 1) * cdf D p ^ 2 * F (.inl i) := by
  let T := H.skeleton
  let ω := addressRankMeasure D T
  let value := fun a => cdf D (choiceAddress D T a).2 *
    (let B := S.same a; if atOriginalTag B.after (B.first,B.second) p then F a else 0)
  let paid := fun a => cdf D p * F a
  let P : Set (AddressChoice H.vertices) := {Sum.inl i}
  have hlegal : ∀ᵐ a ∂ω, legalChoice D T a := (addressRankMeasureLaw D H.vertices k T hk).2.1
  have ms : MeasurableSet {w : ℝ | freeQuantile D w ≠ p} :=
    (parisiFreeQuantile_measurable D.profile.val D.s) (measurableSet_singleton p).compl
  have hadr := addressRanks_ae T ms hatom
  have he : value =ᵐ[ω] P.indicator paid := by
    filter_upwards [hlegal,hadr] with a ha hanks
    have htag := same_atOriginalTag_iff hg named hi a ha
    change cdf D (choiceAddress D T a).2 *
      (if atOriginalTag (S.same a).after ((S.same a).first,(S.same a).second) p then F a else 0) =
      P.indicator paid a
    cases a with
    | inl j =>
      by_cases e : j = i
      · subst j
        have h : choiceAddress D T (.inl i) = (i,p) := Prod.ext rfl hi
        rw [ite_eq_left (htag.mpr h), h, indicator_of_mem (by simp [P])]
      · have h : choiceAddress D T (.inl j) ≠ (i,p) := fun eq => e (congrArg Prod.fst eq)
        rw [ite_eq_right (htag.not.mpr h), mul_zero, indicator_of_notMem (by simp [P,e])]
    | inr jw =>
      have h : choiceAddress D T (.inr jw) ≠ (i,p) := by
        intro eq
        have hgood := hanks jw.2 (by simp [choiceRanks])
        exact hgood (congrArg Prod.snd eq)
      rw [ite_eq_right (htag.not.mpr h), mul_zero, indicator_of_notMem (by simp [P])]
  change (∫ a, value a ∂ω) = _
  have hp : MeasurableSet P := measurableSet_structural i
  rw [integral_congr_ae he, integral_indicator hp,
    setIntegral_congr_fun hp (g := fun _ => paid (.inl i)) (by
      intro a ha
      have e : a = .inl i := ha
      rw [e]), setIntegral_const, smul_eq_mul]
  change (addressRankMeasure D T).real {Sum.inl i} * paid (.inl i) = _
  rw [addressRankMeasure_structural_singleton, hi]
  dsimp [paid]
  ring

private theorem tiedOriginalNamesAt {D : Trial} {p : Level} (A : protectedAppendsChoice D p p) :
    ∃ i : Fin (A.val.base.vertices+1),
      A.val.base.contraction.point [.advance] = (i,p) ∧
      A.val.base.skeleton.level i = p ∧ OriginalNamesAt A.val.base i := by
  let H := A.val.base
  obtain ⟨⟨_,hG⟩, ⟨M,hM,nM,rM,pM⟩, ⟨N,hN,nN,rN,pN⟩, next⟩ := A.property
  change H.original = _ at hG
  change H.nextMark = 2 at next
  have depth₀ : fieldNodeDepth H.original.tree [.advance] = some 2 := by rw [hG]; rfl
  have depth₁ : fieldNodeDepth H.original.tree ([.advance] ++ [.left,.advance]) = some 1 := by rw [hG]; rfl
  have same : H.original.level 2 = H.original.level 1 := by rw [hG]; rfl
  have hlevel : H.skeleton.level M.vertex = p := by
    have h := (H.contraction.location _ 2 depth₀).2
    rw [pM,hG] at h
    exact h
  have hMpoint : H.contraction.point [.advance] = (M.vertex,p) := pM.trans (Prod.ext rfl hlevel)
  have sameVertex : N.vertex = M.vertex := by
    have eq := Marked.prefix_sameLevel_samePoint H.contraction [.advance] [.left,.advance] depth₀ depth₁ same
    rw [show ([.advance] ++ [.left,.advance] : List FieldStep) = [.advance,.left,.advance] from rfl,pN,pM] at eq
    exact congrArg Prod.fst eq
  refine ⟨M.vertex,hMpoint,hlevel,?_⟩
  have atMark (m : HistoryMark H.vertices) (hm : m ∈ H.marks) :
      m = M ∨ m = N := by
    have hbound := H.marksBelow m hm
    have e : m.name = M.name ∨ m.name = N.name := by omega
    exact e.imp (H.marksNamed m hm M hM) (H.marksNamed m hm N hN)
  constructor
  · let f := fun m : HistoryMark H.vertices => decide (m.vertex = M.vertex)
    change ∃ m, H.marks.find? f = some m ∧ m.rank = none
    cases hfind : H.marks.find? f with
    | none =>
      have hn := List.find?_eq_none.mp hfind M hM
      simp [f] at hn
    | some m =>
      refine ⟨m,rfl,?_⟩
      rcases atMark m (List.mem_of_find?_eq_some hfind) with rfl | rfl
      · exact rM
      · exact rN
  · intro m hm _
    rcases atMark m hm with rfl | rfl
    · rfl
    · exact sameVertex

def restrictedSecondMomentWithoutSame {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (a b : Fin k) (p : Level) (u : A.FirstChoice) : ℝ :=
  oldAndCurrentIntegral (D := D) (u.apply A.first).after (fun v =>
    match v with
    | .same _ => 0
    | _ =>
      let X := A.summand u v
      if atOriginalTag X.history X.second p then scalarPairMoment D X a b {0,1,2} else 0)

theorem restrictedTiedSecondMoment_eq_updatedSameAtom {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (a b : Fin 4) (u : A.val.FirstChoice)
    (hu : currentMoveLegal (D := D) A.val.base u)
    (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ p) :
    let U := u.apply A.val.first
    let i := U.keep.vertex (A.val.base.contraction.point [.advance]).1
    restrictedSecondMoment A.val a b p u =
      restrictedSecondMomentWithoutSame A.val a b p u +
      ((outgoingCount U.after.skeleton i : ℝ) - 1) * cdf D p ^ 2 *
        scalarPairMoment D (A.val.summand u (.same (.inl i))) a b {0,1,2} := by
  intro U i
  obtain ⟨j,hj,hlevel,named⟩ := tiedOriginalNamesAt A
  have e : (A.val.base.contraction.point [.advance]).1 = j := congrArg Prod.fst hj
  obtain ⟨_, hm, hdrawn⟩ := legalMoveAppendMarks A.val.firstGeometry u hu
  have named' : OriginalNamesAt U.after i :=
    (show i = U.keep.vertex j from congrArg U.keep.vertex e).symm ▸ named.keep U hm hdrawn
  have hi : U.after.skeleton.level i = p := by
    have h := U.keep.same_time (j,A.val.base.skeleton.level j) (Or.inl rfl)
    rw [U.keep.keep_vertex, hlevel] at h
    exact (congrArg (fun k => U.after.skeleton.level (U.keep.vertex k)) e).trans h
  have hsum := taggedSameIntegral_eq_structuralAtom (Nat.zero_lt_of_lt U.first.isLt)
    (A.val.secondGeometry u) named' hi hatom
    (fun c => scalarPairMoment D (A.val.summand u (.same c)) a b {0,1,2})
  unfold restrictedSecondMoment restrictedSecondMomentWithoutSame oldAndCurrentIntegral
  dsimp only
  rw [show (∫ c, cdf D (choiceAddress D U.after.skeleton c).2 *
      (if atOriginalTag (A.val.summand u (.same c)).history (A.val.summand u (.same c)).second p then
        scalarPairMoment D (A.val.summand u (.same c)) a b {0,1,2} else 0)
      ∂addressRankMeasure D U.after.skeleton) = _ from hsum]
  simp only [mul_zero, integral_zero, add_zero, add_assoc]
  rfl

theorem restrictedTiedMoment_eq_updatedSameAtom {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (a b : Fin 4)
    (hatom : ∀ z : Level, ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ z) :
    restrictedScalarJointMoment D A.val a b p p =
      oldAndCurrentIntegral (D := D) A.val.base (fun u =>
        let U := u.apply A.val.first
        let i := U.keep.vertex (A.val.base.contraction.point [.advance]).1
        if atOriginalTag U.after (U.first,U.second) p then
          restrictedSecondMomentWithoutSame A.val a b p u +
            ((outgoingCount U.after.skeleton i : ℝ) - 1) * cdf D p ^ 2 *
              scalarPairMoment D (A.val.summand u (.same (.inl i))) a b {0,1,2}
        else 0) := by
  rw [restrictedMoment_firstTag A.val a b p p hatom]
  apply oldAndCurrentIntegral_congr _ (by decide)
  intro u hu
  dsimp only
  rw [restrictedTiedSecondMoment_eq_updatedSameAtom A a b u hu (hatom p)]

end SKUpper.Route
