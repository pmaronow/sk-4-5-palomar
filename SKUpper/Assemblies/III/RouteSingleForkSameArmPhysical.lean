module
public import SKUpper.Assemblies.III.RouteSingleForkPhysicalState
import all SKUpper.Assemblies.III.RouteSingleForkPhysicalState
public import SKUpper.MarkedAdapters.FixedObservedPruningV3
public import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
public import SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3
public import SKUpper.Assemblies.III.RouteSingleForkRankVariation
public import SKUpper.Statements.III.SingleForkPrimitiveV2
import SKUpper.Joint.ContractedMeets
import Batteries.Tactic.OpenPrivate
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main

public section
noncomputable section

open FourPapersCommon QuantitativePaper Set MeasureTheory ProbabilityTheory FiniteTerminalGenealogy
open scoped Classical ENNReal

namespace SKUpper.RouteSingleForkSameArmPhysical

open SKUpper.Marked SKUpper.RouteSingleForkPhysicalState
open private observe observe_apply observe_rawLaw from SKUpper.Assemblies.III.RouteSingleForkPhysicalState
open private forkMark_singleton from SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main

private theorem source_terminal_legal {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin k) :
    legalAddress T (T.terminal i, 1) := Or.inl (T.ends i).symm

private theorem keep_terminal_point {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (i : Fin k) :
    B.keep.point (H.skeleton.terminal i,1) = (B.after.skeleton.terminal (B.keep.spin i),1) := by
  simpa only [H.skeleton.ends, B.keep.terminals, B.after.skeleton.ends] using
    B.keep.keep_vertex (H.skeleton.terminal i)

private theorem keeps_pairMeet {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (i j : Fin k) :
    pairMeet B.after.original (B.keep.spin i,B.keep.spin j) = pairMeet H.original (i,j) := by
  rw [pairMeet, pairMeet, SKUpper.sameOriginalTerminal_of_contraction _ _ _ _ ⟨B.after.contraction⟩,
    SKUpper.sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩]
  simpa only [keep_terminal_point] using
    B.keep.ancestry _ _ (source_terminal_legal H.skeleton i) (source_terminal_legal H.skeleton j)

private theorem terminal_ancestry_false {v k : ℕ} (T : MarkedSkeleton v k)
    {i j : Fin (v+1)} (hi : T.level i = 1) (hij : i ≠ j) :
    ¬ onAncestry T i j := by
  intro h
  have ht := anc_lt T h hij
  rw [hi] at ht
  exact ht.not_ge (T.level j).property.2

private theorem terminal_fresh_addressMeet {v k : ℕ} (T : MarkedSkeleton v k)
    {a t p : Fin (v+1)} (ha : T.level a = 1) (ht : T.level t = 1) (hat : a ≠ t)
    (hparent : T.parent t = p) (hp : T.level p < 1) :
    addressMeet T (a,1) (t,1) = addressMeet T (a,1) (p,T.level p) := by
  have hap : a ≠ p := fun h => hp.ne (h ▸ ha)
  have hta := terminal_ancestry_false T ht hat.symm
  have hpt : onAncestry T p t := hparent ▸ anc_parent T t
  let levels (j : Fin (v+1)) : Set ℝ :=
    {r | ∃ i, onAncestry T i a ∧ onAncestry T i j ∧ r = (T.level i : ℝ)}
  have hlevels : levels t = levels p := by
    ext r
    constructor
    · rintro ⟨i, hi, hit, rfl⟩
      have hin : i ≠ t := fun h => hta (h ▸ hi)
      exact ⟨i, hi, hparent ▸ (anc_step T hit).resolve_left hin, rfl⟩
    · rintro ⟨i, hi, hip, rfl⟩
      exact ⟨i, hi, anc_trans T hip hpt, rfl⟩
  simp only [addressMeet, hat, terminal_ancestry_false T ha hat, hta, hap,
    terminal_ancestry_false T ha hap, ite_false]
  change projIcc 0 1 _ (sSup (levels t)) =
    if onAncestry T p a then T.level p else projIcc 0 1 _ (sSup (levels p))
  rw [hlevels]
  split_ifs with hpa
  · have hmem : (T.level p : ℝ) ∈ levels p := ⟨p,hpa,anc_refl T p,rfl⟩
    have hUpper : ∀ r ∈ levels p, r ≤ (T.level p : ℝ) := by
      rintro r ⟨i, _, hip, rfl⟩
      exact anc_levels T hip
    rw [le_antisymm (csSup_le ⟨_,hmem⟩ hUpper) (le_csSup ⟨_,hUpper⟩ hmem),
      projIcc_of_mem _ (T.level p).property]
  · rfl

private theorem oldFresh_meet {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) {address : TreeAddress H.vertices} {p : Fin (B.after.vertices+1)}
    (hAddress : legalAddress H.skeleton address) (hLocated : Located B address p)
    (hFresh : FreshExit B p B.second) (hTop : address.2 < 1) (i : Fin k) :
    pairMeet B.after.original (B.keep.spin i,B.second) =
      addressMeet H.skeleton (H.skeleton.terminal i,1) address := by
  let T := B.after.skeleton
  have hLevel : T.level p = address.2 :=
    (congrArg Prod.snd hLocated).symm.trans (B.keep.same_time _ hAddress)
  have hP : T.level p < 1 := hLevel ▸ hTop
  have hExit := hFresh.2
  change (if T.level p = 1 then _ else _) at hExit
  rw [ite_eq_right hP.ne] at hExit
  have hNe : T.terminal (B.keep.spin i) ≠ T.terminal B.second := by
    intro h
    apply hExit.2.2 (H.skeleton.terminal i,1) (source_terminal_legal H.skeleton i)
    change B.keep.point (H.skeleton.terminal i,1) = (T.terminal B.second,T.level (T.terminal B.second))
    rw [keep_terminal_point, h, T.ends]
  rw [pairMeet, SKUpper.sameOriginalTerminal_of_contraction _ _ _ _ ⟨B.after.contraction⟩,
    terminal_fresh_addressMeet T (T.ends _) (T.ends _) hNe hExit.2.1 hP,
    ← hLocated, ← keep_terminal_point]
  exact B.keep.ancestry _ _ (source_terminal_legal H.skeleton i) hAddress

private theorem truncated_terminal_same {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin k) (z : Level) :
    addressMeet T (T.terminal i,1) (T.terminal i,z) = z := by
  simp [addressMeet]
  exact z.property.2

private theorem truncated_terminal_other {k : ℕ} (H : HistoryTree k)
    (i j : Fin k) (z : Level) (hMeet : pairMeet H.original (i,j) < 1) :
    addressMeet H.skeleton (H.skeleton.terminal i,1) (H.skeleton.terminal j,z) =
      pairMeet H.original (i,j) := by
  let T := H.skeleton
  rw [pairMeet, SKUpper.sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩]
  have hNe : T.terminal i ≠ T.terminal j := by
    intro h
    have ht : pairMeet H.original (i,j) = 1 := by
      rw [pairMeet, SKUpper.sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩]
      simp [addressMeet, T, h]
    exact hMeet.ne ht
  change addressMeet T (T.terminal i,1) (T.terminal j,z) =
    addressMeet T (T.terminal i,1) (T.terminal j,1)
  simp only [addressMeet, hNe, terminal_ancestry_false T (T.ends _) hNe,
    terminal_ancestry_false T (T.ends _) hNe.symm, ite_false]

private theorem strictBase_level_cases {D : Trial} {q : Level} (A : singleForkAppendsChoice D q)
    (i : Fin (A.val.base.vertices+1)) :
    A.val.base.skeleton.level i = 0 ∨ A.val.base.skeleton.level i = q ∨
      A.val.base.skeleton.level i = 1 := by
  obtain ⟨_, hG⟩ := A.property.1
  obtain ⟨path,j,hPath,hLoc⟩ := A.val.base.contraction.onto i
  have hLevel := (A.val.base.contraction.location path j hPath).2
  rw [hLoc, hG] at hLevel
  change A.val.base.skeleton.level i = singleForkSchedule q j at hLevel
  match j with
  | 0 => exact Or.inr (Or.inr hLevel)
  | 1 => exact Or.inr (Or.inl hLevel)
  | _ + 2 => exact Or.inl hLevel

private theorem keeps_level {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (i : Fin (H.vertices+1)) : B.after.skeleton.level (B.keep.vertex i) = H.skeleton.level i :=
  (congrArg Prod.snd (B.keep.keep_vertex i)).symm.trans (B.keep.same_time _ (Or.inl rfl))

private theorem located_level {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {b : TreeAddress H.vertices} {p : Fin (B.after.vertices+1)}
    (hb : legalAddress H.skeleton b) (hLoc : Located B b p) :
    B.after.skeleton.level p = b.2 :=
  (congrArg Prod.snd hLoc).symm.trans (B.keep.same_time _ hb)

private theorem oldFresh_vertex_cases {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {b : TreeAddress H.vertices} {p : Fin (B.after.vertices+1)}
    (hLoc : Located B b p) (hG : OnlyAppendVertices B [b] [B.after.skeleton.terminal B.second])
    (i : Fin (B.after.vertices+1)) :
    (∃ j, i = B.keep.vertex j) ∨ i = p ∨ B.after.skeleton.level i = 1 := by
  rcases hG i with ⟨j,h⟩ | ⟨a,ha,hloc'⟩ | hi
  · exact Or.inl ⟨j,h.symm⟩
  · rcases List.mem_singleton.mp ha with rfl
    exact Or.inr (Or.inl (congrArg Prod.fst (hloc'.symm.trans hLoc)))
  · rcases List.mem_singleton.mp hi with rfl
    exact Or.inr (Or.inr (B.after.skeleton.ends _))

private theorem terminal_parent_lt_one {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin k) :
    T.level (T.parent (T.terminal i)) < 1 := by
  have hNe : T.terminal i ≠ 0 := by
    intro h
    have he := T.ends i
    rw [h,T.rootLevel] at he
    exact (by norm_num : (0 : ℝ) ≠ 1) (congrArg Subtype.val he)
  exact T.ends i ▸ (T.parentEarlier (T.terminal i) hNe).2

private theorem address_owner_eq_of_contact {v k : ℕ} (T : MarkedSkeleton v k)
    (a : TreeAddress v) (b : Fin (v + 1)) {z : Level}
    (hb : T.level b = 1) (ha : legalAddress T a) (ht : a.2 = z)
    (hMeet : addressMeet T (b,1) a = z)
    (hl : ∀ i, T.level i < 1 → T.level i < z) :
    a.1 = b := by
  have ha_top : T.level a.1 = 1 := by
    have hle : z ≤ T.level a.1 := ht ▸ ha.elim Eq.le (fun h => h.2.le)
    have htop : T.level a.1 ≤ (1 : Level) := (T.level a.1).property.2
    exact htop.eq_or_lt.resolve_right fun h => (hl _ h).not_ge hle
  by_contra h
  have hne : a.1 ≠ b := h
  let levels : Set ℝ := {r | ∃ i, onAncestry T i b ∧ onAncestry T i a.1 ∧ r = (T.level i : ℝ)}
  have hRoot : (T.level 0 : ℝ) ∈ levels := ⟨0,anc_root T b,anc_root T a.1,rfl⟩
  have hbound : ∀ r ∈ levels, r < (z : ℝ) := by
    rintro r ⟨i, hib, hia, rfl⟩
    apply hl
    have htop : T.level i ≤ (1 : Level) := (T.level i).property.2
    rcases htop.eq_or_lt with hi | hi
    · have h₁ : i = b := by
        by_contra h
        exact terminal_ancestry_false T hi h hib
      have h₂ : i = a.1 := by
        by_contra h
        exact terminal_ancestry_false T hi h hia
      exact (hne (h₂.symm.trans h₁)).elim
    · exact hi
  have hlt : sSup levels < (z : ℝ) := by
    have hfinite : levels.Finite := by
      apply (Set.finite_range (fun i => (T.level i : ℝ))).subset
      rintro r ⟨i, _, _, rfl⟩
      exact ⟨i, rfl⟩
    exact hbound _ ((show levels.Nonempty from ⟨_,hRoot⟩).csSup_mem hfinite)
  have hLower : 0 ≤ sSup levels :=
    (T.level 0).property.1.trans (le_csSup ⟨1, by
      rintro r ⟨i, _, _, rfl⟩
      exact (T.level i).property.2⟩ hRoot)
  have hValue : (addressMeet T (b,1) a : ℝ) = sSup levels := by
    simp only [addressMeet, hne.symm, terminal_ancestry_false T hb hne.symm,
      terminal_ancestry_false T ha_top hne, ite_false]
    change (projIcc 0 1 _ (sSup levels) : ℝ) = _
    rw [projIcc_of_mem _ ⟨hLower,hlt.le.trans z.property.2⟩]
  exact hlt.ne (hValue.symm.trans (congrArg Subtype.val hMeet))

@[expose] def first {D : Trial} (A : ConnectedAppends D 2) (r₁ : ℝ) : A.FirstChoice :=
  .oldFresh 0 (.inr (A.base.skeleton.terminal 0,r₁))

@[expose] def second {D : Trial} (A : ConnectedAppends D 2) (r₁ r₂ : ℝ) :
    A.SecondChoice (first A r₁) :=
  let U := (first A r₁).apply A.first
  .oldFresh (U.keep.spin 0)
    (.inr ((U.keep.point (A.base.skeleton.terminal 0,freeQuantile D r₂)).1,r₂))

@[expose] def retainedSpins {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) : Fin 3 → Fin X.arity :=
  ![X.first.1,X.first.2,X.second.2]

structure SameArmRoles {H : HistoryTree 2} (X : ConnectedSummand H) (z₁ z₂ : Level) : Prop where
  shared : X.second.1 = X.first.1
  inj : Function.Injective (retainedSpins X)
  firstMeet : pairMeet X.history.original X.first = z₁
  secondMeet : pairMeet X.history.original X.second = z₂
  freshMeet : pairMeet X.history.original (X.first.2, X.second.2) = z₁

private theorem distinct_testedOrigins {k : ℕ} (H : HistoryTree k)
    (ab₁ ab₂ : Fin k × Fin k) (a b c : Fin (H.vertices+1)) (r₁ r₂ : ℝ)
    (marks : H.marks = [⟨0,none,a⟩,⟨1,some r₁,b⟩,⟨3,some r₂,c⟩])
    (test₁ : H.testedVertex ab₁ = b) (test₂ : H.testedVertex ab₂ = c)
    (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) :
    H.testedOrigin ab₁ = .drawn 1 r₁ ∧ H.testedOrigin ab₂ = .drawn 3 r₂ := by
  constructor
  · simp [HistoryTree.testedOrigin, test₁, marks, List.find?, nab]
  · simp [HistoryTree.testedOrigin, test₂, marks, List.find?, nac, nbc]

private theorem canonicalFacts {D : Trial} {q : Level} (A : singleForkAppendsChoice D q)
    (r₁ r₂ : ℝ) (hr₁ : r₁ ∈ Ioo 0 (1-D.s)) (hr₂ : r₂ ∈ Ioo 0 (1-D.s))
    (h₁ : q < freeQuantile D r₁) (h₁₂ : freeQuantile D r₁ < freeQuantile D r₂)
    (h₂ : freeQuantile D r₂ < 1) :
    let u := first A.val r₁
    let v := second A.val r₁ r₂
    let U := u.apply A.val.first
    let X := A.val.summand u v
    X.first.1 = X.original 0 ∧
      legalMove D A.val.base.skeleton u ∧ legalMove D U.after.skeleton v ∧
      u.coefficient D A.val.base.skeleton * v.coefficient D U.after.skeleton = 4 ∧
      SameArmRoles (X := X) (freeQuantile D r₁) (freeQuantile D r₂) ∧
      (X.history.testedOrigin X.first = .drawn 1 r₁ ∧ X.history.testedOrigin X.second = .drawn 3 r₂) ∧
      ∀ i : Fin 3, pairMeet X.history.original (X.original 1,retainedSpins X i) = q := by
  intro u v U X
  let H := A.val.base
  let V := v.apply (A.val.second u)
  let z₁ := freeQuantile D r₁
  let z₂ := freeQuantile D r₂
  have hz₁ : z₁ < 1 := h₁₂.trans h₂
  have hq₂ : q < z₂ := h₁.trans h₁₂
  let p₁ : TreeAddress H.vertices := (H.skeleton.terminal 0,z₁)
  let p₂ : TreeAddress H.vertices := (H.skeleton.terminal 0,z₂)
  have baseBound (i : Fin (H.vertices+1)) (hi : H.skeleton.level i < 1) :
      H.skeleton.level i ≤ q := by
    rcases strictBase_level_cases A i with h | h | h
    · exact h.symm ▸ q.property.1
    · exact h.le
    · exact (hi.ne h).elim
  have hParent := baseBound _ (terminal_parent_lt_one H.skeleton 0)
  have hp₁ : legalAddress H.skeleton p₁ :=
    Or.inr ⟨hParent.trans_lt h₁, by simpa only [p₁,H.skeleton.ends] using hz₁⟩
  have hp₂ : legalAddress H.skeleton p₂ :=
    Or.inr ⟨hParent.trans_lt hq₂, by simpa only [p₂,H.skeleton.ends] using h₂⟩
  have hu : legalChoice D H.skeleton (.inr (H.skeleton.terminal 0,r₁)) := ⟨hr₁,hp₁⟩
  obtain ⟨a, hLoc₁, hOld₁, hNew₁, hOnly, hMarks₁⟩ := A.val.firstGeometry.2.1 0 _ hu
  change Located U p₁ a at hLoc₁
  change U.first = U.keep.spin 0 at hOld₁
  change FreshExit U a U.second at hNew₁
  change OnlyAppendVertices U [p₁] [U.after.skeleton.terminal U.second] at hOnly
  have hLevel₁ := located_level U hp₁ hLoc₁
  let P := U.keep.point p₂
  have hP : legalAddress U.after.skeleton P := U.keep.legality p₂ hp₂
  have hTime : P.2 = z₂ := U.keep.same_time p₂ hp₂
  have hChoice : choiceAddress D U.after.skeleton (.inr (P.1,r₂)) = P :=
    Prod.ext rfl hTime.symm
  have hv : legalChoice D U.after.skeleton (.inr (P.1,r₂)) := ⟨hr₂,hChoice.symm ▸ hP⟩
  obtain ⟨b, hLoc₂, hOld₂, hNew₂, hOnly₂, hMarks₂⟩ :=
    (A.val.secondGeometry u).2.1 (U.keep.spin 0) _ hv
  change Located V (choiceAddress D U.after.skeleton (.inr (P.1,r₂))) b at hLoc₂
  rw [hChoice] at hLoc₂
  change V.first = V.keep.spin (U.keep.spin 0) at hOld₂
  change FreshExit V b V.second at hNew₂
  change OnlyAppendVertices V [choiceAddress D U.after.skeleton (.inr (P.1,r₂))]
    [V.after.skeleton.terminal V.second] at hOnly₂
  rw [hChoice] at hOnly₂
  have hLevel₂ : V.after.skeleton.level b = z₂ := (located_level V hP hLoc₂).trans hTime
  have hBelow (i : Fin (U.after.vertices+1)) (hi : U.after.skeleton.level i < 1) :
      U.after.skeleton.level i < z₂ := by
    rcases oldFresh_vertex_cases U hLoc₁ hOnly i with ⟨j,rfl⟩ | rfl | ht
    · rw [keeps_level]
      exact (baseBound _ (by simpa only [keeps_level] using hi)).trans_lt hq₂
    · exact hLevel₁ ▸ h₁₂
    · exact (hi.ne ht).elim
  have hPMeet : addressMeet U.after.skeleton (U.after.skeleton.terminal (U.keep.spin 0),1) P = z₂ := by
    rw [← keep_terminal_point U 0, U.keep.ancestry _ _ (source_terminal_legal H.skeleton 0) hp₂]
    exact truncated_terminal_same H.skeleton 0 z₂
  have hOwner : P = (U.after.skeleton.terminal (U.keep.spin 0),z₂) :=
    Prod.ext (address_owner_eq_of_contact U.after.skeleton P _
      (U.after.skeleton.ends _) hP hTime hPMeet hBelow) hTime
  have hMeet₁ : pairMeet U.after.original (U.keep.spin 0,U.second) = z₁ :=
    (oldFresh_meet U hp₁ hLoc₁ hNew₁ hz₁ 0).trans (truncated_terminal_same H.skeleton 0 z₁)
  have hMeet₁rev : pairMeet U.after.original (U.second,U.keep.spin 0) = z₁ :=
    (Marked.meetLevel_commV3 _ _ _ _).trans hMeet₁
  have hMeet₂ : pairMeet V.after.original (V.keep.spin (U.keep.spin 0),V.second) = z₂ :=
    (oldFresh_meet V hP hLoc₂ hNew₂ (hTime.symm ▸ h₂) _).trans hPMeet
  have hMeetF : pairMeet V.after.original (V.keep.spin U.second,V.second) = z₁ := by
    rw [oldFresh_meet V hP hLoc₂ hNew₂ (hTime.symm ▸ h₂), hOwner,
      truncated_terminal_other U.after U.second (U.keep.spin 0) z₂ (hMeet₁rev.symm ▸ hz₁),
      hMeet₁rev]
  have hFirst : X.first = (V.keep.spin (U.keep.spin 0), V.keep.spin U.second) := by
    change (V.keep.spin U.first,V.keep.spin U.second) = _
    rw [hOld₁]
  have hSecond : X.second = (V.keep.spin (U.keep.spin 0), V.second) := by
    change (V.first,V.second) = _
    rw [hOld₂]
  have hNewRest : ∀ i, V.keep.spin i ≠ V.second := hNew₂.1
  have hOldFresh : V.keep.spin (U.keep.spin 0) ≠ V.keep.spin U.second :=
    fun h => hNew₁.1 0 (V.keep.spin_injective h)
  have hTest₁ : pairMeet X.history.original X.first = z₁ := by
    rw [hFirst]
    exact (keeps_pairMeet V (U.keep.spin 0) U.second).trans hMeet₁
  have hTest₂ : pairMeet X.history.original X.second = z₂ := hSecond.symm ▸ hMeet₂
  refine ⟨congrArg Prod.fst hFirst, hu, hv, ?_,
    ⟨(congrArg Prod.fst hSecond).trans (congrArg Prod.fst hFirst).symm,
      ?_, hTest₁, hTest₂, ?_⟩, ?_, ?_⟩
  · change (-2 * addressCoefficient D H.skeleton (.inr (H.skeleton.terminal 0,r₁))) *
      (-2 * addressCoefficient D U.after.skeleton (.inr (P.1,r₂))) = _
    norm_num [addressCoefficient,hu,hv]
  · unfold retainedSpins
    rw [hFirst,hSecond]
    intro i j he
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> try rfl
    all_goals first
      | exact (hOldFresh he).elim
      | exact (hOldFresh he.symm).elim
      | exact (hNewRest _ he).elim
      | exact (hNewRest _ he.symm).elim
  · rw [hFirst,hSecond]
    exact hMeetF
  · have uniqU (i : Fin (U.after.vertices+1)) (hi : U.after.skeleton.level i = z₁) : i = a := by
      rcases oldFresh_vertex_cases U hLoc₁ hOnly i with ⟨j,rfl⟩ | eq | ht
      · rw [keeps_level] at hi
        have hb := baseBound j (hi.symm ▸ hz₁)
        rw [hi] at hb
        exact (h₁.not_ge hb).elim
      · exact eq
      · exact (hz₁.ne (hi.symm.trans ht)).elim
    have uniq₁ (i : Fin (V.after.vertices+1)) (hi : V.after.skeleton.level i = z₁) :
        i = V.keep.vertex a := by
      rcases oldFresh_vertex_cases V hLoc₂ hOnly₂ i with ⟨j,rfl⟩ | rfl | ht
      · rw [keeps_level] at hi
        rw [uniqU j hi]
      · exact (h₁₂.ne (hi.symm.trans hLevel₂)).elim
      · exact (hz₁.ne (hi.symm.trans ht)).elim
    have uniq₂ (i : Fin (V.after.vertices+1)) (hi : V.after.skeleton.level i = z₂) : i = b := by
      rcases oldFresh_vertex_cases V hLoc₂ hOnly₂ i with ⟨j,rfl⟩ | eq | ht
      · rw [keeps_level] at hi
        exact (hBelow j (hi.symm ▸ h₂)).ne hi |>.elim
      · exact eq
      · exact (h₂.ne (hi.symm.trans ht)).elim
    have vertex₁ : X.history.testedVertex X.first = V.keep.vertex a :=
      uniq₁ _ ((testedVertex_level X.history X.first).trans hTest₁)
    have vertex₂ : X.history.testedVertex X.second = b :=
      uniq₂ _ ((testedVertex_level X.history X.second).trans hTest₂)
    obtain ⟨o, hSeed, _⟩ := forkMark_singleton A.property.2.1 A.property.2.2
    change AppendMarks U [⟨H.nextMark,some r₁,a⟩] at hMarks₁
    change AppendMarks V [⟨U.after.nextMark,some r₂,b⟩] at hMarks₂
    have nextU : U.after.nextMark = 3 := by rw [hMarks₁.1, A.property.2.2]
    have marksU : U.after.marks = [⟨0,none,U.keep.vertex o⟩,⟨1,some r₁,a⟩] := by
      rw [hMarks₁.2,hSeed,A.property.2.2]
      rfl
    have marksV : V.after.marks =
        [⟨0,none,V.keep.vertex (U.keep.vertex o)⟩,⟨1,some r₁,V.keep.vertex a⟩,⟨3,some r₂,b⟩] := by
      rw [hMarks₂.2,marksU,nextU]
      rfl
    have hLevel₁' : V.after.skeleton.level (V.keep.vertex a) = z₁ :=
      (keeps_level V a).trans hLevel₁
    have hLevelOld : V.after.skeleton.level (V.keep.vertex (U.keep.vertex o)) = H.skeleton.level o :=
      (keeps_level V _).trans (keeps_level U _)
    have hNe₁ : V.keep.vertex (U.keep.vertex o) ≠ V.keep.vertex a := by
      intro h
      have he := hLevelOld.symm.trans ((congrArg V.after.skeleton.level h).trans hLevel₁')
      have hb := baseBound o (he.symm ▸ hz₁)
      rw [he] at hb
      exact h₁.not_ge hb
    have hNe₂ : V.keep.vertex (U.keep.vertex o) ≠ b := by
      intro h
      have he := hLevelOld.symm.trans ((congrArg V.after.skeleton.level h).trans hLevel₂)
      have hb := baseBound o (he.symm ▸ h₂)
      rw [he] at hb
      exact hq₂.not_ge hb
    have hNe₁₂ : V.keep.vertex a ≠ b := fun h =>
      h₁₂.ne (hLevel₁'.symm.trans ((congrArg V.after.skeleton.level h).trans hLevel₂))
    exact distinct_testedOrigins X.history X.first X.second
      _ _ _ r₁ r₂ marksV vertex₁ vertex₂ hNe₁ hNe₂ hNe₁₂

  · have hSeed : pairMeet H.original (1,0) = q := by
      obtain ⟨_,hOrig⟩ := A.property.1
      rw [hOrig]
      rfl
    have hq : q < 1 := h₁.trans hz₁
    have hU₀ : pairMeet U.after.original (U.keep.spin 1, U.keep.spin 0) = q :=
      (keeps_pairMeet U 1 0).trans hSeed
    have hU₁ : pairMeet U.after.original (U.keep.spin 1,U.second) = q :=
      (oldFresh_meet U hp₁ hLoc₁ hNew₁ hz₁ 1).trans
        ((truncated_terminal_other H 1 0 z₁ (hSeed.symm ▸ hq)).trans hSeed)
    have hV₂ : pairMeet V.after.original (V.keep.spin (U.keep.spin 1),V.second) = q := by
      rw [oldFresh_meet V hP hLoc₂ hNew₂ (hTime.symm ▸ h₂), hOwner,
        truncated_terminal_other U.after (U.keep.spin 1) (U.keep.spin 0) z₂ (hU₀.symm ▸ hq), hU₀]
    have old₁ : X.original 1 = V.keep.spin (U.keep.spin 1) := rfl
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rw [old₁]
    unfold retainedSpins
    rw [hFirst,hSecond]
    rcases hi with rfl | rfl | rfl
    · exact (keeps_pairMeet V (U.keep.spin 1) (U.keep.spin 0)).trans hU₀
    · exact (keeps_pairMeet V (U.keep.spin 1) U.second).trans hU₁
    · exact hV₂

theorem canonicalRoles {D : Trial} {q : Level} (A : singleForkAppendsChoice D q)
    (r₁ r₂ : ℝ) (hr₁ : r₁ ∈ Ioo 0 (1-D.s)) (hr₂ : r₂ ∈ Ioo 0 (1-D.s))
    (h₁ : q < freeQuantile D r₁) (h₁₂ : freeQuantile D r₁ < freeQuantile D r₂)
    (h₂ : freeQuantile D r₂ < 1) :
    let u := first A.val r₁
    let v := second A.val r₁ r₂
    let U := u.apply A.val.first
    let X := A.val.summand u v
    X.first.1 = X.original 0 ∧
      legalMove D A.val.base.skeleton u ∧ legalMove D U.after.skeleton v ∧
      u.coefficient D A.val.base.skeleton * v.coefficient D U.after.skeleton = 4 ∧
      SameArmRoles (X := X) (freeQuantile D r₁) (freeQuantile D r₂) ∧
      X.history.testedOrigin X.first = .drawn 1 r₁ ∧ X.history.testedOrigin X.second = .drawn 3 r₂ := by
  obtain ⟨old,hu,hv,coeff,roles,names,_⟩ := canonicalFacts A r₁ r₂ hr₁ hr₂ h₁ h₁₂ h₂
  exact ⟨old,hu,hv,coeff,roles,names⟩

theorem canonicalCrossMeets {D : Trial} {q : Level} (A : singleForkAppendsChoice D q)
    (r₁ r₂ : ℝ) (hr₁ : r₁ ∈ Ioo 0 (1-D.s)) (hr₂ : r₂ ∈ Ioo 0 (1-D.s))
    (h₁ : q < freeQuantile D r₁) (h₁₂ : freeQuantile D r₁ < freeQuantile D r₂)
    (h₂ : freeQuantile D r₂ < 1) :
    let X := A.val.summand (first A.val r₁) (second A.val r₁ r₂)
    ∀ i : Fin 3, pairMeet X.history.original (X.original 1,retainedSpins X i) = q :=
  (canonicalFacts A r₁ r₂ hr₁ hr₂ h₁ h₁₂ h₂).2.2.2.2.2.2

private def nearTip : FiniteTerminalGenealogy 2 := .advance (.advance .leaf)

private def continuingTip : FiniteTerminalGenealogy 2 :=
  .advance (.fork (.advance .leaf) (.advance .leaf))

private def retainedTree : FiniteTerminalGenealogy 3 :=
  .advance (.fork nearTip continuingTip)

private def retainedSchedule (z₁ z₂ : Level) : ℕ → Level
  | 0 => 1
  | 1 => z₂
  | 2 => z₁
  | _ + 3 => 0

private theorem retainedSchedule_antitone {z₁ z₂ : Level} (hz : z₁ ≤ z₂) :
    Antitone (retainedSchedule z₁ z₂) := by
  apply antitone_nat_of_succ_le
  intro n
  match n with
  | 0 => exact z₂.property.2
  | 1 => exact hz
  | 2 => exact z₁.property.1
  | _ + 3 => exact le_rfl

private def retainedLabels : Fin 3 ≃ SpinAddress retainedTree where
  toFun i := if i = 0 then .inr (.inl ()) else if i = 1 then .inl () else .inr (.inr ())
  invFun
    | .inr (.inl _) => 0
    | .inl _ => 1
    | .inr (.inr _) => 2
  left_inv i := by fin_cases i <;> decide
  right_inv a := by rcases a with u | (u | u) <;> cases u <;> rfl

def retainedOriginal (z₁ z₂ : Level) (hz : z₁ ≤ z₂) : OriginalTree 3 :=
  ⟨3,retainedTree,retainedSchedule z₁ z₂,⟨retainedSchedule_antitone hz,rfl,rfl⟩,retainedLabels⟩

private theorem retainedOriginal_meets (z₁ z₂ : Level) (hz : z₁ ≤ z₂) (i j : Fin 3) :
    pairMeet (retainedOriginal z₁ z₂ hz) (i,j) =
      if i = j then 1 else if i = 1 ∨ j = 1 then z₁ else z₂ := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> rfl

private theorem selected_meets {H : HistoryTree 2} {X : ConnectedSummand H}
    {z₁ z₂ : Level} (hz : z₁ ≤ z₂) (h : SameArmRoles X z₁ z₂) (i j : Fin 3) :
    pairMeet X.history.original (retainedSpins X i,retainedSpins X j) =
      pairMeet (retainedOriginal z₁ z₂ hz) (i,j) := by
  have hdiag (i : Fin X.arity) : pairMeet X.history.original (i,i) = 1 := by
    rw [pairMeet, meetLevel, observationCommonLevel_self,
      X.history.original.schedule.2.1]
  have symm (i j : Fin X.arity) :
      pairMeet X.history.original (i,j) = pairMeet X.history.original (j,i) :=
    Marked.meetLevel_commV3 _ _ _ _
  have h₀₂ : pairMeet X.history.original (X.first.1,X.second.2) = z₂ := by
    rw [← h.shared]
    exact h.secondMeet
  rw [retainedOriginal_meets]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  all_goals first
    | exact hdiag _
    | exact h.firstMeet
    | exact h₀₂
    | exact h.freshMeet
    | exact (symm _ _).trans h.firstMeet
    | exact (symm _ _).trans h₀₂
    | exact (symm _ _).trans h.freshMeet

private theorem spinLaw_eq_emptyObserved (D : Trial) {k : ℕ} (G : OriginalTree k) :
    physicalSpinsLaw D G =
      (observedTreeLaw (physicalRow D) G (Fin.elim0 : Fin 0 → Fin k)
        (Fin.elim0 : Fin 0 → Level)).map (fun y => y.2.1) := by
  unfold observedTreeLaw physicalSpinsLaw
  let read : RawSample D.N G.tree → ObservedTreeSample D.N k 0 := fun y =>
    (y.1, fun i => spinAt (G.labels i) y.2, fun j : Fin 0 => fieldAlong (physicalRow D) G.level G.tree
      (G.labels j.elim0) 0 y.2 j.elim0)
  have hRead : Measurable read :=
    measurable_fst.prodMk ((Measurable.of_eval fun i =>
      (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd).prodMk
        (Measurable.of_eval fun j => j.elim0))
  change _ = ((rawLaw (physicalRow D) G.level G.tree).map read).map (fun y => y.2.1)
  rw [Measure.map_map measurable_snd.fst hRead]
  rfl

private theorem spinLaw_map_prune {D : Trial} {k l : ℕ} (G : OriginalTree k)
    (select : Fin l → Fin k) (hinj : Function.Injective select) (hl : 0 < l) :
    ∃ J : OriginalTree l,
      (∀ i j, pairMeet J (i,j) = pairMeet G (select i,select j)) ∧
      (physicalSpinsLaw D G).map (fun σ => σ ∘ select) = physicalSpinsLaw D J := by
  let R := physicalRow D
  obtain ⟨J, _, _, hMeet, hObs⟩ :=
    fixedScheduleObservedPruningV3 D.N l k R (physicalSourceRow_admissible D) G select hinj hl
  refine ⟨J,hMeet,?_⟩
  let path : Fin 0 → Fin l := Fin.elim0
  let mark : Fin 0 → Level := Fin.elim0
  have hf : Measurable (fun σ : Fin k → Configuration D.N => σ ∘ select) :=
    Measurable.of_eval fun i => measurable_pi_apply (select i)
  have hr : Measurable (fun y : ObservedTreeSample D.N k 0 => (y.1,y.2.1 ∘ select,y.2.2)) :=
    measurable_fst.prodMk ((hf.comp measurable_snd.fst).prodMk measurable_snd.snd)
  have hEq : select ∘ path = Fin.elim0 := funext fun i => i.elim0
  rw [spinLaw_eq_emptyObserved, spinLaw_eq_emptyObserved, Measure.map_map hf measurable_snd.fst]
  change (observedTreeLaw R G Fin.elim0 mark).map _ = (observedTreeLaw R J path mark).map _
  rw [← hObs 0 path mark, hEq, Measure.map_map measurable_snd.fst hr]
  rfl

theorem physicalSummand_retained_eq {D : Trial} {H : HistoryTree 2} (X : ConnectedSummand H)
    {z₁ z₂ : Level} (hz : z₁ ≤ z₂) (h : SameArmRoles X z₁ z₂) :
    (physicalSummandLaw D X 0 1).map (fun y => y.2.1 ∘ retainedSpins X) =
      physicalSpinsLaw D (retainedOriginal z₁ z₂ hz) := by
  have hSel : Measurable (fun σ : Fin X.arity → Configuration D.N => σ ∘ retainedSpins X) :=
    Measurable.of_eval fun i => measurable_pi_apply (retainedSpins X i)
  obtain ⟨J,hMeet,hLaw⟩ := spinLaw_map_prune (D := D) X.history.original (retainedSpins X) h.inj (by decide)
  change (physicalSummandLaw D X 0 1).map ((fun σ => σ ∘ retainedSpins X) ∘ fun y => y.2.1) = _
  rw [← Measure.map_map hSel measurable_snd.fst, physicalSummand_map_spins, hLaw]
  apply rawSpinLaw_eq_of_sameMeetsV3 (physicalRow D) (physicalSourceRow_admissible D)
  exact fun i j => (hMeet i j).trans (selected_meets hz h i j)

@[expose] def retainedBranchKernel (D : Trial) (z₁ z₂ : Level) :
    Kernel (RowEntrance D.N) (Configuration D.N × SpinPair D.N) :=
  rowTerminalFromV3 (physicalRow D) z₁ ×ₖ child D z₁ z₂

@[expose] def labelRetained {m : ℕ} (s : Configuration m × SpinPair m) : Fin 3 → Configuration m :=
  ![s.2.1,s.1,s.2.2]

private theorem labelRetained_measurable (m : ℕ) :
    Measurable (labelRetained (m := m)) := by
  apply Measurable.of_eval
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · exact measurable_snd.fst
  · exact measurable_fst
  · exact measurable_snd.snd

theorem retainedLaw_eq_branchKernel (D : Trial) {z₁ z₂ : Level} (hz : z₁ ≤ z₂) :
    physicalSpinsLaw D (retainedOriginal z₁ z₂ hz) =
      ((retainedBranchKernel D z₁ z₂) ∘ₘ entranceLaw D z₁).map labelRetained := by
  let R := physicalRow D
  let hR := physicalSourceRow_admissible D
  let sch := retainedSchedule z₁ z₂
  let E := rowFieldEndpointV3 R
  let edge := rowScheduleKernel R sch
  have hm := Subdivision.rowScheduleKernel_markov_admissible R hR sch (retainedSchedule_antitone hz)
  have ha := Subdivision.rowScheduleKernel_apply_admissible R hR sch
  let := (normalizedRowLawsV3.1 D.N R hR).1
  have hSpin : Measurable (fun y : RowEntrance D.N × RowRecords D.N retainedTree =>
      spins retainedTree y.2) := (measurable_spins retainedTree).comp measurable_snd
  have hKernel : observe R sch edge retainedTree (fun y => spins retainedTree y.2) =
      rowSpinKernel R sch edge retainedTree := by
    ext x : 1
    rw [observe_apply R sch edge hm retainedTree _ hSpin, rowSpinKernel,
      Kernel.map_apply _ (measurable_spins retainedTree)]
  have hEndpoint (j : ℕ) : rowEndpointKernel R (sch (j+1)) (sch j) (edge j) =
      E (sch (j+1)) (sch j) := rfl
  have hNet : rowSpinKernel R sch edge retainedTree =
      retainedBranchKernel D z₁ z₂ ∘ₖ E 0 z₁ := by
    dsimp only [retainedTree, nearTip, continuingTip]
    simp only [rowSpinKernel_advance R sch edge hm, rowSpinKernel_fork R sch edge hm,
      rowSpinKernel_leaf, hEndpoint]
    change ((rowGibbsKernel R ∘ₖ E z₂ 1 ∘ₖ E z₁ z₂) ×ₖ
      (((rowGibbsKernel R ∘ₖ E z₂ 1) ×ₖ (rowGibbsKernel R ∘ₖ E z₂ 1)) ∘ₖ E z₁ z₂)) ∘ₖ E 0 z₁ = _
    have hE : E z₂ 1 ∘ₖ E z₁ z₂ = E z₁ 1 :=
      rowFieldEndpointV3_comp R hR z₁ z₂ 1 hz z₂.property.2
    simp only [Kernel.comp_assoc, hE]
    rfl
  change (rawLaw R sch retainedTree).map (fun y i => spinAt (retainedLabels i) y.2) = _
  have hp : (fun y : RawSample D.N retainedTree => fun i => spinAt (retainedLabels i) y.2) =
      labelRetained ∘ (fun y => spins retainedTree y.2) := by
    funext y i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> rfl
  let spinRead : RawSample D.N retainedTree → Configuration D.N × SpinPair D.N :=
    fun y => spins retainedTree y.2
  have hRead : Measurable spinRead := (measurable_spins retainedTree).comp measurable_snd
  rw [hp]
  change (rawLaw R sch retainedTree).map (labelRetained ∘ spinRead) = _
  rw [← Measure.map_map (labelRetained_measurable D.N) hRead]
  have hRaw := observe_rawLaw R sch edge hm ha retainedTree _ hSpin
  change (rawLaw R sch retainedTree).map spinRead =
    (observe R sch edge retainedTree (fun y => spins retainedTree y.2)) ∘ₘ
      (rowRoot R).map (fun g => (g,0)) at hRaw
  rw [hRaw, hKernel, hNet]
  let μ₀ : Measure (RowEntrance D.N) := (rowRoot R).map (fun g => (g,0))
  let K := retainedBranchKernel D z₁ z₂
  change ((K ∘ₖ E 0 z₁) ∘ₘ μ₀).map (labelRetained (m := D.N)) =
    (K ∘ₘ (E 0 z₁ ∘ₘ μ₀)).map labelRetained
  rw [Measure.comp_assoc]

theorem physicalSummand_branchKernel {D : Trial} {H : HistoryTree 2} (X : ConnectedSummand H)
    {z₁ z₂ : Level} (hz : z₁ ≤ z₂) (h : SameArmRoles X z₁ z₂) :
    (physicalSummandLaw D X 0 1).map (fun y => y.2.1 ∘ retainedSpins X) =
      ((retainedBranchKernel D z₁ z₂) ∘ₘ entranceLaw D z₁).map labelRetained :=
  (physicalSummand_retained_eq X hz h).trans (retainedLaw_eq_branchKernel D hz)

@[expose] def retainedDefect (D : Trial) (z : Level) (i : Fin 3)
    (σ : Fin 3 → Configuration D.N) : ℝ :=
  RouteSingleForkPhysicalState.defect D z (σ 0, σ i)

def physicalCovariance (D : Trial) (z₁ z₂ : Level) (hz : z₁ ≤ z₂) : ℝ :=
  ∫ σ, retainedDefect D z₁ 1 σ * retainedDefect D z₂ 2 σ
    ∂physicalSpinsLaw D (retainedOriginal z₁ z₂ hz)

theorem physicalSourceMoment_eq_covariance {D : Trial} {H : HistoryTree 2} (X : ConnectedSummand H)
    {z₁ z₂ : Level} (hz : z₁ ≤ z₂) (h : SameArmRoles X z₁ z₂) :
    physicalSourceMoment D X 0 1 (fun _ => 1) = physicalCovariance D z₁ z₂ hz := by
  let read := fun y : ObservedTreeSample D.N X.arity 3 => y.2.1 ∘ retainedSpins X
  have hr : Measurable read := Measurable.of_eval fun i =>
    (measurable_pi_apply (retainedSpins X i)).comp measurable_snd.fst
  rw [physicalCovariance, ← physicalSummand_retained_eq X hz h,
    integral_map hr.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  simp only [physicalSourceMoment, one_mul, physicalRawPair, retainedDefect, RouteSingleForkPhysicalState.defect,
    h.firstMeet, h.secondMeet, read, Function.comp_apply, retainedSpins, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, h.shared]
  rfl

private theorem retainedLaw_probability (D : Trial) {z₁ z₂ : Level} (hz : z₁ ≤ z₂) :
    IsProbabilityMeasure (physicalSpinsLaw D (retainedOriginal z₁ z₂ hz)) := by
  let G := retainedOriginal z₁ z₂ hz
  let R := physicalRow D
  let := (normalizedRowLawsV3.1 D.N R (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
    G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have h : Measurable (fun y : RawSample D.N G.tree => fun i => spinAt (G.labels i) y.2) :=
    Measurable.of_eval fun i => (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 inferInstance

private theorem retained_pair_eq_replica {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (hD : sourceTestDomain D K tag) {z₁ z₂ z : Level} (hz : z₁ ≤ z₂) (i : Fin 3) (hi : 0 ≠ i)
    (hMeet : pairMeet (retainedOriginal z₁ z₂ hz) (0,i) = z) :
    (physicalSpinsLaw D (retainedOriginal z₁ z₂ hz)).map (fun σ => (σ 0, σ i)) =
      (replicaLaw D z).map Prod.snd := by
  let G := retainedOriginal z₁ z₂ hz
  have hTree := physicalSourceTreePairV3_of_rowSemigroup Marked.normalizedRowLawsV3.1 Marked.rowSemigroupV3
  have hPair := hTree D K tag hD 3 G 0 i hi
  obtain ⟨hState,hArm⟩ := physicalSourceNativeForkV3_of_edge physicalSourceNativeEdgeV3 D K tag hD z
  change (physicalSpinsLaw D G).map (fun σ => (σ 0,σ i)) =
    physicalSourceForkPair D (pairMeet G (0,i)) at hPair
  rw [hMeet] at hPair
  change (physicalSpinsLaw D G).map (fun σ => (σ 0,σ i)) = _
  rw [hPair, replicaLaw_pair_eq_nativeFork, physicalSourceForkPair, hState]
  congr 1
  funext x
  rw [hArm x]

theorem retainedDefect_squares {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (hD : sourceTestDomain D K tag) {z₁ z₂ : Level} (hz : z₁ ≤ z₂) :
    (∫ σ, (retainedDefect D z₁ 1 σ)^2 ∂physicalSpinsLaw D (retainedOriginal z₁ z₂ hz)) =
        replicaDefectSquare D z₁ ∧
    (∫ σ, (retainedDefect D z₂ 2 σ)^2 ∂physicalSpinsLaw D (retainedOriginal z₁ z₂ hz)) =
        replicaDefectSquare D z₂ := by
  have square (i : Fin 3) (hi : 0 ≠ i) (z : Level)
      (he : pairMeet (retainedOriginal z₁ z₂ hz) (0,i) = z) :
      (∫ σ, (retainedDefect D z i σ)^2 ∂physicalSpinsLaw D (retainedOriginal z₁ z₂ hz)) =
        replicaDefectSquare D z := by
    let read := fun σ : Fin 3 → Configuration D.N => (σ 0, σ i)
    have hread : Measurable read := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    rw [replicaDefectSquare, ← retained_pair_eq_replica hD hz i hi he,
      integral_map hread.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    rfl
  exact ⟨square 1 (by decide) _ rfl, square 2 (by decide) _ rfl⟩

theorem physicalSummand_tested_squares {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (hD : sourceTestDomain D K tag) {H : HistoryTree 2} (X : ConnectedSummand H)
    {z₁ z₂ : Level} (hz : z₁ ≤ z₂) (h : SameArmRoles X z₁ z₂) :
    (∫ y, (physicalRawPair D X.history.original X.first y.2.1)^2
        ∂physicalSummandLaw D X 0 1) = replicaDefectSquare D z₁ ∧
    (∫ y, (physicalRawPair D X.history.original X.second y.2.1)^2
        ∂physicalSummandLaw D X 0 1) = replicaDefectSquare D z₂ := by
  let read := fun y : ObservedTreeSample D.N X.arity 3 => y.2.1 ∘ retainedSpins X
  have hr : Measurable read := Measurable.of_eval fun i =>
    (measurable_pi_apply (retainedSpins X i)).comp measurable_snd.fst
  obtain ⟨hl,hright⟩ := retainedDefect_squares hD hz
  rw [← physicalSummand_retained_eq X hz h,
    integral_map hr.aemeasurable (measurable_of_finite _).aestronglyMeasurable] at hl hright
  constructor
  · have hread₁ (y : ObservedTreeSample D.N X.arity 3) :
        retainedDefect D z₁ 1 (read y) = physicalRawPair D X.history.original X.first y.2.1 := by
      rw [physicalRawPair, h.firstMeet]
      rfl
    simpa only [hread₁] using hl
  · have hread₂ (y : ObservedTreeSample D.N X.arity 3) :
        retainedDefect D z₂ 2 (read y) = physicalRawPair D X.history.original X.second y.2.1 := by
      rw [physicalRawPair, h.secondMeet, h.shared]
      rfl
    change (∫ y, (retainedDefect D z₂ 2 (read y))^2 ∂physicalSummandLaw D X 0 1) = _ at hright
    simpa only [hread₂] using hright

theorem physicalVariation {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (hD : sourceTestDomain D K tag) {z₁ z₂ : Level} (hz : z₁ ≤ z₂)
    (s : Set Level) (H : Level → HistoryTree 2) (X : (q : Level) → ConnectedSummand (H q))
    (h : ∀ q ∈ s, SameArmRoles (X q) z₁ z₂) :
    let P := Real.sqrt (replicaDefectSquare D z₁) * Real.sqrt (replicaDefectSquare D z₂)
    let value := fun q => physicalSourceMoment D (X q) 0 1 (fun _ => 1)
    (∀ q ∈ s, |value q| ≤ P) ∧ eVariationOn value s ≤ ENNReal.ofReal P := by
  intro P value
  let law := physicalSpinsLaw D (retainedOriginal z₁ z₂ hz)
  let := retainedLaw_probability D hz
  let f := retainedDefect D z₁ 1
  let g := retainedDefect D z₂ 2
  obtain ⟨hleft,hright⟩ := retainedDefect_squares hD hz
  apply SKUpper.Route.singleForkPhysicalVariation_of_twoTime s (fun _ => law) (fun _ => f) (fun _ => g)
    value (Bf := 2) (Bg := 2)
  · intro _ _
    let _ : IsProbabilityMeasure law := retainedLaw_probability D hz
    infer_instance
  · exact fun _ _ => measurable_of_finite f
  · exact fun _ _ => measurable_of_finite g
  · exact fun _ _ σ => defect_abs_le D z₁ (σ 0,σ 1)
  · exact fun _ _ σ => defect_abs_le D z₂ (σ 0,σ 2)
  · exact fun q hq => physicalSourceMoment_eq_covariance (X q) hz (h q hq)
  · exact fun _ _ => hleft.le
  · exact fun _ _ => hright.le
  · intro _ _ _ _ _
    refine ⟨Kernel.id,inferInstance,?_,?_,?_⟩
    · rw [show (Kernel.id : Kernel (Fin 3 → Configuration D.N) (Fin 3 → Configuration D.N)) =
        (Kernel.deterministic id measurable_id) by rfl]
      exact (Measure.bind_dirac (m := law)).symm
    · exact Filter.Eventually.of_forall fun x => by
        rw [Kernel.id_apply, integral_dirac]
    · exact Filter.Eventually.of_forall fun x => by
        rw [Kernel.id_apply, integral_dirac]

@[expose] def weight {D : Trial} {q : Level} (A : singleForkAppendsChoice D q) (r₁ r₂ : ℝ) : ℝ :=
  let u := first A.val r₁
  let v := second A.val r₁ r₂
  let X := A.val.summand u v
  sourcePrefactor D false * (u.coefficient D A.val.base.skeleton *
    v.coefficient D (u.apply A.val.first).after.skeleton) * scalarSourceCumulant D X 0 1

theorem weight_eq_scalar {D : Trial} {q : Level} (A : singleForkAppendsChoice D q)
    (r₁ r₂ : ℝ) (hr₁ : r₁ ∈ Ioo 0 (1-D.s)) (hr₂ : r₂ ∈ Ioo 0 (1-D.s))
    (h₁ : q < freeQuantile D r₁) (h₁₂ : freeQuantile D r₁ < freeQuantile D r₂)
    (h₂ : freeQuantile D r₂ < 1) :
    let X := A.val.summand (first A.val r₁) (second A.val r₁ r₂)
    weight A r₁ r₂ = (4 * sourcePrefactor D false) * scalarSourceCumulant D X 0 1 := by
  intro X
  dsimp only [weight]
  rw [(canonicalRoles A r₁ r₂ hr₁ hr₂ h₁ h₁₂ h₂).2.2.2.1, mul_comm (sourcePrefactor D false) 4]

theorem canonicalSignedVariation {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (hD : sourceTestDomain D K tag) (A : (q : Level) → singleForkAppendsChoice D q)
    (r₁ r₂ : ℝ) (hr₁ : r₁ ∈ Ioo 0 (1-D.s)) (hr₂ : r₂ ∈ Ioo 0 (1-D.s))
    (h₁₂ : freeQuantile D r₁ < freeQuantile D r₂) (h₂ : freeQuantile D r₂ < 1)
    {C V : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hweight : ∀ q ∈ Ioo (0 : Level) (freeQuantile D r₁), |weight (A q) r₁ r₂| ≤ C)
    (hweightVar : eVariationOn (fun q => weight (A q) r₁ r₂)
      (Ioo (0 : Level) (freeQuantile D r₁)) ≤ ENNReal.ofReal V) :
    let cell := Ioo (0 : Level) (freeQuantile D r₁)
    let signed := fun q => let B := (A q).val
      (4 * sourcePrefactor D false) * singleForkBothFreshPart B false (first B r₁) (second B r₁ r₂)
    let P := Real.sqrt (replicaDefectSquare D (freeQuantile D r₁)) *
      Real.sqrt (replicaDefectSquare D (freeQuantile D r₂))
    (∀ q ∈ cell, |signed q| ≤ C * P) ∧
      eVariationOn signed cell ≤ ENNReal.ofReal ((C + V) * P) := by
  intro cell signed P
  let H := fun q => (A q).val.base
  let X := fun q => (A q).val.summand (first (A q).val r₁) (second (A q).val r₁ r₂)
  let c := fun q => physicalSourceMoment D (X q) 0 1 (fun _ => 1)
  have hRoles (q : Level) (hq : q ∈ cell) := canonicalRoles (A q) r₁ r₂ hr₁ hr₂ hq.2 h₁₂ h₂
  obtain ⟨hc,hcVar⟩ := physicalVariation hD h₁₂.le cell H X (fun q hq => (hRoles q hq).2.2.2.2.1)
  have hP : 0 ≤ P := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he : EqOn signed (fun q => weight (A q) r₁ r₂ * c q) cell := by
    intro q hq
    let B := (A q).val
    have hn := (hRoles q hq).2.2.2.2.2
    let o₁ := (X q).history.testedOrigin (X q).first
    let o₂ := (X q).history.testedOrigin (X q).second
    have hMask : (isDrawn o₁ && isDrawn o₂) = true ∧ repeatedCreation o₁ o₂ = false := by
      change (isDrawn ((X q).history.testedOrigin (X q).first) &&
        isDrawn ((X q).history.testedOrigin (X q).second)) = true ∧
        repeatedCreation ((X q).history.testedOrigin (X q).first)
          ((X q).history.testedOrigin (X q).second) = false
      simp only [show (X q).history.testedOrigin (X q).first = _ from hn.1,
        show (X q).history.testedOrigin (X q).second = _ from hn.2]
      exact ⟨rfl,rfl⟩
    have hPart : singleForkBothFreshPart B false (first B r₁) (second B r₁ r₂) =
        scalarSourceCumulant D (X q) 0 1 * c q := by
      change (if (isDrawn o₁ && isDrawn o₂) = true ∧ repeatedCreation o₁ o₂ = false then
        scalarSourceCumulant D (X q) 0 1 * c q else 0) = _
      exact ite_eq_left hMask
    change (4 * sourcePrefactor D false) * singleForkBothFreshPart B false (first B r₁) (second B r₁ r₂) =
      weight (A q) r₁ r₂ * c q
    rw [hPart,weight_eq_scalar (A q) r₁ r₂ hr₁ hr₂ hq.2 h₁₂ h₂]
    exact (mul_assoc _ _ _).symm
  obtain ⟨hAmp,hVar⟩ := SKUpper.Route.singleForkWeightedCell_variation hC hV hP hc hcVar hweight hweightVar
  exact ⟨fun q hq => (he hq).symm ▸ hAmp q hq, (eVariationOn.congr he).trans_le hVar⟩

end SKUpper.RouteSingleForkSameArmPhysical
