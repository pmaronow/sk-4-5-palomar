module
public import SKUpper.MarkedAdapters.SingleForkRealizedSectionsV4
public import SKUpper.Assemblies.III.CrossedReuseRanks
public import SKUpper.Definitions.Local.III.SignedSummands
import all SKUpper.MarkedAdapters.NativeCanonicalOldFreshV4
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import all SKUpper.MarkedAdapters.RoundedRankGeometryV4
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
import SKUpper.MarkedAdapters.ReservedRelabelMarksV4
import SKUpper.Joint.ContractedMeets
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open Set FourPapersCommon QuantitativePaper
open scoped Classical

namespace SKUpper.Route

open private forkMark_singleton forkSkeleton_shape
  from SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
open private oldFreshNativeLabel oldFreshNativeLabel_bijective
  from SKUpper.MarkedAdapters.NativeCanonicalOldFreshV4
open private oldExit_contacts terminalMeet oldTerminal
  from SKUpper.MarkedAdapters.RoundedRankLawV4
open private vertexAddress nativeMeet_eq_vertexMeet vertexMeet_old_pair
  keep_terminal_address terminal_not_ancestor path_of_meet_to_terminal
  from SKUpper.MarkedAdapters.RoundedRankGeometryV4

def bothFreshDemoFirst {D : Trial} (A : ConnectedAppends D 2) (r₁ : ℝ) : A.FirstChoice :=
  .oldFresh 0 (.inr (A.base.skeleton.terminal 0, r₁))

def bothFreshDemoSecond {D : Trial} (A : ConnectedAppends D 2) (r₁ r₂ : ℝ) :
    A.SecondChoice (bothFreshDemoFirst A r₁) :=
  let U := (bothFreshDemoFirst A r₁).apply A.first
  .oldFresh (U.keep.spin 1)
    (.inr ((U.keep.point (A.base.skeleton.terminal 1, freeQuantile D r₂)).1, r₂))

private theorem keptLevel {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (K : KeepsHistory H J) (i : Fin (H.vertices+1)) :
    J.skeleton.level (K.vertex i) = H.skeleton.level i := by
  have ht := K.same_time (i, H.skeleton.level i) (Or.inl rfl)
  rwa [K.keep_vertex] at ht

private theorem locatedLevel {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {a : TreeAddress H.vertices} {v : Fin (B.after.vertices+1)}
    (ha : legalAddress H.skeleton a) (h : Located B a v) :
    B.after.skeleton.level v = a.2 := by
  have ht := B.keep.same_time a ha
  rwa [h] at ht

private theorem appendVertexCases {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {a : TreeAddress H.vertices} {v : Fin (B.after.vertices+1)}
    (located : Located B a v)
    (only : OnlyAppendVertices B [a] [B.after.skeleton.terminal B.second])
    (i : Fin (B.after.vertices+1)) :
    (∃ j, B.keep.vertex j = i) ∨ i = v ∨ i = B.after.skeleton.terminal B.second := by
  rcases only i with old | ⟨b,hb,place⟩ | new
  · exact Or.inl old
  · have eq : b = a := by simpa using hb
    subst b
    exact Or.inr (Or.inl (congrArg Prod.fst (place.symm.trans located)))
  · exact Or.inr (Or.inr (by simpa using new))

private theorem distinctTerminalContacts {v k : ℕ} (T : MarkedSkeleton v k)
    {a b : Fin k} (h : T.terminal a ≠ T.terminal b) (x y : Level) :
    addressMeet T (T.terminal a,x) (T.terminal b,y) =
      addressMeet T (T.terminal a,1) (T.terminal b,1) := by
  have hab := terminal_not_ancestor T (T.ends a) h
  have hba := terminal_not_ancestor T (T.ends b) h.symm
  simp [addressMeet, h, hab, hba]

private theorem sameTerminalContact {v k : ℕ} (T : MarkedSkeleton v k) (a : Fin k)
    (z : Level) :
    addressMeet T (T.terminal a,z) (T.terminal a,1) = z ∧
    addressMeet T (T.terminal a,1) (T.terminal a,z) = z := by
  have h : z ≤ 1 := z.property.2
  simp [addressMeet, min_eq_left h, min_eq_right h]

private theorem meetsOnSeed (H : HistoryTree 2) (q : Level)
    (orig : IsSingleForkOriginal q H.original) :
    addressMeet H.skeleton (H.skeleton.terminal 0,1) (H.skeleton.terminal 1,1) = q ∧
    addressMeet H.skeleton (H.skeleton.terminal 1,1) (H.skeleton.terminal 0,1) = q := by
  obtain ⟨hs, hG⟩ := orig
  constructor
  · rw [← sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩, hG]
    rfl
  · rw [← sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩, hG]
    rfl

private def demoLabelInput : Fin 4 ≃ (Fin 2 ⊕ Unit) ⊕ Unit where
  toFun := ![.inl (.inl 0), .inl (.inr ()), .inl (.inl 1), .inr ()]
  invFun
    | .inl (.inl i) => if i = 0 then 0 else 2
    | .inl (.inr _) => 1
    | .inr _ => 3
  left_inv := by decide
  right_inv x := by
    rcases x with (i | ⟨⟩) | ⟨⟩
    · fin_cases i <;> rfl
    · rfl
    · rfl

private theorem terminalMeet_oldFresh {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {a : TreeAddress H.vertices} {v : Fin (B.after.vertices+1)}
    (ha : legalAddress H.skeleton a) (loc : Located B a v) (fresh : FreshExit B v B.second)
    (i : Fin k) :
    terminalMeet B.after (B.keep.spin i) B.second =
        addressMeet H.skeleton (H.skeleton.terminal i,1) a ∧
      terminalMeet B.after B.second (B.keep.spin i) =
        addressMeet H.skeleton a (H.skeleton.terminal i,1) :=
  oldExit_contacts B ha loc fresh i

private theorem pairMeet_terminal {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    pairMeet H.original (i,j) = terminalMeet H i j :=
  nativeMeet_eq_vertexMeet H i j

private theorem terminalMeet_self {k : ℕ} (H : HistoryTree k) (i : Fin k) :
    terminalMeet H i i = 1 := by
  simp [terminalMeet, vertexAddress, addressMeet, H.skeleton.ends]

private theorem terminalMeet_eq_address {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    terminalMeet H i j = addressMeet H.skeleton (H.skeleton.terminal i,1)
      (H.skeleton.terminal j,1) := by
  simp [terminalMeet, vertexAddress, H.skeleton.ends]

private theorem pairMeet_keep {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (i j : Fin k) :
    pairMeet B.after.original (B.keep.spin i,B.keep.spin j) = pairMeet H.original (i,j) := by
  rw [pairMeet_terminal, pairMeet_terminal, terminalMeet_eq_address H]
  exact vertexMeet_old_pair B i j

private theorem distinguishesByMeet {k : ℕ} (H : HistoryTree k) {i j : Fin k}
    (h : terminalMeet H i j ≠ 1) : H.skeleton.terminal i ≠ H.skeleton.terminal j := by
  intro he
  apply h
  simp [terminalMeet_eq_address, addressMeet, he]

private theorem testedVertex_of_unique {k : ℕ} (H : HistoryTree k) (i j : Fin k)
    (x : Fin (H.vertices+1)) (z : Level)
    (h : pairMeet H.original (i,j) = z)
    (unique : ∀ u, H.skeleton.level u = z → u = x) :
    H.testedVertex (i,j) = x :=
  unique _ ((Marked.testedVertex_level_ancestorV4 H i j).1.trans h)

private theorem testedOrigins_of_three {k : ℕ} (H : HistoryTree k)
    (ab₁ ab₂ : Fin k × Fin k) (a b c : Fin (H.vertices+1)) (r₁ r₂ : ℝ)
    (marks : H.marks = [⟨0,none,a⟩,⟨1,some r₁,b⟩,⟨3,some r₂,c⟩])
    (test₁ : H.testedVertex ab₁ = b) (test₂ : H.testedVertex ab₂ = c)
    (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) :
    H.testedOrigin ab₁ = .drawn 1 r₁ ∧ H.testedOrigin ab₂ = .drawn 3 r₂ := by
  constructor
  · simp [HistoryTree.testedOrigin, test₁, marks, List.find?, nab]
  · simp [HistoryTree.testedOrigin, test₂, marks, List.find?, nac, nbc]

theorem bothFreshDemo_cellFingerprint (D : Trial) (q : Level)
    (choices : SourceChoices D) (realized : RealizedSourceChoices D choices)
    (r₁ r₂ : ℝ) (hr₁ : r₁ ∈ Ioo 0 (1-D.s)) (hr₂ : r₂ ∈ Ioo 0 (1-D.s))
    (hq : 0 < q) (h₁ : q < freeQuantile D r₁)
    (h₁₂ : freeQuantile D r₁ < freeQuantile D r₂) (h₂ : freeQuantile D r₂ < 1) :
    let A := (Marked.singleForkRealizedAppendsV4 q choices realized).val
    let X := A.summand (bothFreshDemoFirst A r₁) (bothFreshDemoSecond A r₁ r₂)
    ∃ e : Fin 4 ≃ Fin X.arity,
      e 0 = X.original 0 ∧ e 2 = X.original 1 ∧
      (e 0,e 1) = X.first ∧ (e 2,e 3) = X.second ∧
      (∀ i j, pairMeet X.history.original (e i,e j) =
        if i = j then 1 else if i < 2 ∧ j < 2 then freeQuantile D r₁
        else if 2 ≤ i ∧ 2 ≤ j then freeQuantile D r₂ else q) ∧
      X.history.testedOrigin X.first = .drawn 1 r₁ ∧
      X.history.testedOrigin X.second = .drawn 3 r₂ ∧
      legalMove D A.base.skeleton (bothFreshDemoFirst A r₁) ∧
      legalMove D ((bothFreshDemoFirst A r₁).apply A.first).after.skeleton
        (bothFreshDemoSecond A r₁ r₂) := by
  intro A X
  let H := A.base
  let z₁ := freeQuantile D r₁
  let z₂ := freeQuantile D r₂
  let u := bothFreshDemoFirst A r₁
  let v := bothFreshDemoSecond A r₁ r₂
  let U := u.apply A.first
  let V := v.apply (A.second u)
  have hz₁ : z₁ < 1 := h₁₂.trans h₂
  have hq₂ : q < z₂ := h₁.trans h₁₂
  have hq₁ : q < 1 := h₁.trans hz₁
  have seed := (Marked.singleForkRealizedAppendsV4 q choices realized).property
  change IsSingleForkOriginal q H.original ∧ NamedOriginalFork H 0 [.advance] ∧ H.nextMark = 1 at seed
  obtain ⟨fork, marksH, forkPoint⟩ := forkMark_singleton seed.2.1 seed.2.2
  obtain ⟨forkLevel, _, distinctSeed, parentH, verticesH⟩ :=
    forkSkeleton_shape sameOriginalTerminal_of_contraction hq hq₁ H seed.1 fork forkPoint
  have seedLevels (i : Fin (H.vertices+1)) :
      H.skeleton.level i = 0 ∨ H.skeleton.level i = q ∨ H.skeleton.level i = 1 := by
    rcases verticesH i with rfl | rfl | ⟨a,rfl⟩
    · exact Or.inl H.skeleton.rootLevel
    · exact Or.inr (Or.inl forkLevel)
    · exact Or.inr (Or.inr (H.skeleton.ends a))
  let p₁ : TreeAddress H.vertices := (H.skeleton.terminal 0,z₁)
  let p₂ : TreeAddress H.vertices := (H.skeleton.terminal 1,z₂)
  have hp₁ : legalAddress H.skeleton p₁ :=
    Or.inr ⟨by simpa [p₁, parentH, forkLevel] using h₁,
      by simpa [p₁,H.skeleton.ends] using hz₁⟩
  have hp₂ : legalAddress H.skeleton p₂ :=
    Or.inr ⟨by simpa [p₂, parentH, forkLevel] using hq₂,
      by simpa [p₂,H.skeleton.ends] using h₂⟩
  have hu : legalChoice D H.skeleton (.inr (H.skeleton.terminal 0,r₁)) := ⟨hr₁,hp₁⟩
  obtain ⟨site₁, loc₁, old₁, fresh₁, only₁, marks₁⟩ := A.firstGeometry.2.1 0 _ hu
  change Located U p₁ site₁ at loc₁
  change U.first = U.keep.spin 0 at old₁
  change FreshExit U site₁ U.second at fresh₁
  change OnlyAppendVertices U [p₁] [U.after.skeleton.terminal U.second] at only₁
  change AppendMarks U [⟨H.nextMark,some r₁,site₁⟩] at marks₁
  have siteLevel₁ : U.after.skeleton.level site₁ = z₁ := locatedLevel U hp₁ loc₁
  let P := U.keep.point p₂
  have hP : legalAddress U.after.skeleton P := U.keep.legality p₂ hp₂
  have timeP : P.2 = z₂ := U.keep.same_time p₂ hp₂
  have point₂ : choiceAddress D U.after.skeleton (.inr (P.1,r₂)) = P :=
    Prod.ext rfl timeP.symm
  have hv : legalChoice D U.after.skeleton (.inr (P.1,r₂)) := ⟨hr₂,point₂.symm ▸ hP⟩
  obtain ⟨site₂, loc₂, old₂, fresh₂, only₂, marks₂⟩ := (A.secondGeometry u).2.1 (U.keep.spin 1) _ hv
  change Located V (choiceAddress D U.after.skeleton (.inr (P.1,r₂))) site₂ at loc₂
  rw [point₂] at loc₂
  change V.first = V.keep.spin (U.keep.spin 1) at old₂
  change FreshExit V site₂ V.second at fresh₂
  change OnlyAppendVertices V [choiceAddress D U.after.skeleton (.inr (P.1,r₂))]
    [V.after.skeleton.terminal V.second] at only₂
  rw [point₂] at only₂
  change AppendMarks V [⟨U.after.nextMark,some r₂,site₂⟩] at marks₂
  have siteLevel₂ : V.after.skeleton.level site₂ = z₂ := (locatedLevel V hP loc₂).trans timeP
  obtain ⟨cross01,cross10⟩ := meetsOnSeed H q seed.1
  have ne01 := distinctSeed.ne (show (0 : Fin 2) ≠ 1 by decide)
  have L₁ := sameTerminalContact H.skeleton 0 z₁
  have R₂ := sameTerminalContact H.skeleton 1 z₂
  have crossP₁L : addressMeet H.skeleton p₁ (H.skeleton.terminal 1,1) = q :=
    (distinctTerminalContacts H.skeleton ne01 z₁ 1).trans cross01
  have crossP₁R : addressMeet H.skeleton (H.skeleton.terminal 1,1) p₁ = q :=
    (distinctTerminalContacts H.skeleton ne01.symm 1 z₁).trans cross10
  have uLR : terminalMeet U.after (U.keep.spin 0) (U.keep.spin 1) = q :=
    (vertexMeet_old_pair U 0 1).trans cross01
  have uRL : terminalMeet U.after (U.keep.spin 1) (U.keep.spin 0) = q :=
    (vertexMeet_old_pair U 1 0).trans cross10
  have hU0 := terminalMeet_oldFresh U hp₁ loc₁ fresh₁ 0
  have hU1 := terminalMeet_oldFresh U hp₁ loc₁ fresh₁ 1
  have uLF : terminalMeet U.after (U.keep.spin 0) U.second = z₁ := hU0.1.trans L₁.2
  have uFL : terminalMeet U.after U.second (U.keep.spin 0) = z₁ := hU0.2.trans L₁.1
  have uRF : terminalMeet U.after (U.keep.spin 1) U.second = q := hU1.1.trans crossP₁R
  have uFR : terminalMeet U.after U.second (U.keep.spin 1) = q := hU1.2.trans crossP₁L
  have hPmeet : addressMeet U.after.skeleton P (U.after.skeleton.terminal (U.keep.spin 1),1) =
      P.2 := by
    rw [← keep_terminal_address U.keep 1, U.keep.ancestry _ _ hp₂ (Or.inl (H.skeleton.ends 1).symm)]
    exact R₂.1.trans timeP.symm
  have ancestorP := path_of_meet_to_terminal U.after.skeleton P _ (U.after.skeleton.ends _) hP hPmeet
  have pHigh : z₂ ≤ U.after.skeleton.level P.1 := timeP ▸ hP.elim Eq.le (fun h => h.2.le)
  have neqLR := distinguishesByMeet U.after (uLR.trans_ne hq₁.ne)
  have neqFR := distinguishesByMeet U.after (uFR.trans_ne hq₁.ne)
  have rightP : P.1 = U.after.skeleton.terminal (U.keep.spin 1) := by
    rcases appendVertexCases U loc₁ only₁ P.1 with ⟨j,h⟩ | h | h
    · rcases verticesH j with rfl | rfl | ⟨a,rfl⟩
      · rw [← h, keptLevel, H.skeleton.rootLevel] at pHigh
        exact ((hq.trans hq₂).not_ge pHigh).elim
      · rw [← h, keptLevel, forkLevel] at pHigh
        exact (hq₂.not_ge pHigh).elim
      · have eq : P.1 = U.after.skeleton.terminal (U.keep.spin a) :=
          h.symm.trans (U.keep.terminals a)
        fin_cases a
        · rw [eq] at ancestorP
          exact (terminal_not_ancestor _ (U.after.skeleton.ends _) neqLR ancestorP).elim
        · exact eq
    · rw [h,siteLevel₁] at pHigh
      exact (h₁₂.not_ge pHigh).elim
    · rw [h] at ancestorP
      exact (terminal_not_ancestor _ (U.after.skeleton.ends _) neqFR ancestorP).elim
  have exactP : P = (U.after.skeleton.terminal (U.keep.spin 1),z₂) := Prod.ext rightP timeP
  let ul := U.keep.spin 0
  let uf := U.second
  let ur := U.keep.spin 1
  have pLR : addressMeet U.after.skeleton (U.after.skeleton.terminal ul,1) P = q := by
    rw [exactP, distinctTerminalContacts _ neqLR, ← terminalMeet_eq_address]
    exact uLR
  have pRL : addressMeet U.after.skeleton P (U.after.skeleton.terminal ul,1) = q := by
    rw [exactP, distinctTerminalContacts _ neqLR.symm, ← terminalMeet_eq_address]
    exact uRL
  have pFR : addressMeet U.after.skeleton (U.after.skeleton.terminal uf,1) P = q := by
    rw [exactP, distinctTerminalContacts _ neqFR, ← terminalMeet_eq_address]
    exact uFR
  have pRF : addressMeet U.after.skeleton P (U.after.skeleton.terminal uf,1) = q := by
    rw [exactP, distinctTerminalContacts _ neqFR.symm, ← terminalMeet_eq_address]
    exact uRF
  have pRR := sameTerminalContact U.after.skeleton ur z₂
  let eU := Equiv.ofBijective (oldFreshNativeLabel U) (oldFreshNativeLabel_bijective U old₁ fresh₁)
  let eV := Equiv.ofBijective (oldFreshNativeLabel V) (oldFreshNativeLabel_bijective V old₂ fresh₂)
  let e := (demoLabelInput.trans (Equiv.sumCongr eU (Equiv.refl Unit))).trans eV
  have e0 : e 0 = V.keep.spin ul := rfl
  have e1 : e 1 = V.keep.spin uf := rfl
  have e2 : e 2 = V.keep.spin ur := rfl
  have e3 : e 3 = V.second := rfl
  have a0 : e 0 = X.original 0 := e0
  have a2 : e 2 = X.original 1 := e2
  have af : (e 0,e 1) = X.first := by
    change (e 0,e 1) = (V.keep.spin U.first,V.keep.spin U.second)
    rw [e0,e1,old₁]
  have as' : (e 2,e 3) = X.second := by
    change (e 2,e 3) = (V.first,V.second)
    rw [e2,e3,old₂]
  have hV0 := terminalMeet_oldFresh V hP loc₂ fresh₂ ul
  have hV1 := terminalMeet_oldFresh V hP loc₂ fresh₂ uf
  have hV2 := terminalMeet_oldFresh V hP loc₂ fresh₂ ur
  have matrix (i j : Fin 4) : pairMeet X.history.original (e i,e j) =
      if i = j then 1 else if i < 2 ∧ j < 2 then z₁
      else if 2 ≤ i ∧ 2 ≤ j then z₂ else q := by
    change pairMeet V.after.original (e i,e j) = _
    have retained (a b : Fin U.arity) (z : Level) (h : terminalMeet U.after a b = z) :
        pairMeet V.after.original (V.keep.spin a,V.keep.spin b) = z :=
      (pairMeet_keep V a b).trans ((pairMeet_terminal U.after a b).trans h)
    have freshRight (a : Fin U.arity) (z : Level)
        (h : terminalMeet V.after (V.keep.spin a) V.second = z) :
        pairMeet V.after.original (V.keep.spin a,V.second) = z :=
      (pairMeet_terminal V.after _ _).trans h
    have freshLeft (a : Fin U.arity) (z : Level)
        (h : terminalMeet V.after V.second (V.keep.spin a) = z) :
        pairMeet V.after.original (V.second,V.keep.spin a) = z :=
      (pairMeet_terminal V.after _ _).trans h
    have diagonal (a : Fin V.arity) : pairMeet V.after.original (a,a) = 1 :=
      (pairMeet_terminal V.after a a).trans (terminalMeet_self V.after a)
    fin_cases i <;> fin_cases j <;> norm_num
    all_goals first
      | exact diagonal _
      | exact retained _ _ _ uLF
      | exact retained _ _ _ uFL
      | exact retained _ _ _ uLR
      | exact retained _ _ _ uRL
      | exact retained _ _ _ uFR
      | exact retained _ _ _ uRF
      | exact freshRight _ _ (hV0.1.trans pLR)
      | exact freshRight _ _ (hV1.1.trans pFR)
      | exact freshRight _ _ (hV2.1.trans (exactP.symm ▸ pRR.2))
      | exact freshLeft _ _ (hV0.2.trans pRL)
      | exact freshLeft _ _ (hV1.2.trans pRF)
      | exact freshLeft _ _ (hV2.2.trans (exactP.symm ▸ pRR.1))
  have vLevels (j : Fin (U.after.vertices+1)) :
      U.after.skeleton.level j = 0 ∨ U.after.skeleton.level j = q ∨
        U.after.skeleton.level j = z₁ ∨ U.after.skeleton.level j = 1 := by
    rcases appendVertexCases U loc₁ only₁ j with ⟨i,rfl⟩ | rfl | rfl
    · rw [keptLevel]
      rcases seedLevels i with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl siteLevel₁))
    · exact Or.inr (Or.inr (Or.inr (U.after.skeleton.ends _)))
  have uniqU₁ (j : Fin (U.after.vertices+1)) (hj : U.after.skeleton.level j = z₁) : j = site₁ := by
    rcases appendVertexCases U loc₁ only₁ j with ⟨i,rfl⟩ | h | rfl
    · rw [keptLevel] at hj
      rcases seedLevels i with h | h | h
      · exact ((hq.trans h₁).ne' (hj.symm.trans h)).elim
      · exact (h₁.ne' (hj.symm.trans h)).elim
      · exact (hz₁.ne (hj.symm.trans h)).elim
    · exact h
    · exact (hz₁.ne (hj.symm.trans (U.after.skeleton.ends _))).elim
  have uniqV₁ (j : Fin (V.after.vertices+1)) (hj : V.after.skeleton.level j = z₁) :
      j = V.keep.vertex site₁ := by
    rcases appendVertexCases V loc₂ only₂ j with ⟨i,rfl⟩ | rfl | rfl
    · rw [keptLevel] at hj
      rw [uniqU₁ i hj]
    · exact (h₁₂.ne (hj.symm.trans siteLevel₂)).elim
    · exact (hz₁.ne (hj.symm.trans (V.after.skeleton.ends _))).elim
  have uniqV₂ (j : Fin (V.after.vertices+1)) (hj : V.after.skeleton.level j = z₂) :
      j = site₂ := by
    rcases appendVertexCases V loc₂ only₂ j with ⟨i,rfl⟩ | h | rfl
    · rw [keptLevel] at hj
      rcases vLevels i with h | h | h | h
      · exact ((hq.trans hq₂).ne' (hj.symm.trans h)).elim
      · exact (hq₂.ne' (hj.symm.trans h)).elim
      · exact (h₁₂.ne' (hj.symm.trans h)).elim
      · exact (h₂.ne (hj.symm.trans h)).elim
    · exact h
    · exact (h₂.ne (hj.symm.trans (V.after.skeleton.ends _))).elim
  have tag₁ : X.history.testedVertex X.first = V.keep.vertex site₁ := by
    rw [← af]
    apply testedVertex_of_unique _ _ _ _ z₁ _ uniqV₁
    have h := matrix 0 1
    change pairMeet V.after.original (e 0,e 1) = z₁ at h
    exact h
  have tag₂ : X.history.testedVertex X.second = site₂ := by
    rw [← as']
    apply testedVertex_of_unique _ _ _ _ z₂ _ uniqV₂
    have h := matrix 2 3
    change pairMeet V.after.original (e 2,e 3) = z₂ at h
    exact h
  have nextU : U.after.nextMark = 3 := by rw [marks₁.1, seed.2.2]
  have tagsU : U.after.marks =
      [⟨0,none,U.keep.vertex fork⟩,⟨1,some r₁,site₁⟩] := by
    rw [marks₁.2, marksH, seed.2.2]
    rfl
  have tagsV : V.after.marks =
      [⟨0,none,V.keep.vertex (U.keep.vertex fork)⟩,
        ⟨1,some r₁,V.keep.vertex site₁⟩,⟨3,some r₂,site₂⟩] := by
    rw [marks₂.2, tagsU, nextU]
    rfl
  have qV : V.after.skeleton.level (V.keep.vertex (U.keep.vertex fork)) = q := by
    rw [keptLevel, keptLevel, forkLevel]
  have z₁V : V.after.skeleton.level (V.keep.vertex site₁) = z₁ :=
    (keptLevel V.keep site₁).trans siteLevel₁
  have nq₁ : V.keep.vertex (U.keep.vertex fork) ≠ V.keep.vertex site₁ :=
    fun h => h₁.ne (qV.symm.trans ((congrArg V.after.skeleton.level h).trans z₁V))
  have nq₂ : V.keep.vertex (U.keep.vertex fork) ≠ site₂ :=
    fun h => hq₂.ne (qV.symm.trans ((congrArg V.after.skeleton.level h).trans siteLevel₂))
  have n₁₂ : V.keep.vertex site₁ ≠ site₂ :=
    fun h => h₁₂.ne (z₁V.symm.trans ((congrArg V.after.skeleton.level h).trans siteLevel₂))
  obtain ⟨draw₁,draw₂⟩ := testedOrigins_of_three X.history X.first X.second
    _ _ _ r₁ r₂ tagsV tag₁ tag₂ nq₁ nq₂ n₁₂
  exact ⟨e,a0,a2,af,as',matrix,draw₁,draw₂,hu,hv⟩

end SKUpper.Route
