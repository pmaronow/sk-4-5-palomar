module
public import SKUpper.Definitions.Grafts
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Assemblies.III.SingleForkRestoredBindingV4
public import SKUpper.Assemblies.III.SingleForkRealizedQuadraticV4
public import SKUpper.MarkedAdapters.SingleForkRealizedSectionsV4
public import SKUpper.Marked.TwoAppends
import SKUpper.Assemblies.VI.ReservedCanonicalAppendMarksV11
import SKUpper.Assemblies.VI.ReservedCanonicalPhysicalObservationV10

noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical BigOperators

namespace SKUpper

private def forkSide (i : Fin 2) : List FieldStep :=
  [.advance, if i = 0 then .left else .right]

private theorem forkSide_depth (i : Fin 2) :
    fieldNodeDepth singleForkTree (forkSide i) = some 1 := by
  fin_cases i <;> decide

private theorem forkSide_terminal (i : Fin 2) :
    terminalNode singleForkTree (singleForkLabels i) = forkSide i ++ [.advance] := by
  fin_cases i <;> decide

private theorem forkPath_cases (p : List FieldStep) (d : ℕ)
    (hp : fieldNodeDepth singleForkTree p = some d) :
    p = [] ∨ p = [.advance] ∨ (∃ i, p = forkSide i) ∨
      ∃ i, p = terminalNode singleForkTree (singleForkLabels i) := by
  rcases p with _ | ⟨a,p⟩
  · exact Or.inl rfl
  cases a <;> simp only [singleForkTree, fieldNodeDepth] at hp <;> try contradiction
  rcases p with _ | ⟨b,p⟩
  · exact Or.inr (Or.inl rfl)
  cases b <;> simp only [fieldNodeDepth] at hp <;> try contradiction
  · rcases p with _ | ⟨c,p⟩
    · exact Or.inr (Or.inr (Or.inl ⟨0,rfl⟩))
    cases c <;> simp only [fieldNodeDepth] at hp <;> try contradiction
    cases p with
    | nil => exact Or.inr (Or.inr (Or.inr ⟨0,rfl⟩))
    | cons s p => simp [fieldNodeDepth] at hp
  · rcases p with _ | ⟨c,p⟩
    · exact Or.inr (Or.inr (Or.inl ⟨1,rfl⟩))
    cases c <;> simp only [fieldNodeDepth] at hp <;> try contradiction
    cases p with
    | nil => exact Or.inr (Or.inr (Or.inr ⟨1,rfl⟩))
    | cons s p => simp [fieldNodeDepth] at hp

private theorem forkMark_singleton {H : HistoryTree 2}
    (mark : NamedOriginalFork H 0 [.advance]) (next : H.nextMark = 1) :
    ∃ v, H.marks = [⟨0, none, v⟩] ∧
      H.contraction.point [.advance] = (v, H.skeleton.level v) := by
  obtain ⟨M, hM, hn, hr, hp⟩ := mark
  have only (a : HistoryMark H.vertices) (ha : a ∈ H.marks) : a = M := by
    apply H.marksNamed a ha M hM
    have hb := H.marksBelow a ha
    omega
  have hlist : H.marks = [M] := by
    generalize he : H.marks = marks at *
    have hnd : marks.Nodup := he ▸ H.marksNodup
    rcases marks with _ | ⟨a, rest⟩
    · simp at hM
    have ha := only a (by simp)
    subst a
    cases rest with
    | nil => rfl
    | cons b rest =>
      have hb := only b (by simp)
      subst b
      simp at hnd
  refine ⟨M.vertex, hlist.trans (congrArg (fun m => [m]) ?_), hp⟩
  cases M
  congr

private theorem forkSkeleton_shape (terminalLaw : SameOriginalTerminalStatement)
    {q : Level} (hq : 0 < q) (h1 : q < 1) (H : HistoryTree 2)
    (original : IsSingleForkOriginal q H.original) (v : Fin (H.vertices+1))
    (locate : H.contraction.point [.advance] = (v, H.skeleton.level v)) :
    H.skeleton.level v = q ∧ H.skeleton.parent v = 0 ∧
      Function.Injective H.skeleton.terminal ∧
      (∀ i, H.skeleton.parent (H.skeleton.terminal i) = v) ∧
      ∀ j, j = 0 ∨ j = v ∨ ∃ i, j = H.skeleton.terminal i := by
  obtain ⟨hs, hG⟩ := original
  have time (d : ℕ) : H.original.level d = singleForkSchedule q d := by rw [hG]
  have rootDepth : fieldNodeDepth H.original.tree [] = some 2 := by rw [hG]; rfl
  have forkDepth : fieldNodeDepth H.original.tree [.advance] = some 1 := by rw [hG]; rfl
  have hv : H.skeleton.level v = q := by
    simpa only [locate,time,singleForkSchedule] using (H.contraction.location _ _ forkDepth).2
  have rootParent : H.skeleton.parent v = 0 := by
    have h := H.contraction.edge [] .advance 2 1 rootDepth forkDepth
    have ne : H.original.level 2 ≠ H.original.level 1 := by simpa [time,singleForkSchedule] using hq.ne
    simp only [ite_eq_right ne, List.nil_append, H.contraction.root, locate] at h
    rcases h.2 with eq | he
    · exact (hq.ne' (hv.symm.trans ((congrArg H.skeleton.level eq).symm.trans H.skeleton.rootLevel))).elim
    · exact he.2.2
  have sideDepth (i : Fin 2) : fieldNodeDepth H.original.tree (forkSide i) = some 1 := by
    rw [hG]
    exact forkSide_depth i
  have sidePoint (i : Fin 2) : H.contraction.point (forkSide i) = (v, H.skeleton.level v) := by
    have h := H.contraction.edge [.advance] (if i = 0 then .left else .right) 1 1 forkDepth (sideDepth i)
    rw [ite_eq_left rfl] at h
    simpa only [forkSide, List.cons_append, List.nil_append, locate] using h
  have terminalPath (i : Fin 2) :
      terminalNode H.original.tree (H.original.labels i) = forkSide i ++ [.advance] := by
    rw [hG]
    exact forkSide_terminal i
  have distinct : Function.Injective H.skeleton.terminal := by
    intro i j e
    by_contra ne
    have h := terminalLaw _ _ H.skeleton H.original ⟨H.contraction⟩ i j
    have hm : meetLevel H.original.level (H.original.labels i) (H.original.labels j) = q := by
      rw [hG]
      fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | rfl
    rw [hm, e] at h
    exact h1.ne (h.trans (by simp [addressMeet]))
  refine ⟨hv, rootParent, distinct, ?_, ?_⟩
  · intro i
    have hterm : fieldNodeDepth H.original.tree (forkSide i ++ [.advance]) = some 0 := by
      rw [← terminalPath]
      exact Marked.fieldNodeDepth_terminalNode _ _
    have ne : H.original.level 1 ≠ H.original.level 0 := by simpa [time,singleForkSchedule] using h1.ne
    have h := H.contraction.edge (forkSide i) .advance 1 0 (sideDepth i) hterm
    rw [ite_eq_right ne, ← terminalPath, H.contraction.terminals, sidePoint] at h
    rcases h.2 with eq | he
    · exact (h1.ne (hv.symm.trans ((congrArg H.skeleton.level eq).trans (H.skeleton.ends i)))).elim
    · exact he.2.2
  · intro j
    obtain ⟨p,d,hp,point⟩ := H.contraction.onto j
    have hp' : fieldNodeDepth singleForkTree p = some d := by rw [hG] at hp; exact hp
    rcases forkPath_cases p d hp' with rfl | rfl | ⟨i,rfl⟩ | ⟨i,eq⟩
    · exact Or.inl (congrArg Prod.fst (point.symm.trans H.contraction.root))
    · exact Or.inr (Or.inl (congrArg Prod.fst (point.symm.trans locate)))
    · exact Or.inr (Or.inl (congrArg Prod.fst (point.symm.trans (sidePoint i))))
    · have ep : p = terminalNode H.original.tree (H.original.labels i) := by rwa [hG]
      rw [ep,H.contraction.terminals] at point
      exact Or.inr (Or.inr ⟨i, congrArg Prod.fst point.symm⟩)

private theorem forkVertexEquiv {v k : ℕ} (T : MarkedSkeleton v k) {q : Level}
    (hq : 0 < q) (h1 : q < 1) (a : Fin (v+1)) (ha : T.level a = q)
    (inj : Function.Injective T.terminal)
    (cover : ∀ j, j = 0 ∨ j = a ∨ ∃ i, j = T.terminal i) :
    ∃ e : Bool ⊕ Fin k ≃ Fin (v+1),
      e (.inl false) = 0 ∧ e (.inl true) = a ∧ ∀ i, e (.inr i) = T.terminal i := by
  let f : Bool ⊕ Fin k → Fin (v+1) := Sum.elim (fun b => if b then a else 0) T.terminal
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩, rfl, rfl, fun _ => rfl⟩
  · intro x y eq
    have lev := congrArg T.level eq
    have hn : (0 : Level) ≠ 1 := by norm_num
    rcases x with (b|b)|i <;> rcases y with (c|c)|j
    all_goals first | rfl | exact congrArg Sum.inr (inj eq) |
      (simp only [f, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true,
        T.rootLevel, T.ends, ha] at lev
       exact (by first | exact hq.ne' lev | exact hq.ne lev | exact h1.ne lev |
         exact h1.ne' lev | exact hn lev | exact hn lev.symm : False).elim)
  · intro j
    rcases cover j with rfl | rfl | ⟨i,rfl⟩
    · exact ⟨.inl false,rfl⟩
    · exact ⟨.inl true,rfl⟩
    · exact ⟨.inr i,rfl⟩

private theorem forkBase_relabel (terminalLaw : SameOriginalTerminalStatement)
    {D : Trial} {q : Level} (hq : 0 < q) (h1 : q < 1) (A B : singleForkAppendsChoice D q) :
    ∃ R : ReservedSkeletonRelabelV7 A.val.base.skeleton B.val.base.skeleton,
      (∀ i, R.spin i = i) ∧ ReservedMatchedMarksV11 true R := by
  let H := A.val.base
  let J := B.val.base
  obtain ⟨a,am,al⟩ := forkMark_singleton A.property.2.1 A.property.2.2
  obtain ⟨b,bm,bl⟩ := forkMark_singleton B.property.2.1 B.property.2.2
  obtain ⟨ha,pa,ia,ta,ca⟩ := forkSkeleton_shape terminalLaw hq h1 H A.property.1 a al
  obtain ⟨hb,pb,ib,tb,cb⟩ := forkSkeleton_shape terminalLaw hq h1 J B.property.1 b bl
  obtain ⟨e,er,ea,et⟩ := forkVertexEquiv H.skeleton hq h1 a ha ia ca
  obtain ⟨f,fr,fb,ft⟩ := forkVertexEquiv J.skeleton hq h1 b hb ib cb
  let V := e.symm.trans f
  have same (x : Bool ⊕ Fin 2) : V (e x) = f x := by simp [V]
  have root : V 0 = 0 := by simpa only [er,fr] using same (.inl false)
  have fork : V a = b := by simpa only [ea,fb] using same (.inl true)
  have term (i : Fin 2) : V (H.skeleton.terminal i) = J.skeleton.terminal i := by
    simpa only [et,ft] using same (.inr i)
  let R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton :=
    ⟨V,Equiv.refl _,root,by
      intro j
      rcases ca j with rfl | rfl | ⟨i,rfl⟩
      · rw [H.skeleton.rootParent,root,J.skeleton.rootParent]
      · rw [pa,root,fork,pb]
      · rw [ta,fork,term,tb],
      by
        intro j
        rcases ca j with rfl | rfl | ⟨i,rfl⟩
        · rw [root,H.skeleton.rootLevel,J.skeleton.rootLevel]
        · rw [fork,ha,hb]
        · rw [term,H.skeleton.ends,J.skeleton.ends],
      term⟩
  refine ⟨R, fun _ => rfl, ?_⟩
  intro j
  change reservedMarkFindV11 true H.marks j = reservedMarkFindV11 true J.marks (V j)
  rw [am,bm,← fork]
  by_cases h : a = j <;>
    simp [reservedMarkFindV11, h, reservedMarkCodeV11, reservedOriginCodeV11]

private theorem withinMoveIntegral_relabel {D : Trial} {k l : ℕ} {H : HistoryTree k}
    {J : HistoryTree l} (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton)
    (F : WithinMove J.vertices l → ℝ) :
    withinMoveIntegral (D := D) H (F ∘ WithinMove.mapNamesV6 R.spin R.rankEquiv) =
      withinMoveIntegral (D := D) J F := by
  let μ := addressRankMeasure D H.skeleton
  let ν := addressRankMeasure D J.skeleton
  let e : Fin (H.vertices+1) ≃ᵐ Fin (J.vertices+1) :=
    ⟨R.vertex, measurable_of_finite _, measurable_of_finite _⟩
  let r := e.sumCongr (e.prodCongr (MeasurableEquiv.refl ℝ))
  have pull (f : AddressChoice J.vertices → ℝ) :
      (∫ a, f (R.rankEquiv a) ∂μ) = ∫ a, f a ∂ν := by
    rw [show ν = μ.map r from (R.addressRankMeasure_map D).symm]
    exact (integral_map_equiv r f).symm
  let P := withinMoveReadoutV6 F
  have tests :
      withinMoveReadoutV6 (F ∘ WithinMove.mapNamesV6 R.spin R.rankEquiv) =
        P.pullNamesV6 R.spin R.rankEquiv := by
    have pairs (i j : Fin k) :
        (if h : i ≠ j then (F ∘ WithinMove.mapNamesV6 R.spin R.rankEquiv) (.oldPair i j h) else 0) =
          if h : R.spin i ≠ R.spin j then F (.oldPair (R.spin i) (R.spin j) h) else 0 := by
      by_cases h : i = j
      · subst j
        simp
      · have hh : R.spin i ≠ R.spin j := fun eq => h (R.spin.injective eq)
        simp only [dite_eq_left h, dite_eq_left hh, Function.comp_apply, WithinMove.mapNamesV6]
    simp only [P, withinMoveReadoutV6, RankedSourceTests.pullNamesV6]
    rw [funext fun i => funext (pairs i)]
    rfl
  change rankedSourceEvaluation D H.skeleton
    (withinMoveReadoutV6 (F ∘ WithinMove.mapNamesV6 R.spin R.rankEquiv)) = _
  rw [tests]
  change rankedSourceEvaluation D H.skeleton (P.pullNamesV6 R.spin R.rankEquiv) =
    rankedSourceEvaluation D J.skeleton P
  have pairs :
      (∑ i, ∑ j, if i = j then 0 else P.oldPair (R.spin i) (R.spin j)) =
        ∑ i, ∑ j, if i = j then 0 else P.oldPair i j := by
    calc
      _ = ∑ i, ∑ j : Fin l, if R.spin i = j then 0 else P.oldPair (R.spin i) j := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [R.spin.apply_eq_iff_eq] using
          (Equiv.sum_comp R.spin (fun j => if R.spin i = j then 0 else P.oldPair (R.spin i) j))
      _ = _ := Equiv.sum_comp R.spin (fun i => ∑ j, if i = j then 0 else P.oldPair i j)
  have fresh :
      (∑ i, ∫ a, P.oldFresh (R.spin i) (R.rankEquiv a) ∂μ) =
        ∑ i, ∫ a, P.oldFresh i a ∂ν := by
    simp_rw [pull (P.oldFresh _)]
    exact Equiv.sum_comp R.spin (fun i => ∫ a, P.oldFresh i a ∂ν)
  have separate :
      (∫ a, (∫ b, P.separate (R.rankEquiv a) (R.rankEquiv b) ∂μ) ∂μ) =
        ∫ a, (∫ b, P.separate a b ∂ν) ∂ν := by
    simp_rw [pull (P.separate _)]
    exact pull (fun a => ∫ b, P.separate a b ∂ν)
  have same :
      (∫ a, cdf D (choiceAddress D H.skeleton a).2 * P.same (R.rankEquiv a) ∂μ) =
        ∫ a, cdf D (choiceAddress D J.skeleton a).2 * P.same a ∂ν := by
    simp_rw [R.rankLevel D]
    exact pull (fun a => cdf D (choiceAddress D J.skeleton a).2 * P.same a)
  have branch :
      (∫ a, (∫ w in {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w},
        P.branch (R.rankEquiv a) w ∂freeRanks D.s) ∂μ) =
        ∫ a, (∫ w in {w | (choiceAddress D J.skeleton a).2 < freeQuantile D w},
          P.branch a w ∂freeRanks D.s) ∂ν := by
    simp_rw [R.rankLevel D]
    exact pull (fun a => ∫ w in {w | (choiceAddress D J.skeleton a).2 < freeQuantile D w},
      P.branch a w ∂freeRanks D.s)
  dsimp only [μ,ν] at fresh separate same branch
  simp only [rankedSourceEvaluation, RankedSourceTests.pullNamesV6, Function.comp_apply,
    pairs, fresh, separate, same, branch]

private structure ForkSummandRelabel {H J : HistoryTree 2}
    (X : ConnectedSummand H) (Y : ConnectedSummand J) where
  spin : Fin X.arity ≃ Fin Y.arity
  original : ∀ i, spin (X.original i) = Y.original i
  first : (spin X.first.1, spin X.first.2) = Y.first
  second : (spin X.second.1, spin X.second.2) = Y.second
  meets : ∀ i j, pairMeet X.history.original (i,j) = pairMeet Y.history.original (spin i,spin j)
  firstOrigin : X.history.testedOrigin X.first = Y.history.testedOrigin Y.first
  secondOrigin : X.history.testedOrigin X.second = Y.history.testedOrigin Y.second
  secondDistinct : Y.second.1 ≠ Y.second.2

private theorem forkIntegral_relabel {D : Trial} (A B : ConnectedAppends D 2)
    (terminalLaw : SameOriginalTerminalStatement)
    (R : ReservedSkeletonRelabelV7 A.base.skeleton B.base.skeleton)
    (names : ∀ i, R.spin i = i) (marks : ReservedMatchedMarksV11 true R)
    (next : A.base.nextMark = B.base.nextMark)
    (F : ConnectedSummand A.base → ℝ) (G : ConnectedSummand B.base → ℝ)
    (agree : ∀ X Y, ForkSummandRelabel X Y → F X = G Y) :
    A.integral (fun u v => F (A.summand u v)) = B.integral (fun u v => G (B.summand u v)) := by
  unfold ConnectedAppends.integral
  rw [← withinMoveIntegral_relabel R]
  apply ReservedWithinMoveAEV6.integral_congr
  apply (reservedWithinMove_ae_legalV9 D A.base (by decide)).mono
  intro u hu
  let u' := u.mapNamesV6 R.spin R.rankEquiv
  let first := reservedCanonicalMoveRelabelV9 R A.first B.first A.firstGeometry B.firstGeometry u hu
  change withinMoveIntegral (D := D) (u.apply A.first).after (fun v => F (A.summand u v)) =
    withinMoveIntegral (D := D) (u'.apply B.first).after (fun v => G (B.summand u' v))
  rw [← withinMoveIntegral_relabel first.geometry]
  apply ReservedWithinMoveAEV6.integral_congr
  have pos : 0 < (u.apply A.first).arity := Nat.zero_lt_of_lt (u.apply A.first).first.isLt
  apply (reservedWithinMove_ae_legalV9 D (u.apply A.first).after pos).mono
  intro v hv
  let v' := v.mapNamesV6 first.geometry.spin first.geometry.rankEquiv
  let final := reservedCanonicalMoveRelabelV9 first.geometry (A.second u) (B.second u')
    (A.secondGeometry u) (B.secondGeometry u') v hv
  let X := A.summand u v
  let Y := B.summand u' v'
  let E : ReservedSkeletonRelabelV7 X.history.skeleton Y.history.skeleton := final.geometry
  have old (i : Fin 2) : E.spin (X.original i) = Y.original i := by
    change final.geometry.spin ((v.apply (A.second u)).keep.spin ((u.apply A.first).keep.spin i)) = _
    rw [final.keepSpin, first.keepSpin, names]
    rfl
  have pair₁ : (E.spin X.first.1, E.spin X.first.2) = Y.first :=
    Prod.ext ((final.keepSpin _).trans (congrArg (v'.apply (B.second u')).keep.spin first.first))
      ((final.keepSpin _).trans (congrArg (v'.apply (B.second u')).keep.spin first.second))
  have pair₂ : (E.spin X.second.1, E.spin X.second.2) = Y.second := Prod.ext final.first final.second
  have meet (i j : Fin X.arity) :
      pairMeet X.history.original (i,j) = pairMeet Y.history.original (E.spin i,E.spin j) := by
    have h := E.addressMeet_eq (X.history.skeleton.terminal i,1) (X.history.skeleton.terminal j,1)
    change addressMeet Y.history.skeleton (E.vertex (X.history.skeleton.terminal i),1)
      (E.vertex (X.history.skeleton.terminal j),1) = _ at h
    rw [E.terminal, E.terminal] at h
    exact (terminalLaw _ _ _ _ ⟨X.history.contraction⟩ i j).trans
      (h.symm.trans (terminalLaw _ _ _ _ ⟨Y.history.contraction⟩ (E.spin i) (E.spin j)).symm)
  have marks₁ := reservedCanonicalAppendMarksV11 R A.first B.first A.firstGeometry
    B.firstGeometry true marks next u hu first
  have marks₂ : ReservedMatchedMarksV11 true E :=
    (reservedCanonicalAppendMarksV11 first.geometry (A.second u) (B.second u') (A.secondGeometry u)
      (B.secondGeometry u') true marks₁.1 marks₁.2 v hv final).1
  have origin (a : Fin X.arity × Fin X.arity) :
      X.history.testedOrigin a = Y.history.testedOrigin (E.spin a.1,E.spin a.2) := by
    have code (o : TestedOrigin) : reservedOriginCodeV11 true o = o := by cases o <;> rfl
    rw [← code (X.history.testedOrigin a), ← code (Y.history.testedOrigin _),
      reservedTestedOrigin_codeV11, reservedTestedOrigin_codeV11,
      ← E.testedVertex_eq (H := X.history) (J := Y.history) a.1 a.2]
    exact congrArg (fun o => o.getD .unmarked) (marks₂ _)
  change F X = G Y
  exact agree X Y ⟨E.spin, old, pair₁, pair₂, meet,
    (origin X.first).trans (congrArg Y.history.testedOrigin pair₁),
    (origin X.second).trans (congrArg Y.history.testedOrigin pair₂),
    (v'.apply (B.second u')).distinct⟩

private theorem scalarRow_admissible (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) : AdmissibleRow (responseScalarRow D) := by
  refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, mass.2.1,
    fun _ => le_rfl, fun _ => ?_⟩
  have hL : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
  refine ⟨by simp [responseScalarRow], fun _ _ h => mul_le_mul_of_nonneg_left h clock.2.2.1.le, ?_⟩
  exact ⟨_, (lipschitzWith_smul (β := ℝ) (scalarSpeed D)).comp hL⟩

private def scalarOriginal (D : Trial) (clock : VarianceClockGeometry D)
    {k : ℕ} (G : OriginalTree k) : OriginalTree k :=
  { G with
    level := varianceMap D ∘ G.level
    schedule := ⟨clock.2.2.2.2.1.monotone.comp_antitone G.schedule.1,
      by rw [Function.comp_apply, G.schedule.2.1, clock.2.2.2.2.2.2.1],
      by rw [Function.comp_apply, G.schedule.2.2, clock.2.2.2.2.2.1]⟩ }

private def readSpins {m k : ℕ} (G : OriginalTree k) (z : Marked.RawSample m G.tree) :
    Fin k → Configuration m :=
  fun i => spinAt (E := VectorBrownianSample m) (G.labels i) z.2

private theorem measurable_readSpins {m k : ℕ} (G : OriginalTree k) :
    Measurable (readSpins (m := m) G) :=
  Measurable.of_eval fun i => (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd

namespace ForkSummandRelabel

variable {H J : HistoryTree 2} {X : ConnectedSummand H} {Y : ConnectedSummand J}
  (M : ForkSummandRelabel X Y)

private theorem pair (b : Fin 3) :
    (M.spin (X.pair 0 1 b).1, M.spin (X.pair 0 1 b).2) = Y.pair 0 1 b := by
  fin_cases b
  · exact Prod.ext (M.original 0) (M.original 1)
  · exact M.first
  · exact M.second

private theorem pairMeet_eq {a : Fin X.arity × Fin X.arity} {b : Fin Y.arity × Fin Y.arity}
    (h : (M.spin a.1,M.spin a.2) = b) :
    pairMeet X.history.original a = pairMeet Y.history.original b :=
  (M.meets a.1 a.2).trans (congrArg (pairMeet Y.history.original) h)

include M in
private theorem scalar_eq (D : Trial) (clock : VarianceClockGeometry D)
    (row : AdmissibleRow (responseScalarRow D)) (marginal : OriginalMarginalStatement) :
    scalarSourceCumulant D X 0 1 = scalarSourceCumulant D Y 0 1 := by
  let R := responseScalarRow D
  let GX := scalarOriginal D clock X.history.original
  let GY := scalarOriginal D clock Y.history.original
  let readY (z : Marked.RawSample 1 GY.tree) (i : Fin X.arity) := readSpins GY z (M.spin i)
  let graft : Graft X.arity :=
    ⟨GY.depth, GY.tree, GY.level, GY.schedule, M.spin.trans GY.labels,
      GY.labels.injective.comp M.spin.injective, GY.labels Y.second.1, GY.labels Y.second.2,
      fun e => M.secondDistinct (GY.labels.injective e),
      fun a => Or.inl ((M.spin.trans GY.labels).surjective a)⟩
  have law : (rawLaw R GX.level GX.tree).map (readSpins (m := 1) GX) =
      (rawLaw R GY.level GY.tree).map readY :=
    marginal 1 X.arity R row GX graft (Nat.zero_lt_of_lt (X.original 0).isLt)
      (fun i j => congrArg (varianceMap D) (M.meets i j))
  have readY_meas : Measurable readY :=
    Measurable.of_eval fun i => (measurable_observationLeafSpin GY.tree (GY.labels (M.spin i))).comp
      measurable_snd
  have moment (B : Finset (Fin 3)) : scalarPairMoment D X 0 1 B = scalarPairMoment D Y 0 1 B := by
    let test (σ : Fin X.arity → Configuration 1) :=
      ∏ b ∈ B, Paper.spinSign (σ (X.pair 0 1 b).1 0) * Paper.spinSign (σ (X.pair 0 1 b).2 0)
    have ht : Measurable test := measurable_of_finite _
    calc
      _ = ∫ s, test s ∂(rawLaw R GX.level GX.tree).map (readSpins (m := 1) GX) :=
        (integral_map (measurable_readSpins GX).aemeasurable ht.aestronglyMeasurable).symm
      _ = ∫ z, test (readY z) ∂rawLaw R GY.level GY.tree := by
        rw [law, integral_map readY_meas.aemeasurable ht.aestronglyMeasurable]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with z
        dsimp only [test]
        apply Finset.prod_congr rfl
        intro b _
        have left : M.spin (X.pair 0 1 b).1 = (Y.pair 0 1 b).1 := congrArg Prod.fst (M.pair b)
        have right : M.spin (X.pair 0 1 b).2 = (Y.pair 0 1 b).2 := congrArg Prod.snd (M.pair b)
        dsimp only [readY, readSpins]
        rw [left, right]
        rfl
  simp only [scalarSourceCumulant, moment]

private theorem physical_law (D : Trial) :
    (physicalSummandLaw D Y 0 1).map (reservedObservedRelabelV6 M.spin) =
      physicalSummandLaw D X 0 1 := by
  let path {H : HistoryTree 2} (Z : ConnectedSummand H) : Fin 3 → Fin Z.arity :=
    fun i => if i = 0 then Z.original 0 else if i = 1 then Z.first.1 else Z.second.1
  let mark {H : HistoryTree 2} (Z : ConnectedSummand H) : Fin 3 → Level :=
    fun i => if i = 0 then pairMeet Z.history.original (Z.original 0, Z.original 1)
      else if i = 1 then pairMeet Z.history.original Z.first else pairMeet Z.history.original Z.second
  have paths : path Y = M.spin ∘ path X := by
    funext i
    fin_cases i
    · exact (M.original 0).symm
    · exact (congrArg Prod.fst M.first).symm
    · exact (congrArg Prod.fst M.second).symm
  have levels : mark Y = mark X := by
    have h₀ := M.meets (X.original 0) (X.original 1)
    rw [M.original, M.original] at h₀
    have h₁ := M.pairMeet_eq M.first
    have h₂ := M.pairMeet_eq M.second
    funext i
    fin_cases i <;> simp [mark, h₀, h₁, h₂]
  change (observedTreeLaw (physicalRow D) Y.history.original (path Y) (mark Y)).map _ =
    observedTreeLaw (physicalRow D) X.history.original (path X) (mark X)
  rw [paths, levels, observedTreeLaw_namedRelabelV10]
  exact Marked.observedRecordSubdivisionV3 _ _ _ (physicalRow D) (physicalSourceRow_admissible D)
    (reservedObservationOriginalRelabelV10 M.spin Y.history.original) X.history.original
    (fun i j => (M.meets i j).symm) (path X) (mark X)

include M in
private theorem physical_eq (D : Trial) :
    physicalSourceMoment D X 0 1 (fun _ => 1) = physicalSourceMoment D Y 0 1 (fun _ => 1) ∧
    singleForkPhysicalPrefixProduct D X = singleForkPhysicalPrefixProduct D Y := by
  let e : ObservedTreeSample D.N Y.arity 3 ≃ᵐ ObservedTreeSample D.N X.arity 3 :=
    ⟨⟨reservedObservedRelabelV6 M.spin, reservedObservedRelabelV6 M.spin.symm,
      fun z => Prod.ext rfl (Prod.ext (funext fun i => congrArg z.2.1 (M.spin.apply_symm_apply i)) rfl),
      fun z => Prod.ext rfl (Prod.ext (funext fun i => congrArg z.2.1 (M.spin.symm_apply_apply i)) rfl)⟩,
      measurable_reservedObservedRelabelV6 _, measurable_reservedObservedRelabelV6 _⟩
  have pull (f : ObservedTreeSample D.N X.arity 3 → ℝ) :
      (∫ z, f z ∂physicalSummandLaw D X 0 1) =
        ∫ z, f (reservedObservedRelabelV6 M.spin z) ∂physicalSummandLaw D Y 0 1 := by
    rw [← M.physical_law D]
    exact integral_map_equiv e f
  constructor
  · have a₁ : M.spin X.first.1 = Y.first.1 := congrArg Prod.fst M.first
    have a₂ : M.spin X.first.2 = Y.first.2 := congrArg Prod.snd M.first
    have b₁ : M.spin X.second.1 = Y.second.1 := congrArg Prod.fst M.second
    have b₂ : M.spin X.second.2 = Y.second.2 := congrArg Prod.snd M.second
    simp only [physicalSourceMoment, one_mul, pull, physicalRawPair, reservedObservedRelabelV6,
      Function.comp_apply, a₁, a₂, b₁, b₂, M.pairMeet_eq M.first, M.pairMeet_eq M.second]
  · simp only [singleForkPhysicalPrefixProduct, pull, physicalPairPart, reservedObservedRelabelV6,
      M.pairMeet_eq M.first, M.pairMeet_eq M.second]

end ForkSummandRelabel

private inductive BindingTest where
  | full | fresh | original | prefix

private def BindingTest.read (test : BindingTest) (D : Trial) (q : Level)
    {H : HistoryTree 2} (X : ConnectedSummand H) : ℝ :=
  match test with
  | .full => singleForkRawTestV4 (D := D) X
  | .fresh => if singleForkDrawnV4 X then singleForkRawTestV4 (D := D) X else 0
  | .original => if singleForkTaggedV4 q X then singleForkRawTestV4 (D := D) X else 0
  | .prefix => if singleForkTaggedV4 q X then
      scalarSourceCumulant D X 0 1 * singleForkPhysicalPrefixProduct D X else 0

private def BindingTest.value (test : BindingTest) {D : Trial} (q : Level)
    (A : ConnectedAppends D 2) : ℝ :=
  sourcePrefactor D false * A.integral (fun u v => test.read D q (A.summand u v))

private theorem bindingTest_eq {D : Trial} (clock : VarianceClockGeometry D)
    (row : AdmissibleRow (responseScalarRow D)) (terminal : SameOriginalTerminalStatement)
    (marginal : OriginalMarginalStatement) {q : Level} (hq : q ∈ physicalInterior)
    (A B : singleForkAppendsChoice D q) (test : BindingTest) :
    test.value q A.val = test.value q B.val := by
  obtain ⟨R,names,marks⟩ := forkBase_relabel terminal hq.1 hq.2 A B
  have next := A.property.2.2.trans B.property.2.2.symm
  unfold BindingTest.value
  apply congrArg (sourcePrefactor D false * ·)
  apply forkIntegral_relabel A.val B.val terminal R names marks next
  intro X Y M
  have sc := M.scalar_eq D clock row marginal
  obtain ⟨phys,pref⟩ := M.physical_eq D
  have raw : singleForkRawTestV4 (D := D) X = singleForkRawTestV4 (D := D) Y := by
    simp only [singleForkRawTestV4, sc, phys]
  have fresh : singleForkDrawnV4 X = singleForkDrawnV4 Y := by
    simp only [singleForkDrawnV4, M.firstOrigin, M.secondOrigin]
  have tagged : singleForkTaggedV4 q X ↔ singleForkTaggedV4 q Y := by
    simp only [singleForkTaggedV4, atOriginalTag, M.firstOrigin, M.secondOrigin,
      M.pairMeet_eq M.first, M.pairMeet_eq M.second]
  cases test <;> simp only [BindingTest.read, raw, fresh, tagged, sc, pref]

private theorem bindingOriginal_value {D : Trial} (q : Level) (A : ConnectedAppends D 2) :
    BindingTest.original.value q A =
      sourcePrefactor D false * A.integral (fun u v =>
        let X := A.summand u v
        if atOriginalTag X.history X.first q ∧ atOriginalTag X.history X.second q then
          scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 0 1 (fun _ => 1) else 0) := by
  unfold BindingTest.value
  apply congrArg (sourcePrefactor D false * ·)
  apply congrArg A.integral
  funext u v
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

private theorem bindingPrefix_value {D : Trial} (q : Level) (A : ConnectedAppends D 2) :
    BindingTest.prefix.value q A = singleForkTaggedPrefixWith D q A := by
  unfold BindingTest.value singleForkTaggedPrefixWith
  apply congrArg (sourcePrefactor D false * ·)
  apply congrArg A.integral
  funext u v
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

public theorem W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.main :
    SourceRealizationStatement → CompensatedSourcePrunedRecordLawStatement →
    PhysicalSourceEndpointStatement → VarianceMapTransportStatement →
    SingleForkRestoredBindingV4Statement := by
  intro source pruning _endpoint transport D K tag nonordinary hD
  obtain ⟨clock,mass⟩ : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    have h := transport D K tag hD
    cases tag with
    | ordinary => exact (nonordinary rfl).elim
    | hard => exact h
    | middle => exact h
  obtain ⟨S⟩ := singleForkRealizedSourceV4_nonempty source D K tag hD.1 hD.2.1 hD
  let appends (q : Level) := Marked.singleForkRealizedAppendsV4 q S.choices S.realized
  have hne (q : Level) : Nonempty (singleForkAppendsChoice D q) := ⟨appends q⟩
  have compare (q : Level) (hq : q ∈ physicalInterior) (test : BindingTest) :
      test.value q (appends q).val = test.value q (Classical.choice (hne q)).val :=
    bindingTest_eq clock (scalarRow_admissible D clock mass) pruning.2.1 pruning.2.2.2.1
      hq (appends q) (Classical.choice (hne q)) test
  have hval : Measurable (fun q : Level => (q : ℝ)) := measurable_subtype_coe
  have hm : MeasurableSet physicalInterior :=
    (measurableSet_lt measurable_const hval).inter (measurableSet_lt hval measurable_const)
  refine ⟨⟨S, ?_, ?_, ?_, ?_⟩⟩
  · intro q hq
    unfold oneOriginalBothFreshQuadratic
    rw [dite_eq_left (hne q)]
    exact (compare q hq .fresh).symm
  · filter_upwards [ae_restrict_mem hm] with q hq
    unfold oneOriginalQuadratic
    rw [dite_eq_left (hne q)]
    exact compare q hq .full
  · filter_upwards [ae_restrict_mem hm] with q hq
    unfold singleForkFarBothOriginalQuadratic
    rw [dite_eq_left (hne q)]
    exact (compare q hq .original).trans (bindingOriginal_value q _)
  · filter_upwards [ae_restrict_mem hm] with q hq
    unfold singleForkTaggedPrefixQuadratic
    rw [dite_eq_left (hne q)]
    change singleForkTaggedPrefixWith D q (appends q).val =
      singleForkTaggedPrefixWith D q (Classical.choice (hne q)).val
    simpa only [bindingPrefix_value] using compare q hq .prefix

end SKUpper
