module
public import SKUpper.Assemblies.VI.ReservedSkeletonRankRelabelV7
public import SKUpper.Joint.ContractedMeets
import all SKUpper.Marked.GenealogyProtected

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper
open FourPapersCommon FiniteTerminalGenealogy FieldStep ProtectedGenealogy

private theorem nativePrefixZeroV8 {k : ℕ} (H : HistoryTree k)
    (p s : List FieldStep) {j d : ℕ}
    (hp : fieldNodeDepth H.original.tree p = some j)
    (hs : fieldNodeDepth H.original.tree (p ++ s) = some d)
    (same : H.original.level j = H.original.level d) :
    H.contraction.point (p ++ s) = H.contraction.point p := by
  induction s using List.reverseRecOn generalizing d with
  | nil => simp only [List.append_nil]
  | append_singleton s step ih =>
    rw [← List.append_assoc] at hs ⊢
    obtain ⟨e,he,hde⟩ := Marked.fieldNodeDepth_prefix H.original.tree (p ++ s) [step] hs
    obtain ⟨j',hj',hej⟩ := Marked.fieldNodeDepth_prefix H.original.tree p s he
    have eq : j' = j := Option.some.inj (hj'.symm.trans hp)
    subst j'
    have ej : H.original.level j = H.original.level e :=
      le_antisymm (H.original.schedule.1 hej) ((H.original.schedule.1 hde).trans same.symm.le)
    have ed : H.original.level e = H.original.level d := ej.symm.trans same
    have h := H.contraction.edge (p ++ s) step e d he hs
    rw [ite_eq_left ed] at h
    exact h.trans (ih he ej)

private theorem protectedNativeNodesV8 :
    ∀ a : Fin 15,
      ((nodeDepth a).val = 3 ∧ nodePath a = []) ∨
      (((nodeDepth a).val = 1 ∨ (nodeDepth a).val = 2) ∧
        nodePath a = [FieldStep.advance] ++ (nodePath a).drop 1) ∨
      ∃ i : Fin 4, nodePath a = terminalNode protectedTree (protectedLabels i) := by decide

private theorem protectedNativeTerminalStepsV8 (i : Fin 4) :
    ∃ a : Fin 15, fieldNodeDepth protectedTree (nodePath a) = some 1 ∧
      terminalNode protectedTree (protectedLabels i) = nodePath a ++ [FieldStep.advance] := by
  revert i
  decide

private theorem protectedNativeDistinctMeetV8 (i j : Fin 4) (ne : i ≠ j) :
    observationCommonLevel protectedTree (protectedLabels i) (protectedLabels j) = 1 ∨
      observationCommonLevel protectedTree (protectedLabels i) (protectedLabels j) = 2 := by
  revert i j ne
  decide

theorem reservedProtectedTied_verticesV8 {q : Level} (hq : 0 < q) (h1 : q < 1)
    (H : HistoryTree 4) (orig : IsProtectedOriginal q q H.original)
    (early : NamedOriginalFork H 0 [FieldStep.advance]) :
    ∃ v : Fin (H.vertices+1), H.skeleton.level v = q ∧ H.skeleton.parent v = 0 ∧
      Function.Injective H.skeleton.terminal ∧
      (∀ t, H.skeleton.parent (H.skeleton.terminal t) = v) ∧
      (∀ i, i = 0 ∨ i = v ∨ ∃ t, i = H.skeleton.terminal t) := by
  obtain ⟨schedule,hG⟩ := orig
  obtain ⟨mark,_,_,_,hmark⟩ := early
  let v := mark.vertex
  have nativeEarly : fieldNodeDepth H.original.tree [FieldStep.advance] = some 2 := by rw [hG]; rfl
  have nativeRoot : fieldNodeDepth H.original.tree [] = some 3 := by rw [hG]; rfl
  have time (d : ℕ) : H.original.level d = protectedSchedule q q d := by rw [hG]
  have hv : H.skeleton.level v = q := by
    have h := (H.contraction.location [FieldStep.advance] 2 nativeEarly).2
    rw [hmark,time] at h
    exact h
  have internal {p : List FieldStep} {d : ℕ} (hp : fieldNodeDepth H.original.tree p = some d)
      (timeD : d = 1 ∨ d = 2) (pref : [FieldStep.advance] <+: p) :
      H.contraction.point p = (v,H.skeleton.level v) := by
    obtain ⟨s,hs⟩ := pref
    have eq : H.original.level 2 = H.original.level d := by
      rcases timeD with rfl | rfl <;> simp [time,protectedSchedule]
    have hz := nativePrefixZeroV8 H [FieldStep.advance] s nativeEarly (hs ▸ hp) eq
    rw [hs, hmark] at hz
    exact hz
  have parentV : H.skeleton.parent v = 0 := by
    have notSame : H.original.level 3 ≠ H.original.level 2 := by
      rw [time, time]
      exact hq.ne
    have edge := H.contraction.edge [] FieldStep.advance 3 2 nativeRoot nativeEarly
    rw [ite_eq_right notSame, H.contraction.root] at edge
    change samePositiveSegment H.skeleton (0,0) (H.contraction.point [FieldStep.advance]) at edge
    rw [hmark] at edge
    rcases edge.2 with he | hp
    · have contradiction : (0 : Level) = q :=
        H.skeleton.rootLevel.symm.trans ((congrArg H.skeleton.level he).trans hv)
      exact (hq.ne contradiction).elim
    · exact hp.2.2
  have distinct : Function.Injective H.skeleton.terminal := by
    intro i j same
    by_contra ne
    have meet := sameOriginalTerminal_of_contraction H.vertices 4 H.skeleton H.original
      ⟨H.contraction⟩ i j
    rw [same] at meet
    have rhs : addressMeet H.skeleton (H.skeleton.terminal j,1) (H.skeleton.terminal j,1) = 1 := by
      simp [addressMeet]
    rw [rhs] at meet
    have physical : meetLevel H.original.level (H.original.labels i) (H.original.labels j) = q := by
      rw [hG]
      rcases protectedNativeDistinctMeetV8 i j ne with h | h <;>
        change protectedSchedule q q (observationCommonLevel protectedTree (protectedLabels i) (protectedLabels j)) = q <;>
        rw [h] <;> rfl
    exact h1.ne (physical.symm.trans meet)
  have parents (i : Fin 4) : H.skeleton.parent (H.skeleton.terminal i) = v := by
    obtain ⟨a,ha,ht⟩ := protectedNativeTerminalStepsV8 i
    let p := nodePath a
    have hp : fieldNodeDepth H.original.tree p = some 1 := by rw [hG]; exact ha
    have terminalEq : terminalNode H.original.tree (H.original.labels i) = p ++ [FieldStep.advance] := by
      rw [hG]
      exact ht
    have hterminal : fieldNodeDepth H.original.tree (p ++ [FieldStep.advance]) = some 0 := by
      rw [← terminalEq]
      exact Marked.fieldNodeDepth_terminalNode _ _
    have depthEq : (nodeDepth a).val = 1 := Option.some.inj ((nodeDepth_spec a).symm.trans ha)
    have pp : [FieldStep.advance] <+: p := by
      rcases protectedNativeNodesV8 a with h | h | ⟨j,h⟩
      · omega
      · exact ⟨_, h.2.symm⟩
      · rw [h, Marked.fieldNodeDepth_terminalNode] at ha
        contradiction
    have hpp := internal hp (Or.inl rfl) pp
    have hlt : H.original.level 1 ≠ H.original.level 0 := by rw [time, time]; exact h1.ne
    have e := H.contraction.edge p FieldStep.advance 1 0 hp hterminal
    rw [ite_eq_right hlt, hpp, ← terminalEq, H.contraction.terminals] at e
    rcases e.2 with eq | h
    · change v = H.skeleton.terminal i at eq
      have he := H.skeleton.ends i
      rw [← eq, hv] at he
      exact (h1.ne he).elim
    · exact h.2.2
  refine ⟨v,hv,parentV,distinct,parents,?_⟩
  intro i
  obtain ⟨p,d,hp,point⟩ := H.contraction.onto i
  have native : fieldNodeDepth protectedTree p = some d := by rw [hG] at hp; exact hp
  obtain ⟨a,aeq⟩ := nodePath_complete p d native
  have depthEq : (nodeDepth a).val = d := Option.some.inj ((nodeDepth_spec a).symm.trans (aeq.symm ▸ native))
  rcases protectedNativeNodesV8 a with ⟨_,hr⟩ | ⟨h,hs⟩ | ⟨j,hj⟩
  · have eq : p = [] := aeq.symm.trans hr
    rw [eq,H.contraction.root] at point
    exact Or.inl (congrArg Prod.fst point).symm
  · have pref : [FieldStep.advance] <+: p := ⟨_, hs.symm.trans aeq⟩
    have hi := internal hp (depthEq ▸ h) pref
    exact Or.inr (Or.inl (congrArg Prod.fst (point.symm.trans hi)))
  · have peq : p = terminalNode H.original.tree (H.original.labels j) := by
      rw [hG]
      exact aeq.symm.trans hj
    rw [peq,H.contraction.terminals] at point
    exact Or.inr (Or.inr ⟨j,(congrArg Prod.fst point).symm⟩)

private theorem protectedTied_labelVerticesV8 {v : ℕ} (T : MarkedSkeleton v 4) {q : Level}
    (hq : 0 < q) (h1 : q < 1) (c : Fin (v+1)) (hc : T.level c = q)
    (labels : Function.Injective T.terminal)
    (cover : ∀ i, i = 0 ∨ i = c ∨ ∃ t, i = T.terminal t) :
    ∃ e : Bool ⊕ Fin 4 ≃ Fin (v+1),
      e (.inl false) = 0 ∧ e (.inl true) = c ∧ ∀ j, e (.inr j) = T.terminal j := by
  let tag : Bool ⊕ Fin 4 → Fin (v+1) := Sum.elim (fun b => if b then c else 0) T.terminal
  have z : T.level (tag (.inl false)) = 0 := T.rootLevel
  have f : T.level (tag (.inl true)) = q := hc
  have t (i : Fin 4) : T.level (tag (.inr i)) = 1 := T.ends i
  have inj : Function.Injective tag := by
    intro a b e
    have lv := congrArg T.level e
    rcases a with (a|a)|i <;> rcases b with (b|b)|j
    · rfl
    · rw [z,f] at lv
      exact (hq.ne lv).elim
    · rw [z,t] at lv
      exact ((show (0 : Level) < 1 from by norm_num).ne lv).elim
    · rw [f,z] at lv
      exact (hq.ne' lv).elim
    · rfl
    · rw [f,t] at lv
      exact (h1.ne lv).elim
    · rw [t,z] at lv
      exact ((show (0 : Level) < 1 from by norm_num).ne' lv).elim
    · rw [t,f] at lv
      exact (h1.ne' lv).elim
    · exact congrArg Sum.inr (labels e)
  have surj : Function.Surjective tag := by
    intro i
    rcases cover i with rfl | rfl | ⟨j,rfl⟩
    · exact ⟨.inl false,rfl⟩
    · exact ⟨.inl true,rfl⟩
    · exact ⟨.inr j,rfl⟩
  exact ⟨Equiv.ofBijective tag ⟨inj,surj⟩,rfl,rfl,fun _ => rfl⟩

theorem reservedProtectedTiedSkeletonRelabelV8 {D : Trial} {q : Level} (hq : 0 < q) (h1 : q < 1)
    (A B : protectedAppendsChoice D q q) :
    ∃ R : ReservedSkeletonRelabelV7 A.val.base.skeleton B.val.base.skeleton, ∀ i, R.spin i = i := by
  let H := A.val.base
  let J := B.val.base
  obtain ⟨u,hu,hup,huInj,hut,huc⟩ := reservedProtectedTied_verticesV8 hq h1 H A.property.1 A.property.2.1
  obtain ⟨v,hv,hvp,hvInj,hvt,hvc⟩ := reservedProtectedTied_verticesV8 hq h1 J B.property.1 B.property.2.1
  obtain ⟨eH,hroot,hc,hterm⟩ := protectedTied_labelVerticesV8 H.skeleton hq h1 u hu huInj huc
  obtain ⟨eJ,jroot,jc,jterm⟩ := protectedTied_labelVerticesV8 J.skeleton hq h1 v hv hvInj hvc
  let E := eH.symm.trans eJ
  have byTag (a : Bool ⊕ Fin 4) : E (eH a) = eJ a := by simp only [E,Equiv.trans_apply,Equiv.symm_apply_apply]
  have root : E 0 = 0 := by simpa only [hroot,jroot] using byTag (.inl false)
  have split : E u = v := by simpa only [hc,jc] using byTag (.inl true)
  have terminal (t : Fin 4) : E (H.skeleton.terminal t) = J.skeleton.terminal t := by
    simpa only [hterm,jterm] using byTag (.inr t)
  refine ⟨⟨E,Equiv.refl _,root,?_ ,?_,terminal⟩,fun _ => rfl⟩
  · intro i
    rcases huc i with rfl | rfl | ⟨t,rfl⟩
    · rw [H.skeleton.rootParent,root,J.skeleton.rootParent]
    · rw [hup,root,split,hvp]
    · rw [hut,split,terminal,hvt]
  · intro i
    rcases huc i with rfl | rfl | ⟨t,rfl⟩
    · rw [root,H.skeleton.rootLevel,J.skeleton.rootLevel]
    · rw [hu,split,hv]
    · rw [terminal,H.skeleton.ends,J.skeleton.ends]

theorem reservedProtectedTiedMoveTransportV8 {D : Trial} {q : Level} (hq : 0 < q) (h1 : q < 1)
    (A B : protectedAppendsChoice D q q) :
    ∃ M : ReservedMoveTransportV6 D A.val.base B.val.base, ∀ i, M.name i = i := by
  obtain ⟨R, names⟩ := reservedProtectedTiedSkeletonRelabelV8 hq h1 A B
  exact ⟨R.moveTransport,names⟩

end SKUpper
