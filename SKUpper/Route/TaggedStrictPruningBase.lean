module
public import SKUpper.Route.TaggedStrictPruningTopology
public import SKUpper.Assemblies.VI.ReservedProtectedStrictReducedV10
public import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main

@[expose] public section
noncomputable section
open FourPapersCommon
open scoped Classical BigOperators

namespace SKUpper.Route.TaggedStrictPruning

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private structure TwoTerminalCone {k : ℕ} (H : HistoryTree k) (t : Fin (H.vertices+1)) (p : Level) where
  names : Fin 2 ↪ Fin k
  cutLevel : H.skeleton.level t = p
  terminalInjective : Function.Injective H.skeleton.terminal
  parent : ∀ j, H.skeleton.parent (H.skeleton.terminal (names j)) = t
  cover : ∀ v, onAncestry H.skeleton t v → v = t ∨ ∃ j, v = H.skeleton.terminal (names j)

private def TwoTerminalCone.vertexEquiv {k : ℕ} {H : HistoryTree k} {t : Fin (H.vertices+1)}
    {p : Level} (S : TwoTerminalCone H t p) (hp : p < 1) :
    Unit ⊕ Fin 2 ≃ {v // onAncestry H.skeleton t v} := by
  let f : Unit ⊕ Fin 2 → {v // onAncestry H.skeleton t v} := Sum.elim
    (fun _ => ⟨t,Subdivision.ancestry_refl H.skeleton t⟩)
    (fun i => ⟨H.skeleton.terminal (S.names i),by
      have ha := Subdivision.ancestry_parent H.skeleton (H.skeleton.terminal (S.names i))
      rw [S.parent i] at ha
      exact ha⟩)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    have he := congrArg Subtype.val h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subsingleton.elim _ _)
      | inr b =>
        have eq := congrArg H.skeleton.level he
        change H.skeleton.level t = H.skeleton.level (H.skeleton.terminal (S.names b)) at eq
        rw [S.cutLevel,H.skeleton.ends] at eq
        exact (hp.ne eq).elim
    | inr a =>
      cases b with
      | inl b =>
        have eq := congrArg H.skeleton.level he.symm
        change H.skeleton.level t = H.skeleton.level (H.skeleton.terminal (S.names a)) at eq
        rw [S.cutLevel,H.skeleton.ends] at eq
        exact (hp.ne eq).elim
      | inr b => exact congrArg Sum.inr (S.names.injective (S.terminalInjective he))
  · intro ⟨a,ha⟩
    rcases S.cover a ha with rfl | ⟨i,rfl⟩
    · exact ⟨.inl (),rfl⟩
    · exact ⟨.inr i,rfl⟩

private def TwoTerminalCone.spinEquiv {k : ℕ} {H : HistoryTree k} {t : Fin (H.vertices+1)}
    {p : Level} (S : TwoTerminalCone H t p) (hp : p < 1) :
    Fin 2 ≃ {j // onAncestry H.skeleton t (H.skeleton.terminal j)} := by
  let f (i : Fin 2) : {j // onAncestry H.skeleton t (H.skeleton.terminal j)} :=
    ⟨S.names i,(S.vertexEquiv hp (.inr i)).property⟩
  refine Equiv.ofBijective f ⟨fun i j h => S.names.injective (congrArg Subtype.val h),?_⟩
  intro ⟨i,hi⟩
  rcases S.cover (H.skeleton.terminal i) hi with eq | ⟨j,h⟩
  · exact (hp.ne ((S.cutLevel.symm.trans (congrArg H.skeleton.level eq).symm).trans (H.skeleton.ends i))).elim
  · exact ⟨j,Subtype.ext (S.terminalInjective h.symm)⟩

private theorem TwoTerminalCone.codeAncestry {k : ℕ} {H : HistoryTree k} {t : Fin (H.vertices+1)}
    {p : Level} (S : TwoTerminalCone H t p) (hp : p < 1)
    (x y : Unit ⊕ Fin 2) :
    onAncestry H.skeleton (S.vertexEquiv hp x).val (S.vertexEquiv hp y).val ↔
      match x, y with
      | .inl _, _ => True
      | .inr a, .inl _ => False
      | .inr a, .inr b => a = b := by
  rcases x with x|x <;> rcases y with y|y
  · exact iff_true_intro (Subdivision.ancestry_refl H.skeleton t)
  · exact iff_true_intro (S.vertexEquiv hp (.inr y)).property
  · change onAncestry H.skeleton (H.skeleton.terminal (S.names x)) t ↔ False
    constructor
    · intro h
      have he := ancestry_level_le h
      rw [H.skeleton.ends,S.cutLevel] at he
      exact hp.not_ge he
    · exact False.elim
  · change onAncestry H.skeleton (H.skeleton.terminal (S.names x))
      (H.skeleton.terminal (S.names y)) ↔ x = y
    constructor
    · intro h
      by_contra hne
      have lt := ancestry_level_lt h (fun e => hne (S.names.injective (S.terminalInjective e)))
      rw [H.skeleton.ends,H.skeleton.ends] at lt
      exact lt.false
    · rintro rfl
      exact Subdivision.ancestry_refl _ _

private def TwoTerminalCone.matchCones {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {t : Fin (H.vertices+1)} {s : Fin (J.vertices+1)} {p : Level}
    (A : TwoTerminalCone H t p) (B : TwoTerminalCone J s p) (hp : p < 1) :
    ForkConeTopology H J t s := by
  let V := A.vertexEquiv hp
  let W := B.vertexEquiv hp
  refine ⟨V.symm.trans W,(A.spinEquiv hp).symm.trans (B.spinEquiv hp),?_,?_,?_,?_⟩
  · change V.symm.trans W (V (.inl ())) = W (.inl ())
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  · intro x
    obtain ⟨a,rfl⟩ := V.surjective x
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    cases a with
    | inl _ => exact B.cutLevel.trans A.cutLevel.symm
    | inr i => exact (J.skeleton.ends _).trans (H.skeleton.ends _).symm
  · intro x y
    obtain ⟨x,rfl⟩ := V.surjective x
    obtain ⟨y,rfl⟩ := V.surjective y
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (B.codeAncestry hp x y).trans (A.codeAncestry hp x y).symm
  · intro x
    obtain ⟨i,rfl⟩ := (A.spinEquiv hp).surjective x
    change V.symm.trans W (V (.inr i)) =
      coneTerminal J s ((A.spinEquiv hp).symm.trans (B.spinEquiv hp) (A.spinEquiv hp i))
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl

private theorem strictCone_cover {H : HistoryTree 4} {p q : Level}
    (S : ReservedProtectedStrictShapeV10 H p q) (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    ∀ v, onAncestry H.skeleton S.late v → v = S.late ∨
      ∃ i, v = H.skeleton.terminal (protectedStrictLeftSpinV10 i) := by
  let T := H.skeleton
  have noEarly : ¬ onAncestry T S.late S.early := by
    intro h
    have he := ancestry_level_le h
    rw [S.lateLevel,S.earlyLevel] at he
    exact hqp.not_ge he
  have noSide (i : Fin 2) : ¬ onAncestry T S.late (S.sides i) := by
    intro h
    apply noEarly
    rw [← S.sideParents i]
    exact Subdivision.ancestry_parent_of_ne T h (S.side_ne_late i).symm
  intro i hi
  rcases S.cover i with rfl | rfl | rfl | ⟨l,rfl⟩ | ⟨j,rfl⟩
  · have h := ancestry_level_le hi
    rw [S.lateLevel,T.rootLevel] at h
    exact ((hq.trans hqp).not_ge h).elim
  · exact (noEarly hi).elim
  · exact Or.inl rfl
  · rcases ReservedStrictReducedV10.spinCases l with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact Or.inr ⟨j,rfl⟩
    · apply False.elim
      apply noSide j
      rcases S.rightCases j with he | ⟨_,he⟩
      · exact he.symm ▸ hi
      · have hn : S.late ≠ T.terminal (protectedStrictRightSpinV10 j) := by
          intro e
          exact hp.ne (S.lateLevel.symm.trans ((congrArg T.level e).trans (T.ends _)))
        exact he ▸ Subdivision.ancestry_parent_of_ne T hi hn
  · exact (noSide j hi).elim

private theorem protected_late_eq {D : Trial} {p q : Level} (A : protectedAppendsChoice D p q)
    (S : ReservedProtectedStrictShapeV10 A.val.base p q) :
    A.val.base.testedVertex (0,1) = S.late := by
  obtain ⟨_, hG⟩ := A.property.1
  have hp : commonFieldPath A.val.base.original.tree
      (A.val.base.original.labels 0) (A.val.base.original.labels 1) =
        protectedStrictLatePathV10 := by
    rw [hG]
    rfl
  unfold HistoryTree.testedVertex
  rw [hp,S.latePoint]

private theorem singleFork_tag_eq {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    {v : Fin (A.val.base.vertices+1)}
    (h : A.val.base.contraction.point [.advance] = (v,A.val.base.skeleton.level v)) :
    A.val.base.testedVertex (0,1) = v := by
  obtain ⟨_, hG⟩ := A.property.1
  have hp : commonFieldPath A.val.base.original.tree
      (A.val.base.original.labels 0) (A.val.base.original.labels 1) = [.advance] := by
    rw [hG]
    rfl
  unfold HistoryTree.testedVertex
  rw [hp,h]

theorem singleFork_uniqueTag {D : Trial} {p : Level} (A : singleForkAppendsChoice D p) :
    UniqueTagAt A.val.base p (A.val.base.testedVertex (0,1)) := by
  obtain ⟨a,hm,ha⟩ := forkMark_singleton A.property.2.1 A.property.2.2
  have eq := singleFork_tag_eq A ha
  refine ⟨?_,?_⟩
  · obtain ⟨_,hG⟩ := A.property.1
    rw [testedVertex_level,pairMeet,hG]
    rfl
  · intro j _ hj
    rw [eq]
    by_contra h
    simp [OriginalMarkAt,hm,Ne.symm h] at hj

theorem strictProtected_forkTopology {D : Trial} {p q : Level}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (A : protectedAppendsChoice D p q) (B : singleForkAppendsChoice D p) :
    ∃ E : ForkConeTopology A.val.base B.val.base
      (A.val.base.testedVertex (0,1)) (B.val.base.testedVertex (0,1)),
      ∀ i : Fin 2, ∃ j : ConeSpins A.val.base (A.val.base.testedVertex (0,1)),
        j.val = protectedStrictLeftSpinV10 i ∧ (E.spin j).val = i := by
  obtain ⟨S⟩ := reservedProtectedStrict_shapeV10 hq hqp hp A.val.base A.property.1
    A.property.2.1 A.property.2.2.1
  obtain ⟨b,_,hb⟩ := forkMark_singleton B.property.2.1 B.property.2.2
  obtain ⟨lev,_,inj,parents,cover⟩ := forkSkeleton_shape
    Marked.compensatedSourcePrunedRecordV3.2.1 (hq.trans hqp) hp B.val.base B.property.1 b hb
  let U : TwoTerminalCone A.val.base S.late p := ⟨
    ⟨protectedStrictLeftSpinV10,fun i j h => Fin.ext (congrArg (fun z : Fin 4 => z.val) h)⟩,
    S.lateLevel,S.terminalInjective,S.leftParents,strictCone_cover S hq hqp hp⟩
  let V : TwoTerminalCone B.val.base b p := ⟨Function.Embedding.refl _,lev,inj,parents,by
    intro v hv
    rcases cover v with rfl | rfl | ⟨i,rfl⟩
    · have h := ancestry_level_le hv
      rw [lev,B.val.base.skeleton.rootLevel] at h
      exact ((hq.trans hqp).not_ge h).elim
    · exact Or.inl rfl
    · exact Or.inr ⟨i,rfl⟩⟩
  rw [protected_late_eq A S,singleFork_tag_eq B hb]
  refine ⟨U.matchCones V hp,fun i => ⟨U.spinEquiv hp i,rfl,?_⟩⟩
  change (((U.spinEquiv hp).symm.trans (V.spinEquiv hp)) ((U.spinEquiv hp) i)).val = i
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem strictProtected_forkCone {D : Trial} {p q : Level}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (A : protectedAppendsChoice D p q) (B : singleForkAppendsChoice D p) :
    Nonempty (ForkConeEquiv A.val.base B.val.base
      (A.val.base.testedVertex (0,1)) (B.val.base.testedVertex (0,1))) := by
  obtain ⟨E,_⟩ := strictProtected_forkTopology hq hqp hp A B
  exact ⟨E.toRankEquiv ((protectedLater_uniqueTag A).1.symm ▸ hq.trans hqp)⟩

end SKUpper.Route.TaggedStrictPruning
