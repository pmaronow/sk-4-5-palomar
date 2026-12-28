module
public import SKUpper.Assemblies.VI.ReservedProtectedTiedSkeletonV8
import all SKUpper.Assemblies.VI.ReservedProtectedTiedSkeletonV8
import all SKUpper.Marked.GenealogyProtected

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper
open FourPapersCommon FiniteTerminalGenealogy ProtectedGenealogy

def protectedStrictEarlyPathV10 : List FieldStep := [.advance]
def protectedStrictLatePathV10 : List FieldStep := [.advance,.left,.advance]
def protectedStrictLeftSpinV10 (j : Fin 2) : Fin 4 := ⟨j.val,by omega⟩
def protectedStrictRightSpinV10 (j : Fin 2) : Fin 4 := ⟨j.val+2,by omega⟩
def protectedStrictSidePathV10 (s : Fin 2) : List FieldStep :=
  [.advance,.right,if s = 0 then .left else .right,.advance]

structure ReservedProtectedStrictShapeV10 (H : HistoryTree 4) (p q : Level) where
  early : Fin (H.vertices+1)
  late : Fin (H.vertices+1)
  sides : Fin 2 → Fin (H.vertices+1)
  earlyPoint : H.contraction.point protectedStrictEarlyPathV10 = (early,q)
  latePoint : H.contraction.point protectedStrictLatePathV10 = (late,p)
  sidePoints : ∀ j, H.contraction.point (protectedStrictSidePathV10 j) = (sides j,p)
  earlyLevel : H.skeleton.level early = q
  lateLevel : H.skeleton.level late = p
  earlyParent : H.skeleton.parent early = 0
  lateParent : H.skeleton.parent late = early
  terminalInjective : Function.Injective H.skeleton.terminal
  leftParents : ∀ j, H.skeleton.parent (H.skeleton.terminal (protectedStrictLeftSpinV10 j)) = late
  sideParents : ∀ j, H.skeleton.parent (sides j) = early
  rightCases : ∀ j,
    sides j = H.skeleton.terminal (protectedStrictRightSpinV10 j) ∨
      (H.skeleton.level (sides j) = p ∧
        H.skeleton.parent (H.skeleton.terminal (protectedStrictRightSpinV10 j)) = sides j)
  sideInjective : Function.Injective sides
  side_ne_late : ∀ j, sides j ≠ late
  cover : ∀ i, i = 0 ∨ i = early ∨ i = late ∨
    (∃ t, i = H.skeleton.terminal t) ∨ ∃ j, i = sides j

private def protectedStrictMidPathV10 (i : Fin 3) : List FieldStep :=
  ![protectedStrictLatePathV10,protectedStrictSidePathV10 0,protectedStrictSidePathV10 1] i

private theorem protectedStrictNativeNodesV10 :
    ∀ a : Fin 15,
      nodePath a = [] ∨
      ((nodeDepth a).val = 2 ∧ nodePath a = [.advance] ++ (nodePath a).drop 1) ∨
      ((nodeDepth a).val = 1 ∧ ∃ j : Fin 3,
        nodePath a = protectedStrictMidPathV10 j ++ (nodePath a).drop (protectedStrictMidPathV10 j).length) ∨
      ∃ i : Fin 4, nodePath a = terminalNode protectedTree (protectedLabels i) := by decide

private theorem protectedStrictDistinctMeetV10 (i j : Fin 4) (ne : i ≠ j) :
    observationCommonLevel protectedTree (protectedLabels i) (protectedLabels j) = 1 ∨
      observationCommonLevel protectedTree (protectedLabels i) (protectedLabels j) = 2 := by
  revert i j ne
  decide

private theorem protectedStrictNoCommonMidPrefixV10 :
    ∀ (a : Fin 15) (i j : Fin 3), i ≠ j → (nodeDepth a).val = 1 →
      nodePath a ≠ (protectedStrictMidPathV10 i).take (nodePath a).length ∨
      nodePath a ≠ (protectedStrictMidPathV10 j).take (nodePath a).length := by decide

private theorem protectedStrictLeftParentPathV10 (i : Fin 2) :
    ∃ a : Fin 15,
      fieldNodeDepth protectedTree (nodePath a) = some 1 ∧
      nodePath a = protectedStrictLatePathV10 ++ (nodePath a).drop protectedStrictLatePathV10.length ∧
      terminalNode protectedTree (protectedLabels (protectedStrictLeftSpinV10 i)) = nodePath a ++ [.advance] := by
  revert i
  decide

private theorem strictLegal_le_vertexV10 {v k : ℕ} {T : MarkedSkeleton v k}
    {x : TreeAddress v} (h : legalAddress T x) : x.2 ≤ T.level x.1 :=
  h.elim Eq.le fun h => h.2.le

theorem reservedProtectedStrict_shapeV10 {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (H : HistoryTree 4) (orig : IsProtectedOriginal p q H.original)
    (earlyMark : NamedOriginalFork H 0 protectedStrictEarlyPathV10)
    (lateMark : NamedOriginalFork H 1 protectedStrictLatePathV10) :
    Nonempty (ReservedProtectedStrictShapeV10 H p q) := by
  obtain ⟨schedule,hG⟩ := orig
  obtain ⟨m₀,_,_,_,early⟩ := earlyMark
  obtain ⟨m₁,_,_,_,late⟩ := lateMark
  let u := m₀.vertex
  let v := m₁.vertex
  let side (j : Fin 2) := (H.contraction.point (protectedStrictSidePathV10 j)).1
  have time (d : ℕ) : H.original.level d = protectedSchedule p q d := by rw [hG]
  have rootDepth : fieldNodeDepth H.original.tree [] = some 3 := by rw [hG]; rfl
  have earlyDepth : fieldNodeDepth H.original.tree protectedStrictEarlyPathV10 = some 2 := by rw [hG]; rfl
  have lateDepth : fieldNodeDepth H.original.tree protectedStrictLatePathV10 = some 1 := by rw [hG]; rfl
  have sideDepth (j : Fin 2) : fieldNodeDepth H.original.tree (protectedStrictSidePathV10 j) = some 1 := by
    rw [hG]
    fin_cases j <;> rfl
  have hu : H.skeleton.level u = q := by
    have h := (H.contraction.location _ _ earlyDepth).2
    rw [early,time] at h
    exact h
  have hv : H.skeleton.level v = p := by
    have h := (H.contraction.location _ _ lateDepth).2
    rw [late,time] at h
    exact h
  have sidePoint (j : Fin 2) : H.contraction.point (protectedStrictSidePathV10 j) = (side j,p) :=
    Prod.ext rfl ((H.contraction.location _ _ (sideDepth j)).2.trans (time 1))
  have earlyPoint : H.contraction.point protectedStrictEarlyPathV10 = (u,q) := early.trans (Prod.ext rfl hu)
  have latePoint : H.contraction.point protectedStrictLatePathV10 = (v,p) := late.trans (Prod.ext rfl hv)
  have hop {a b : List FieldStep} {s : FieldStep} {i j : ℕ} {x y : Fin (H.vertices+1)}
      {α β : Level} (endPath : b = a ++ [s])
      (da : fieldNodeDepth H.original.tree a = some i) (db : fieldNodeDepth H.original.tree b = some j)
      (nonzero : H.original.level i ≠ H.original.level j)
      (px : H.contraction.point a = (x,α)) (py : H.contraction.point b = (y,β))
      (different : x ≠ y) : H.skeleton.parent y = x := by
    have edge := H.contraction.edge a s i j da (endPath ▸ db)
    rw [ite_eq_right nonzero,px,← endPath,py] at edge
    exact (edge.2.resolve_left different).2.2
  have noOne {x : Fin (H.vertices+1)} {r : Level}
      (hx : H.skeleton.level x = r) (hl : r < 1) (t : Fin 4) :
      x ≠ H.skeleton.terminal t :=
    fun e => hl.ne (hx.symm.trans (e ▸ H.skeleton.ends t))
  have jump03 : H.original.level 3 ≠ H.original.level 2 := by rw [time,time]; exact hq.ne
  have jump21 : H.original.level 2 ≠ H.original.level 1 := by rw [time,time]; exact hqp.ne
  have jump10 : H.original.level 1 ≠ H.original.level 0 := by rw [time,time]; exact hp.ne
  have root_ne : (0 : Fin (H.vertices+1)) ≠ u :=
    fun e => hq.ne (H.skeleton.rootLevel.symm.trans ((congrArg H.skeleton.level e).trans hu))
  have rootParent := hop (a := []) (s := .advance) rfl rootDepth earlyDepth jump03
    H.contraction.root earlyPoint root_ne
  have lateParent : H.skeleton.parent v = u := by
    let a : List FieldStep := [.advance,.left]
    have da : fieldNodeDepth H.original.tree a = some 2 := by rw [hG]; rfl
    have pa : H.contraction.point a = (u,q) := by
      exact (nativePrefixZeroV8 H protectedStrictEarlyPathV10 [.left] earlyDepth da rfl).trans earlyPoint
    exact hop (s := .advance) rfl da lateDepth jump21 pa latePoint
      (fun e => hqp.ne (hu.symm.trans ((congrArg H.skeleton.level e).trans hv)))
  have termInj : Function.Injective H.skeleton.terminal := by
    intro i j h
    by_contra ne
    have e := sameOriginalTerminal_of_contraction H.vertices 4 H.skeleton H.original ⟨H.contraction⟩ i j
    rw [h] at e
    have meetOne : meetLevel H.original.level (H.original.labels i) (H.original.labels j) = 1 :=
      e.trans (by simp [addressMeet])
    have fruit : meetLevel H.original.level (H.original.labels i) (H.original.labels j) = p ∨
        meetLevel H.original.level (H.original.labels i) (H.original.labels j) = q := by
      rw [hG]
      rcases protectedStrictDistinctMeetV10 i j ne with hd|hd
      · left; change protectedSchedule p q (observationCommonLevel protectedTree (protectedLabels i) (protectedLabels j)) = p
        rw [hd]; rfl
      · right; change protectedSchedule p q (observationCommonLevel protectedTree (protectedLabels i) (protectedLabels j)) = q
        rw [hd]; rfl
    rcases fruit with hp'|hq'
    · exact hp.ne (hp'.symm.trans meetOne)
    · exact (hqp.trans hp).ne (hq'.symm.trans meetOne)
  have leftParents (i : Fin 2) : H.skeleton.parent (H.skeleton.terminal (protectedStrictLeftSpinV10 i)) = v := by
    obtain ⟨a,da,pref,term⟩ := protectedStrictLeftParentPathV10 i
    have da' : fieldNodeDepth H.original.tree (nodePath a) = some 1 := by rw [hG]; exact da
    have pa : H.contraction.point (nodePath a) = (v,p) := by
      have hx := nativePrefixZeroV8 H protectedStrictLatePathV10
        ((nodePath a).drop protectedStrictLatePathV10.length) lateDepth (pref ▸ da') rfl
      rw [← pref, latePoint] at hx
      exact hx
    let t := protectedStrictLeftSpinV10 i
    have tp : terminalNode H.original.tree (H.original.labels t) = nodePath a ++ [.advance] := by rw [hG]; exact term
    exact hop tp da' (Marked.fieldNodeDepth_terminalNode _ _) jump10 pa (H.contraction.terminals t)
      (noOne hv hp t)
  have sideParents (j : Fin 2) : H.skeleton.parent (side j) = u := by
    let s : FieldStep := if j = 0 then .left else .right
    let a : List FieldStep := [.advance,.right,s]
    have da : fieldNodeDepth H.original.tree a = some 2 := by rw [hG]; fin_cases j <;> rfl
    have pa : H.contraction.point a = (u,q) :=
      (nativePrefixZeroV8 H protectedStrictEarlyPathV10 [.right,s] earlyDepth da rfl).trans earlyPoint
    have diff : u ≠ side j := by
      intro e
      have upper := strictLegal_le_vertexV10 (H.contraction.location _ _ (sideDepth j)).1
      rw [sidePoint, ← e] at upper
      exact hqp.not_ge (upper.trans hu.le)
    exact hop (b := protectedStrictSidePathV10 j) (s := .advance) rfl da (sideDepth j) jump21
      pa (sidePoint j) diff
  have rightCases (j : Fin 2) :
      side j = H.skeleton.terminal (protectedStrictRightSpinV10 j) ∨
        (H.skeleton.level (side j) = p ∧
          H.skeleton.parent (H.skeleton.terminal (protectedStrictRightSpinV10 j)) = side j) := by
    let t := protectedStrictRightSpinV10 j
    have path : terminalNode H.original.tree (H.original.labels t) =
        protectedStrictSidePathV10 j ++ [.advance] := by rw [hG]; fin_cases j <;> rfl
    have ed := H.contraction.edge (protectedStrictSidePathV10 j) .advance 1 0 (sideDepth j)
      (path ▸ Marked.fieldNodeDepth_terminalNode _ (H.original.labels t))
    rw [ite_eq_right jump10,← path, sidePoint, H.contraction.terminals] at ed
    rcases ed.2 with e | he
    · exact Or.inl e
    · exact Or.inr ⟨he.1.symm,he.2.2⟩
  have depthMid (j : Fin 3) : fieldNodeDepth H.original.tree (protectedStrictMidPathV10 j) = some 1 := by
    rw [hG]; fin_cases j <;> rfl
  have distinctMid : Function.Injective (fun j : Fin 3 => (H.contraction.point (protectedStrictMidPathV10 j)).1) := by
    intro i j eq
    by_contra ne
    have each (j : Fin 3) : (H.contraction.point (protectedStrictMidPathV10 j)).2 = p :=
      ((H.contraction.location _ _ (depthMid j)).2.trans (time 1))
    have same : H.contraction.point (protectedStrictMidPathV10 i) = H.contraction.point (protectedStrictMidPathV10 j) :=
      Prod.ext eq ((each i).trans (each j).symm)
    obtain ⟨c,l,r,d,lp,rp,dc,hd,_⟩ := H.contraction.zeroOnly _ _ _ _ (depthMid i) (depthMid j) same
    have dc' : fieldNodeDepth protectedTree c = some d := by rw [hG] at dc; exact dc
    obtain ⟨a,ae⟩ := nodePath_complete c d dc'
    have ds : (nodeDepth a).val = d := Option.some.inj ((nodeDepth_spec a).symm.trans (ae.symm ▸ dc'))
    have atP : protectedSchedule p q d = p := ((time d).symm.trans hd).trans (time 1)
    have d1 : d = 1 := by
      match d with
      | 0 => exact (hp.ne' atP).elim
      | 1 => rfl
      | 2 => exact (hqp.ne atP).elim
      | d+3 => exact ((hq.trans hqp).ne atP).elim
    have lc : c <+: protectedStrictMidPathV10 i := ⟨l,lp.symm⟩
    have rc : c <+: protectedStrictMidPathV10 j := ⟨r,rp.symm⟩
    have h := protectedStrictNoCommonMidPrefixV10 a i j ne (ds.trans d1)
    rw [ae] at h
    exact h.elim (fun no => no (List.prefix_iff_eq_take.mp lc)) (fun no => no (List.prefix_iff_eq_take.mp rc))
  have si : Function.Injective side := by
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact ((by decide : (1 : Fin 3) ≠ 2) (distinctMid he)).elim
    · exact ((by decide : (2 : Fin 3) ≠ 1) (distinctMid he)).elim
    · rfl
  have sl (i : Fin 2) : side i ≠ v := by
    intro eq
    have e : side i = (H.contraction.point protectedStrictLatePathV10).1 := eq.trans (congrArg Prod.fst latePoint).symm
    fin_cases i
    · exact (by decide : (1 : Fin 3) ≠ 0) (distinctMid e)
    · exact (by decide : (2 : Fin 3) ≠ 0) (distinctMid e)
  refine ⟨⟨u,v,side,earlyPoint,latePoint,sidePoint,hu,hv,rootParent,lateParent,
    termInj,leftParents,sideParents,rightCases,si,sl,?_⟩⟩
  intro i
  obtain ⟨p',d,dp,point⟩ := H.contraction.onto i
  have nat : fieldNodeDepth protectedTree p' = some d := by rw [hG] at dp; exact dp
  obtain ⟨a,ae⟩ := nodePath_complete p' d nat
  have ds : (nodeDepth a).val = d := Option.some.inj ((nodeDepth_spec a).symm.trans (ae.symm ▸ nat))
  rcases protectedStrictNativeNodesV10 a with hr | ⟨dd,he⟩ | ⟨dd,j,hm⟩ | ⟨j,ht⟩
  · rw [ae.symm.trans hr,H.contraction.root] at point
    exact Or.inl (congrArg Prod.fst point).symm
  · have peq := he.symm.trans ae
    have req : H.original.level 2 = H.original.level d := congrArg H.original.level ((ds.symm.trans dd).symm)
    have ce := nativePrefixZeroV8 H protectedStrictEarlyPathV10 ((nodePath a).drop 1)
      earlyDepth (peq ▸ dp) req
    rw [show protectedStrictEarlyPathV10 ++ (nodePath a).drop 1 = p' from peq,earlyPoint,point] at ce
    exact Or.inr (Or.inl (congrArg Prod.fst ce))
  · have peq := hm.symm.trans ae
    have req : H.original.level 1 = H.original.level d := congrArg H.original.level ((ds.symm.trans dd).symm)
    have ce := nativePrefixZeroV8 H (protectedStrictMidPathV10 j)
      ((nodePath a).drop (protectedStrictMidPathV10 j).length) (depthMid j) (peq ▸ dp) req
    rw [peq,point] at ce
    fin_cases j
    · change (i,H.skeleton.level i) = H.contraction.point protectedStrictLatePathV10 at ce
      rw [latePoint] at ce
      exact Or.inr (Or.inr (Or.inl (congrArg Prod.fst ce)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,congrArg Prod.fst ce⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1,congrArg Prod.fst ce⟩)))
  · have peq : p' = terminalNode H.original.tree (H.original.labels j) := by rw [hG]; exact ae.symm.trans ht
    rw [peq,H.contraction.terminals] at point
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j,(congrArg Prod.fst point).symm⟩)))

end SKUpper
