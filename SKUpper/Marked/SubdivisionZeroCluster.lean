module
public import SKUpper.Marked.SubdivisionPointLocations

@[expose] public section
noncomputable section
namespace SKUpper.Subdivision
open FourPapersCommon FiniteTerminalGenealogy FieldStep

variable {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices) (n : Fin H.original.depth)
    (l : H.original.level (n.val+1) < a.2) (u : a.2 ≤ H.original.level n.val)
local notation "G" => original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u

include l u in

private theorem equal_old_stage {j : ℕ} (he : H.original.level j = a.2) :
    H.original.level n.val = a.2 := by
  apply le_antisymm _ u
  by_cases hj : j ≤ n.val
  · exact (H.original.schedule.1 hj).trans_eq he
  · exact ((H.original.schedule.1 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hj))).not_gt (he.symm ▸ l)).elim

include l u in
private theorem old_middle_ancestor {p z : List FieldStep} {j : ℕ}
    (hp : fieldNodeDepth H.original.tree p = some j)
    (hz : fieldNodeDepth H.original.tree z = some (n.val+1))
    (hc : fieldNodeDepth H.original.tree (z++[FieldStep.advance]) = some n.val)
    (he : contractedPoint H a n (doubleAdvance (skip n) p) = contractedPoint H a n (z++[FieldStep.advance])) :
    z++[FieldStep.advance] <+: doubleAdvance (skip n) p ∧ H.original.level j = a.2 := by
  rw [contracted_old,contracted_middle H a n z hz] at he
  have h := point_injective a.1 a.2 he
  have side := congrArg Prod.fst h
  have tim := congrArg Prod.snd h
  have time : H.original.level j = a.2 := (H.contraction.location _ _ hp).2.symm.trans tim
  have eu := equal_old_stage H a n l u time
  have childTime := (H.contraction.location _ _ hc).2
  have ep : H.contraction.point p = H.contraction.point (z++[FieldStep.advance]) :=
    Prod.ext side (tim.trans (childTime.trans eu).symm)
  obtain ⟨c,v,w,d,ev,ew,hd,_,hl⟩ := H.contraction.zeroOnly _ _ _ _ hp hc ep
  have ec : c = z++[FieldStep.advance] := upper_prefix_eq H.original hz hd ⟨w,ew.symm⟩ ((l.trans_le u).trans_eq hl.symm)
  have o : z++[FieldStep.advance] <+: p := ec ▸ (show c <+: p from ⟨v,ev.symm⟩)
  have cs : z.count .advance = skip n := by have := node_count H.original.tree hz; unfold skip; omega
  have bigger := double_prefix (skip n) o
  rw [double_middle_child _ _ cs] at bigger
  exact ⟨(List.prefix_append _ _).trans bigger,time⟩

include l u in
private theorem middle_unique {p z : List FieldStep}
    (hp : fieldNodeDepth H.original.tree p = some (n.val+1))
    (hp' : fieldNodeDepth H.original.tree (p++[FieldStep.advance]) = some n.val)
    (hz : fieldNodeDepth H.original.tree z = some (n.val+1))
    (hz' : fieldNodeDepth H.original.tree (z++[FieldStep.advance]) = some n.val)
    (he : contractedPoint H a n (p++[FieldStep.advance]) = contractedPoint H a n (z++[FieldStep.advance])) :
    p++[FieldStep.advance] = z++[FieldStep.advance] := by
  rw [contracted_middle H a n p hp,contracted_middle H a n z hz] at he
  have h := point_injective a.1 a.2 he
  have side := congrArg Prod.fst h
  have e : H.contraction.point (p++[FieldStep.advance]) = H.contraction.point (z++[FieldStep.advance]) :=
    Prod.ext side ((H.contraction.location _ _ hp').2.trans (H.contraction.location _ _ hz').2.symm)
  obtain ⟨c,v,w,d,ev,ew,hd,hl,_⟩ := H.contraction.zeroOnly _ _ _ _ hp' hz' e
  have t := (l.trans_le u).trans_eq hl.symm
  exact (upper_prefix_eq H.original hp hd ⟨v,ev.symm⟩ t).symm.trans
    (upper_prefix_eq H.original hz hd ⟨w,ew.symm⟩ t)

theorem contracted_zeroOnly (p z : List FieldStep) (j b : ℕ)
    (hpn : fieldNodeDepth (G).tree p = some j) (hzn : fieldNodeDepth (G).tree z = some b)
    (eq : contractedPoint H a n p = contractedPoint H a n z) :
    ∃ common r t d, p = common++r ∧ z = common++t ∧ fieldNodeDepth (G).tree common = some d ∧
      (G).level d = (G).level j ∧ (G).level d = (G).level b := by
  rcases origin H.original.tree n hpn with ⟨p,j,hp⟩ | ⟨p,hp,hp'⟩ <;>
    rcases origin H.original.tree n hzn with ⟨z,b,hz⟩ | ⟨z,hz,hz'⟩
  · rw [contracted_old,contracted_old] at eq
    obtain ⟨c,v,w,d,ev,ew,hd,ha,hb⟩ := H.contraction.zeroOnly _ _ _ _ hp hz (point_injective _ _ eq)
    obtain ⟨v',ev'⟩ := double_prefix (skip n) (show c <+: p from ⟨v,ev.symm⟩)
    obtain ⟨w',ew'⟩ := double_prefix (skip n) (show c <+: z from ⟨w,ew.symm⟩)
    refine ⟨_,v',w',_,ev'.symm,ew'.symm,old_node _ _ hd,?_,?_⟩ <;>
      change splitSchedule _ _ _ _ = splitSchedule _ _ _ _
    · simpa only [old_level] using ha
    · simpa only [old_level] using hb
  · obtain ⟨⟨r,er⟩,et⟩ := old_middle_ancestor H a n l u hp hz hz' eq
    refine ⟨_,r,[],_,er.symm,(List.append_nil _).symm,middle_node _ _ hz hz',?_,rfl⟩
    exact (splitSchedule_mid _ _ _).trans (et.symm.trans (old_level _ _ _ _).symm)
  · obtain ⟨⟨r,er⟩,et⟩ := old_middle_ancestor H a n l u hz hp hp' eq.symm
    refine ⟨_,[],r,_,(List.append_nil _).symm,er.symm,middle_node _ _ hp hp',rfl,?_⟩
    exact (splitSchedule_mid _ _ _).trans (et.symm.trans (old_level _ _ _ _).symm)
  · have he := middle_unique H a n l u hp hp' hz hz' eq
    exact ⟨p++[FieldStep.advance],[],[],_,(List.append_nil _).symm,he.symm.trans (List.append_nil _).symm,
      middle_node _ _ hp hp',rfl,rfl⟩

end SKUpper.Subdivision
