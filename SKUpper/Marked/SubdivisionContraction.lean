module
public import SKUpper.Marked.SubdivisionPromotion
public import SKUpper.Marked.SubdivisionZeroCluster
public import SKUpper.Marked.SubdivisionTerminals
public import SKUpper.Marked.SubdivisionPathEdges

@[expose] public section
noncomputable section
namespace SKUpper.Subdivision
open FourPapersCommon FiniteTerminalGenealogy FieldStep

variable {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1)
    (n : Fin H.original.depth) (l : H.original.level (n.val+1) < a.2) (u : a.2 ≤ H.original.level n.val)
local notation "S" => skeleton (HistoryTree.skeleton H) (Prod.fst a) (Prod.snd a) lo hi
local notation "G" => original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u

theorem contracted_edge_of_origins {p z : List FieldStep} {j b : ℕ} (s : FieldStep)
    (hp : SplitOrigin H.original.tree n p j) (hz : SplitOrigin H.original.tree n z b)
    (e : z = p++[s]) :
    if (G).level j = (G).level b then contractedPoint H a n z = contractedPoint H a n p
    else samePositiveSegment S (contractedPoint H a n p) (contractedPoint H a n z) := by
  cases hp with
  | old p j hp =>
    cases hz with
    | old z b hz =>
      obtain ⟨t,ht⟩ := old_adjacent _ _ _ s e
      subst z
      have raw := H.contraction.edge p t _ _ hp hz
      rw [contracted_old,contracted_old]
      change (if splitSchedule _ _ _ _ = splitSchedule _ _ _ _ then _ else _)
      rw [old_level,old_level]
      by_cases eq : H.original.level j = H.original.level b
      · rw [ite_eq_left eq] at raw ⊢
        exact congrArg (point a.1 a.2) raw
      · rw [ite_eq_right eq] at raw ⊢
        obtain ⟨pa,ta⟩ := H.contraction.location _ _ hp
        obtain ⟨pb,tb⟩ := H.contraction.location _ _ hz
        apply segment_half H.skeleton a.1 a.2 lo hi pa pb raw
        rw [ta,tb]
        have he' : fieldNodeDepth (G).tree (doubleAdvance (skip n) p ++ [s]) = some (liftDepth n b) :=
          e ▸ old_node H.original.tree n hz
        have half := node_half (G).tree (G).level (G).schedule.1 (n.val+1) _ s _ _ (old_node _ _ hp) he'
        change splitSchedule _ _ _ _ ≤ splitSchedule _ _ _ _ ∨ splitSchedule _ _ _ _ ≤ splitSchedule _ _ _ _ at half
        simpa only [old_level,splitSchedule_mid] using half
    | middle z hz hz' =>
      have len := congrArg List.length e
      simp only [List.length_append,List.length_singleton] at len
      have eqp : z = doubleAdvance (skip n) p := by
        have he := congrArg List.dropLast e
        simpa using he
      have count := node_count H.original.tree hz
      have cz : z.count .advance ≤ skip n := by unfold skip; omega
      have ep : p = z := double_injective _ (eqp.symm.trans (double_above _ _ cz).symm)
      clear eqp
      subst z
      have ij := Option.some.inj (hp.symm.trans hz)
      subst j
      change (if splitSchedule _ _ _ _ = splitSchedule _ _ _ _ then _ else _)
      rw [old_level,splitSchedule_mid,ite_eq_right l.ne,contracted_old,contracted_middle H a n p hz]
      have r := H.contraction.edge p .advance _ _ hz hz'
      rw [ite_eq_right (l.trans_le u).ne] at r
      obtain ⟨legal,time⟩ := H.contraction.location _ _ hz
      have cut := middle_legal H a n l u p hz hz'
      exact segment_half H.skeleton a.1 a.2 lo hi legal cut
        (interpolate_lower H.skeleton r (time.symm ▸ l)) (Or.inl le_rfl)
  | middle p hp hp' =>
    cases hz with
    | old z b hz =>
      have ez := middle_to_old H.original.tree n hp e
      subst z
      have eb := Option.some.inj (hz.symm.trans hp')
      subst b
      change (if splitSchedule _ _ _ _ = splitSchedule _ _ _ _ then _ else _)
      rw [splitSchedule_mid,old_level,contracted_old,contracted_middle H a n p hp]
      obtain ⟨leg,time⟩ := H.contraction.location _ _ hp'
      by_cases eq : a.2 = H.original.level n.val
      · rw [ite_eq_left eq]
        exact congrArg (point a.1 a.2) (Prod.ext rfl (time.trans eq.symm))
      · rw [ite_eq_right eq]
        have cut := middle_legal H a n l u p hp hp'
        exact segment_half H.skeleton a.1 a.2 lo hi cut leg
          (interpolate_upper H.skeleton _ (lt_of_le_of_ne u eq |>.trans_eq time.symm)) (Or.inr le_rfl)
    | middle z hz hz' =>
      have last := congrArg List.getLast? e
      have es : s = .advance := by simpa using last.symm
      subst s
      have c := congrArg (List.count FieldStep.advance) e
      simp only [List.count_append,List.count_singleton_self] at c
      have cp := node_count H.original.tree hp
      have cz := node_count H.original.tree hz
      omega

def nativeContraction : FieldContraction S G where
  point := contractedPoint H a n
  root := contracted_root H a lo hi n
  location := contracted_location H a lo hi n l u
  onto := contracted_onto H a lo hi n l u
  edge := fun p s j b hp hb => contracted_edge_of_origins H a lo hi n l u s
    (origin H.original.tree n hp) (origin H.original.tree n hb) rfl
  zeroOnly := contracted_zeroOnly H a n l u
  terminals := by
    intro x
    change contractedPoint H a n (terminalNode (splitTree H.original.tree n)
      (spinEquiv H.original.tree n (H.original.labels x))) = _
    rw [terminal_double,contracted_old,H.contraction.terminals]
    have e := H.skeleton.ends x
    rw [← e,point_vertex H.skeleton a.1 a.2 hi,e]
    rfl

theorem nativeSplitContraction : NativeSplitContractionStatement :=
  fun _ H a lo hi n l u => ⟨nativeContraction H a lo hi n l u⟩

end SKUpper.Subdivision
