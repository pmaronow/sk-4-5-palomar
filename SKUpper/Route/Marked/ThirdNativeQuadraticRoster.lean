module
public import SKUpper.Route.Marked.ThirdNativeTerminalState
public import SKUpper.Route.Marked.ThirdNativeTopTape

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
open scoped Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def quadraticTapeSlot (j : Fin 3) : Fin 2 ↪ Fin 6 where
  toFun i := ⟨i.val + 2*j.val, by omega⟩
  inj' := by
    intro i m h
    apply Fin.ext
    have e := congrArg Fin.val h
    change i.val + 2*j.val = m.val + 2*j.val at e
    omega

theorem quadraticTapeSlot_separate {j l : Fin 3} (h : j ≠ l) (i m : Fin 2) :
    quadraticTapeSlot j i ≠ quadraticTapeSlot l m := by
  intro e
  have en := congrArg Fin.val e
  change i.val + 2*j.val = m.val + 2*l.val at en
  apply h
  apply Fin.ext
  omega

def quadraticRankTape (x y z : ℝ × ℝ) : Fin 6 → ℝ :=
  prependPair x (prependPair y (prependPair z Fin.elim0))

theorem quadraticRankTape_reads (x y z : ℝ × ℝ) (j : Fin 3) (i : Fin 2) :
    quadraticRankTape x y z (quadraticTapeSlot j i) = moveSlots (![x,y,z] j) i := by
  simp only [quadraticRankTape,prependPair_cons]
  fin_cases j <;> fin_cases i <;> rfl

theorem quadraticWithin_roster {D : Trial} {p q : Level} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (gA : CanonicalAppendGeometry A) (hk : 0 < k)
    (u : WithinMove H.vertices k) (hu : occupiedMove D H.skeleton u)
    (pu : moveCDF D H.skeleton u ≠ 0)
    (B : AddressedSource D (u.apply A).after) (gB : CanonicalAppendGeometry B)
    (v : WithinMove (u.apply A).after.vertices (u.apply A).arity)
    (hv : occupiedMove D (u.apply A).after.skeleton v)
    (pv : moveCDF D (u.apply A).after.skeleton v ≠ 0)
    (C : AddressedSource D (v.apply B).after) (gC : CanonicalAppendGeometry C)
    (w : WithinMove (v.apply B).after.vertices (v.apply B).arity)
    (hw : occupiedMove D (v.apply B).after.skeleton w)
    (pw : moveCDF D (v.apply B).after.skeleton w ≠ 0) :
    let U := u.apply A
    let V := v.apply B
    let W := w.apply C
    let r := quadraticRankTape (moveRankPair u) (moveRankPair v) (moveRankPair w)
    let z : Fin 3 → Level := ![
      pairMeet V.after.original (V.keep.spin U.first,V.keep.spin U.second),
      pairMeet V.after.original (V.first,V.second),
      pairMeet W.after.original (W.first,W.second)]
    TapeNoActiveTop D r → NativeRankState D p q r ∅ 1 H →
      ∃ o : Fin 3 → Fin 2 ⊕ Fin 6,
        (∀ i, z i = Sum.elim (![p,q] : Fin 2 → Level) (fun j => freeQuantile D (r j)) (o i)) ∧
        (∀ i j, o i = Sum.inr j → r j ∈ Ioo 0 (1-D.s)) := by
  intro U V W r z top hbase
  let e₁ := quadraticTapeSlot 0
  let e₂ := quadraticTapeSlot 1
  let e₃ := quadraticTapeSlot 2
  let S₁ := (Finset.univ : Finset (Fin 2)).map e₁
  let S₂ := S₁ ∪ (Finset.univ : Finset (Fin 2)).map e₂
  have h₁ : NativeRankState D p q r S₁ (moveCDF D H.skeleton u) U.after := by
    simpa only [Finset.empty_union,one_mul,S₁] using
      hbase.within hk (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩) A gA u hu pu e₁
        (fun _ => Finset.notMem_empty _) (quadraticRankTape_reads _ _ _ 0) (fun i => top (e₁ i))
  have fresh₂ (i : Fin 2) : e₂ i ∉ S₁ := by
    intro hi
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hi
    exact quadraticTapeSlot_separate (by decide : (0:Fin 3) ≠ 1) j i hj
  have h₂ := h₁.within (Fin.pos U.first) (moveCDF_unit D H.skeleton u) B gB v hv pv e₂
    fresh₂ (quadraticRankTape_reads _ _ _ 1) (fun i => top (e₂ i))
  have fresh₃ (i : Fin 2) : e₃ i ∉ S₂ := by
    intro hi
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
      exact quadraticTapeSlot_separate (by decide : (0:Fin 3) ≠ 2) j i hj
    · obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
      exact quadraticTapeSlot_separate (by decide : (1:Fin 3) ≠ 2) j i hj
  have hWeight : moveCDF D H.skeleton u * moveCDF D U.after.skeleton v ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (moveCDF_unit D H.skeleton u).1 (moveCDF_unit D U.after.skeleton v).1,
      (mul_le_of_le_one_right (moveCDF_unit D H.skeleton u).1 (moveCDF_unit D U.after.skeleton v).2).trans
        (moveCDF_unit D H.skeleton u).2⟩
  have h₃ := h₂.within (Fin.pos V.first) hWeight C gC w hw pw e₃
    fresh₃ (quadraticRankTape_reads _ _ _ 2) (fun i => top (e₃ i))
  have origin (i : Fin 3) : z i = p ∨ z i = q ∨
      ∃ j, r j ∈ Ioo 0 (1-D.s) ∧ freeQuantile D (r j) = z i := by
    have drop {x : Level} {s : Finset (Fin 6)} :
        x = p ∨ x = q ∨ TapeDrawAt D r s x →
          x = p ∨ x = q ∨ ∃ j, r j ∈ Ioo 0 (1-D.s) ∧ freeQuantile D (r j) = x :=
      Or.imp_right (Or.imp_right (fun ⟨j,_,hp⟩ => ⟨j,hp⟩))
    fin_cases i
    · exact drop (h₂.pair (V.keep.spin_injective.ne U.distinct))
    · exact drop (h₂.pair V.distinct)
    · exact drop (h₃.pair W.distinct)
  have f (i : Fin 3) : ∃ j : Fin 2 ⊕ Fin 6,
      (z i = Sum.elim (![p,q] : Fin 2 → Level) (fun j => freeQuantile D (r j)) j) ∧
      (∀ t, j = Sum.inr t → r t ∈ Ioo 0 (1-D.s)) := by
    rcases origin i with e | e | ⟨j,hr,hj⟩
    · exact ⟨.inl 0,e,fun t he => by cases he⟩
    · exact ⟨.inl 1,e,fun t he => by cases he⟩
    · refine ⟨.inr j,hj.symm,?_⟩
      intro t he
      cases he
      exact hr
  choose o ho hp using f
  exact ⟨o,ho,hp⟩

end SKUpper.Route.MarkedHeat.ThirdNative
