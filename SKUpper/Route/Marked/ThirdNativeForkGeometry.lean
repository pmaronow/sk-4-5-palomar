module
public import SKUpper.Route.Marked.ThirdNativeOddRoster

@[expose] public section
noncomputable section
open Set FourPapersCommon FiniteTerminalGenealogy
namespace SKUpper.Route.MarkedHeat.ThirdNative

def pairForkPath : {d : ℕ} → (T : FiniteTerminalGenealogy d) →
    SpinAddress T → SpinAddress T → Option (List FieldStep)
  | _, .leaf => fun _ _ => none
  | _, .advance T => fun a b => (pairForkPath T a b).map (.advance :: ·)
  | _, .fork T U => fun a b => Sum.elim
      (fun s => Sum.elim (fun t => (pairForkPath T s t).map (.left :: ·)) (fun _ => some []) b)
      (fun s => Sum.elim (fun _ => some []) (fun t => (pairForkPath U s t).map (.right :: ·)) b) a

def ForkCut.path : {d : ℕ} → {T : FiniteTerminalGenealogy d} → ForkCut T → List FieldStep
  | _, _, .here _ _ => []
  | _, _, .advance c => .advance :: c.path
  | _, _, .left c => .left :: c.path
  | _, _, .right c => .right :: c.path

def ForkCut.Crosses {d : ℕ} {T : FiniteTerminalGenealogy d} (cut : ForkCut T)
    (a b : SpinAddress T) : Prop :=
  (cut.side a).isSome ∧ (cut.side b).isSome ∧ cut.side a ≠ cut.side b

theorem ForkCut.crosses_iff_path {d : ℕ} {T : FiniteTerminalGenealogy d} (cut : ForkCut T)
    (a b : SpinAddress T) : cut.Crosses a b ↔ pairForkPath T a b = some cut.path := by
  induction cut with
  | here T U =>
    cases a <;> cases b <;> simp [Crosses,side,path,pairForkPath,Option.map_eq_some_iff]
  | advance c ih => simpa [Crosses,side,path,pairForkPath,Option.map_eq_some_iff] using ih a b
  | left c ih =>
    cases a <;> cases b <;> simp [Crosses,side,path,pairForkPath,Option.map_eq_some_iff,← ih]
  | right c ih =>
    cases a <;> cases b <;> simp [Crosses,side,path,pairForkPath,Option.map_eq_some_iff,← ih]

theorem exists_crossing_cut {d : ℕ} (T : FiniteTerminalGenealogy d) (a b : SpinAddress T)
    (hne : a ≠ b) : ∃ cut : ForkCut T, cut.Crosses a b := by
  induction T with
  | leaf => exact (hne (Subsingleton.elim _ _)).elim
  | advance T ih => obtain ⟨c,hc⟩ := ih a b hne; exact ⟨.advance c,hc⟩
  | fork T U ih jh =>
    cases a with
    | inl a =>
      cases b with
      | inl b => obtain ⟨c,hc⟩ := ih a b (fun h => hne (congrArg Sum.inl h)); exact ⟨.left c,hc⟩
      | inr b => exact ⟨.here T U,by simp [ForkCut.Crosses,ForkCut.side]⟩
    | inr a =>
      cases b with
      | inl b => exact ⟨.here T U,by simp [ForkCut.Crosses,ForkCut.side]⟩
      | inr b => obtain ⟨c,hc⟩ := jh a b (fun h => hne (congrArg Sum.inr h)); exact ⟨.right c,hc⟩

theorem ForkCut.index_le {d : ℕ} {T : FiniteTerminalGenealogy d} (cut : ForkCut T) : cut.index ≤ d := by
  induction cut with
  | here => exact le_rfl
  | advance c h => exact h.trans (Nat.le_succ _)
  | left c h | right c h => exact h

theorem ForkCut.common_of_crosses {d : ℕ} {T : FiniteTerminalGenealogy d} (cut : ForkCut T)
    (a b : SpinAddress T) (h : cut.Crosses a b) : observationCommonLevel T a b = cut.index := by
  induction cut with
  | here T U => cases a <;> cases b <;> simp_all [Crosses,side,index,observationCommonLevel]
  | advance c ih => exact ih a b h
  | left c ih =>
    cases a <;> cases b <;> simp_all [Crosses,side,index,observationCommonLevel]
  | right c ih =>
    cases a <;> cases b <;> simp_all [Crosses,side,index,observationCommonLevel]

theorem ForkCut.outside_common {d : ℕ} {T : FiniteTerminalGenealogy d} (cut : ForkCut T)
    (a b e : SpinAddress T) (ha : (cut.side a).isSome) (hb : (cut.side b).isSome)
    (he : cut.side e = none) :
    observationCommonLevel T a e = observationCommonLevel T b e ∧
      cut.index ≤ observationCommonLevel T a e := by
  induction cut with
  | here T U => cases e <;> simp [side] at he
  | advance c ih => exact ih a b e ha hb he
  | left c ih =>
    cases a <;> cases b <;> cases e <;>
      simp_all [side,index,observationCommonLevel,c.index_le]
    exact ih _ _ _ ha hb he
  | right c ih =>
    cases a <;> cases b <;> cases e <;>
      simp_all [side,index,observationCommonLevel,c.index_le]
    exact ih _ _ _ ha hb he

end SKUpper.Route.MarkedHeat.ThirdNative
