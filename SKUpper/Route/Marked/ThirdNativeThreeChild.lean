module
public import SKUpper.Route.Marked.ThirdNativeForkGeometry

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy
namespace SKUpper.Route.MarkedHeat.ThirdNative

def ThreeChildrenAt {d : ℕ} (Q : ℕ → Level) (T : FiniteTerminalGenealogy d) (z : Level) : Prop :=
  ∃ a b e : SpinAddress T, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧
    meetLevel Q a b = z ∧ meetLevel Q a e = z ∧ meetLevel Q b e = z

theorem native_common_symm {d : ℕ} (T : FiniteTerminalGenealogy d) (a b : SpinAddress T) :
    observationCommonLevel T a b = observationCommonLevel T b a := by
  induction T with
  | leaf => rfl
  | advance T ih => exact ih a b
  | fork T U ih jh => cases a <;> cases b <;> simp [observationCommonLevel,ih,jh]

private theorem ForkCut.three_of_partial {d : ℕ} {T : FiniteTerminalGenealogy d}
    (cut : ForkCut T) (Q : ℕ → Level) (mono : Antitone Q) (a b i o : SpinAddress T)
    (hab : cut.Crosses a b) (hi : (cut.side i).isSome) (ho : cut.side o = none)
    (hz : Q cut.index ≤ meetLevel Q i o) : ThreeChildrenAt Q T (Q cut.index) := by
  obtain ⟨ha,hle⟩ := cut.outside_common i a o hi hab.1 ho
  obtain ⟨hb,_⟩ := cut.outside_common i b o hi hab.2.1 ho
  have hio : meetLevel Q i o = Q cut.index := le_antisymm (mono hle) hz
  refine ⟨a,b,o,fun h => hab.2.2 (congrArg cut.side h),?_,?_,?_,?_,?_⟩
  · rintro rfl
    simpa [ho] using hab.1
  · rintro rfl
    simpa [ho] using hab.2.1
  · exact congrArg Q (cut.common_of_crosses a b hab)
  · exact (congrArg Q ha.symm).trans hio
  · exact (congrArg Q hb.symm).trans hio

theorem ForkCut.located_or_three {d : ℕ} {T : FiniteTerminalGenealogy d}
    (cut : ForkCut T) (Q : ℕ → Level) (mono : Antitone Q) (a b : SpinAddress T)
    (hab : cut.Crosses a b) (i o : SpinAddress T) (hz : Q cut.index ≤ meetLevel Q i o) :
    (cut.side i).isSome = (cut.side o).isSome ∨ ThreeChildrenAt Q T (Q cut.index) := by
  cases hi : cut.side i with
  | none =>
    cases ho : cut.side o with
    | none => exact Or.inl rfl
    | some v =>
      have hs : meetLevel Q o i = meetLevel Q i o := congrArg Q (native_common_symm T o i)
      exact Or.inr (cut.three_of_partial Q mono a b o i hab (by simp [ho]) hi (hs.symm ▸ hz))
  | some u =>
    cases ho : cut.side o with
    | none => exact Or.inr (cut.three_of_partial Q mono a b i o hab (by simp [hi]) ho hz)
    | some v => exact Or.inl rfl

theorem ForkCut.not_crosses_of_above {d : ℕ} {T : FiniteTerminalGenealogy d}
    (cut : ForkCut T) (Q : ℕ → Level) (a b : SpinAddress T)
    (hz : Q cut.index < meetLevel Q a b) : ¬ cut.Crosses a b :=
  fun h => (ne_of_gt hz) (congrArg Q (cut.common_of_crosses a b h))

theorem ForkCut.ne_iff_crosses_of_located {d : ℕ} {T : FiniteTerminalGenealogy d}
    (cut : ForkCut T) (a b : SpinAddress T) (h : (cut.side a).isSome = (cut.side b).isSome) :
    cut.side a ≠ cut.side b ↔ cut.Crosses a b := by
  cases ha : cut.side a <;> cases hb : cut.side b <;> simp_all [ForkCut.Crosses]

end SKUpper.Route.MarkedHeat.ThirdNative
