module
public import SKUpper.Assemblies.III.RouteSingleSeparateThreeShape
public import SKUpper.Route.TaggedTiedFourOccupiedChildren
import all SKUpper.Assemblies.III.TaggedLaterV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy

namespace SKUpper.Route

open private TaggedLaterV3.responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedLaterV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem scalarOccupiedForkTree_one_eval (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (Q : ℕ → Level) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a : SpinAddress T) (p : Level) (x : ℝ) :
    (scalarOccupiedForkTree T [a]).eval D 0 Q p x = scalarColumnGradient D p x := by
  rw [scalarOccupiedForkTree_one_shape]
  have h := TiedFourChildContacts.eval_eq_read D clock flow hN Q p (.terminal 1) trivial x
  simpa [TiedFourChildContacts.nativeTree,TiedFourChildContacts.read,TiedFourChildContacts.terminalRead] using h

theorem scalarOccupiedForkTree_two_equal_eval (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (Q : ℕ → Level) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a : SpinAddress T) (p : Level) (x : ℝ) :
    (scalarOccupiedForkTree T [a,a]).eval D 0 Q p x = 1 := by
  rw [scalarOccupiedForkTree_two_equal_shape]
  change scalarCutTransition D 0 p 1 (fun _ => 1) x = 1
  have h : p ≤ (1 : Level) := p.property.2
  exact scalarCutTransition_const D (TaggedLaterV3.responseScalarRow_admissible D clock) 0 p 1 h 1 x

theorem scalarOccupiedForkTree_two_distinct_eval (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (Q : ℕ → Level) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) (different : a ≠ b) (p s : Level) (hp : p ≤ s)
    (contact : meetLevel Q a b = s) (x : ℝ) :
    (scalarOccupiedForkTree T [a,b]).eval D 0 Q p x = tiedFourPairContinuation D p s x := by
  rw [scalarOccupiedForkTree_two_shape T a b different]
  let j := observationCommonLevel T a b
  have hJ : Q j = s := contact
  have hP : p ≤ Q j := hJ.symm ▸ hp
  have h := TiedFourChildContacts.eval_eq_read D clock flow hN Q p (.pair j 1 1) ⟨hP,trivial,trivial⟩ x
  simpa [TiedFourChildContacts.nativeTree,TiedFourChildContacts.read,TiedFourChildContacts.terminalRead,
    tiedFourPairContinuation,hJ,pow_two] using h

theorem scalarOccupiedForkTree_repeated_eval (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (Q : ℕ → Level) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) (different : a ≠ b) (p : Level)
    (hp : p ≤ meetLevel Q a b) (x : ℝ) :
    (scalarOccupiedForkTree T [a,b,a]).eval D 0 Q p x = scalarColumnGradient D p x := by
  let j := observationCommonLevel T a b
  have hP : p ≤ Q j := hp
  have time : Q j ≤ (1 : Level) := (Q j).property.2
  have hFlow := ((flow.2.2 D hN).2 (p : ℝ) (Q j : ℝ) x p.property.1 hP time).2.1
  rcases scalarOccupiedForkTree_repeated_shape T a b different with h | h
  · rw [h]
    have hRead := TiedFourChildContacts.eval_eq_read D clock flow hN Q p
      (.pair j 1 2) ⟨hP,trivial,trivial⟩ x
    refine Eq.trans ?_ hFlow
    simpa [TiedFourChildContacts.nativeTree,TiedFourChildContacts.read,TiedFourChildContacts.terminalRead]
      using hRead
  · rw [h]
    have hRead := TiedFourChildContacts.eval_eq_read D clock flow hN Q p
      (.pair j 2 1) ⟨hP,trivial,trivial⟩ x
    refine Eq.trans ?_ hFlow
    simpa [TiedFourChildContacts.nativeTree,TiedFourChildContacts.read,TiedFourChildContacts.terminalRead]
      using hRead

end SKUpper.Route
