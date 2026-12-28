module
public import SKUpper.Route.TaggedTiedFourOccupiedChildren

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy

namespace SKUpper.Route

private theorem occupied_empty_shape {d : ℕ} (T : FiniteTerminalGenealogy d) :
    scalarOccupiedForkTree T [] = .terminal 0 := by
  induction T with
  | leaf => rfl
  | advance _ ih => exact ih
  | fork _ _ _ ih =>
    simpa [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5] using ih

theorem scalarOccupiedForkTree_empty_eval (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (Q : ℕ → Level) (a : Level) (x : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d) :
    (scalarOccupiedForkTree T []).eval D 0 Q a x = 1 := by
  rw [occupied_empty_shape]
  simpa [TiedFourChildContacts.nativeTree,TiedFourChildContacts.read,TiedFourChildContacts.terminalRead]
    using TiedFourChildContacts.eval_eq_read D clock flow hN Q a (.terminal 0) trivial x

end SKUpper.Route
