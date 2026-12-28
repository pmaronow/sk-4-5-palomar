module
public import SX.Move.Statements.Link

namespace SKSharp.Move.Proofs

open SKSharp.Heat.Placement SKSharp.Heat.Sites

private def sendInv {j : ℕ} : JointName (j+1) → JointName j ⊕ Bool
  | (none, b) => .inl (none, b)
  | (some i, b) => Fin.lastCases (motive := fun _ => JointName j ⊕ Bool)
      (.inr b) (fun k => .inl (some k, b)) i

private def sendEquiv (j : ℕ) : (JointName j ⊕ Bool) ≃ JointName (j+1) where
  toFun := moveSend
  invFun := sendInv
  left_inv := by
    rintro (⟨_|i,b⟩|b) <;> simp [sendInv, moveSend]
  right_inv := by
    rintro ⟨_|i,b⟩
    · simp [sendInv, moveSend]
    · refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [sendInv, moveSend]

private theorem send_bij (j : ℕ) : Function.Bijective (@moveSend j) :=
  (sendEquiv j).bijective

private theorem send_past {j : ℕ} (x : JointTimes j) :
    renameObservations (renameObserved (@moveSend j))
      (jointAugment (jointPast x.1) x.2) = jointPast (Fin.snoc x.1 x.2) := by
  simp only [jointPast, jointAugment, jointInclusion, renameObservations, renameObserved,
    moveSend, List.map_append, List.map_ofFn, List.map_cons, List.map_nil,
    List.ofFn_succ', List.concat_eq_append, Fin.snoc_castSucc, Fin.snoc_last,
    Function.Embedding.coeFn_mk, Sum.map_inl]
  rfl

public theorem Send : SKSharp.MoveSendStatement := by
  intro j
  exact ⟨send_bij j, fun x _ => send_past x⟩

end SKSharp.Move.Proofs
