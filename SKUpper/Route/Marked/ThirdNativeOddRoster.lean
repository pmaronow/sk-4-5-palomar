module
public import SKUpper.Route.Marked.ThirdNativeOddCut

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper QuantitativeFollowup
open scoped Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

def ForkCut.side : {d : ℕ} → {T : FiniteTerminalGenealogy d} → ForkCut T → SpinAddress T → Option Bool
  | _, _, .here T U => Sum.elim (fun _ : SpinAddress T => some false) (fun _ : SpinAddress U => some true)
  | _, _, .advance c => c.side
  | _, _, .left c => Sum.elim c.side (fun _ => none)
  | _, _, .right c => Sum.elim (fun _ => none) c.side

def pairArguments {A : Type} : List (A × A) → List A
  | [] => []
  | p :: ps => p.1 :: p.2 :: pairArguments ps

theorem pairArguments_length {A : Type} (P : List (A × A)) :
    (pairArguments P).length = 2 * P.length := by
  induction P with
  | nil => rfl
  | cons p ps h => simp only [pairArguments,List.length_cons,h]; omega

theorem ForkCut.counts_cons {d : ℕ} {T : FiniteTerminalGenealogy d} (cut : ForkCut T)
    (a : SpinAddress T) (L : List (SpinAddress T)) :
    cut.counts (a::L) =
      ((if cut.side a = some false then 1 else 0) + (cut.counts L).1,
       (if cut.side a = some true then 1 else 0) + (cut.counts L).2) := by
  induction cut with
  | here T U => cases a <;> simp [counts,side,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,Nat.add_comm]
  | advance c ih => exact ih a L
  | left c ih =>
    cases a <;> simp [counts,side,reservedScalarLeftLeavesV5,ih] <;> exact ⟨rfl,rfl⟩
  | right c ih =>
    cases a <;> simp [counts,side,reservedScalarRightLeavesV5,ih] <;> exact ⟨rfl,rfl⟩

theorem ForkCut.pair_parity {d : ℕ} {T : FiniteTerminalGenealogy d} (cut : ForkCut T)
    (P : List (SpinAddress T × SpinAddress T))
    (located : ∀ p ∈ P, (cut.side p.1).isSome = (cut.side p.2).isSome) :
    let n := P.countP fun p => decide (cut.side p.1 ≠ cut.side p.2)
    (-1:ℝ)^(cut.counts (pairArguments P)).1 = (-1:ℝ)^n ∧
      (-1:ℝ)^(cut.counts (pairArguments P)).2 = (-1:ℝ)^n := by
  induction P with
  | nil =>
    have he {d : ℕ} {T : FiniteTerminalGenealogy d} (c : ForkCut T) : c.counts [] = (0,0) := by
      induction c <;> simp_all [counts,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5]
    simp [pairArguments,he]
  | cons p ps ih =>
    obtain ⟨l,r⟩ := ih (fun e he => located e (List.mem_cons_of_mem _ he))
    have hp := located p List.mem_cons_self
    dsimp only at l r ⊢
    rw [pairArguments,cut.counts_cons,cut.counts_cons,List.countP_cons]
    simp only [pow_add,l,r]
    cases ha : cut.side p.1 with
    | none => cases hb : cut.side p.2 <;> simp_all
    | some a =>
      cases hb : cut.side p.2 with
      | none => simp_all
      | some b => cases a <;> cases b <;> simp_all [pow_succ]

theorem cubicCut_of_oddCrossings (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (g : Couplings 1) (Q : ℕ → Level)
    (top : Q 0 = 1) (mono : Antitone Q) {d : ℕ} {T : FiniteTerminalGenealogy d}
    (cut : ForkCut T) (P : List (SpinAddress T × SpinAddress T)) (hlen : P.length ≤ 4)
    (located : ∀ p ∈ P, (cut.side p.1).isSome = (cut.side p.2).isSome)
    (cross : (-1:ℝ)^(P.countP fun p => decide (cut.side p.1 ≠ cut.side p.2)) = -1) :
    scalarCutReadout D g Q T (pairArguments P) ≤ cutCost D 8 * (Q cut.index : ℝ) := by
  obtain ⟨l,r⟩ := cut.pair_parity P located
  apply oddCubicSelectedCut D clock mass g Q top mono cut (pairArguments P)
  · rw [pairArguments_length]; omega
  · exact l.trans cross
  · exact r.trans cross

end SKUpper.Route.MarkedHeat.ThirdNative
