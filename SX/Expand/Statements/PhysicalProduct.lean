module
public import SX.Expand.Statements.PhysicalSpine

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Heat.Spine UpperFlank

def expPhysFill (D : Trial) {j : ℕ} (v : Fin j → Path.PairSpin D) :
    JointName j → Configuration D.N
  | (none,_) => default
  | (some i,false) => (v i).1
  | (some i,true) => (v i).2

def expPhysProject (D : Trial) {j : ℕ} (x : JointTimes j)
    (y : SideOutcome D.N (comb (jointPast x.1))) (i : Fin j) : Path.PairSpin D :=
  (readSideName D _ y (.inl (some i,false)), readSideName D _ y (.inl (some i,true)))

def expPhysWeight (D : Trial) {j : ℕ} (x : JointTimes j) (v : Fin j → Path.PairSpin D)
    (ω : Sample D) : ℝ :=
  ∏ i, jointSpinWeight D (x.1 i) ω (v i).1 * jointSpinWeight D (x.1 i) ω (v i).2

def expPhysVersion (D : Trial) {j : ℕ} (x : JointTimes j) (G : JointTest j D.N)
    (ω : Sample D) : ℝ :=
  ∑ v, expPhysWeight D x v ω * G (expPhysFill D v)

def ExpPhysSideWeightStatement : Prop :=
  ∀ (D : Trial) (j : ℕ) (x : JointTimes j),
    (jointTree x).labels = (emptyNames (JointName j)).val →
    ∀ (v : Fin j → Path.PairSpin D) (ω : Sample D),
    let S := comb (jointPast x.1)
    (S.trialSideKernel D ω).real {y | expPhysProject D x y = v} = expPhysWeight D x v ω

def ExpPhysSideSumStatement : Prop :=
  ∀ (D : Trial) (j : ℕ) (x : JointTimes j) (G : JointTest j D.N),
    IgnoresMovingPair (D := D) G (none,false) (none,true) →
    ∀ ω : Sample D,
    let S := comb (jointPast x.1)
    jointSideAverage D x G ω =
      ∑ v, (S.trialSideKernel D ω).real {y | expPhysProject D x y = v} * G (expPhysFill D v)

def ExpPhysVersionStatement : Prop :=
  ∀ (D : Trial), 0 < D.ρ → ∀ j : ℕ,
    Measurable (fun z : (JointTimes j × JointTest j D.N) × Sample D =>
      expPhysVersion D z.1.1 z.1.2 z.2) ∧
    ∀ (x : JointTimes j) (G : JointTest j D.N),
    IgnoresMovingPair (D := D) G (none,false) (none,true) →
    ∀ ω : Sample D, jointSideAverage D x G ω = expPhysVersion D x G ω

end
end SKSharp
