module
public import SKUpper.Route.Marked.ThirdNativeScalarDescent
public import SKUpper.Route.Marked.ThirdNativeScalarRoot

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup FiniteTerminalGenealogy
open scoped NNReal
namespace SKUpper.Route.MarkedHeat.ThirdNative.ScalarCutDomain
private theorem oddAtRoot (D : Trial)
    (law : ScalarCutDomain D) (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} (T U : FiniteTerminalGenealogy d) (L : List (SpinAddress (.fork T U)))
    (nmax : ℕ) (hLen : L.length ≤ nmax)
    (parityLeft : (-1 : ℝ)^(reservedScalarLeftLeavesV5 L).length = -1)
    (parityRight : (-1 : ℝ)^(reservedScalarRightLeavesV5 L).length = -1) :
    scalarCutReadout D 0 Q (.fork T U) L ≤ cutCost D nmax * (Q d : ℝ) := by
  let β := Real.sqrt (scalarSpeed D)
  let P := reservedScalarLeftLeavesV5 L
  let S := reservedScalarRightLeavesV5 L
  let F := reservedScalarTreeValueV5 D 0 Q T P
  let G := reservedScalarTreeValueV5 D 0 Q U S
  let C : ℝ≥0  := (nmax : ℝ≥0) * reservedScalarFlowGainV5 β 1
  obtain ⟨hF, eF⟩ := law.regularity Q top mono T P
  obtain ⟨hG, eG⟩ := law.regularity Q top mono U S
  have hold (n : ℕ) (hn : n ≤ nmax) : (n : ℝ≥0) * reservedScalarFlowGainV5 β (1-(Q d : ℝ)) ≤ C := by
    have hg : (reservedScalarFlowGainV5 β (1-(Q d : ℝ)) : ℝ) ≤ reservedScalarFlowGainV5 β 1 := by
      rw [reservedScalarFlowGainV5_coe, reservedScalarFlowGainV5_coe]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ (Q d).property.1) (sq_nonneg _))
    change (↑((n : ℝ≥0) * reservedScalarFlowGainV5 β (1-(Q d : ℝ))) : ℝ) ≤ (C : ℝ)
    have hN : (n : ℝ) ≤ (nmax : ℝ) := by exact_mod_cast hn
    simp only [C, NNReal.coe_mul, NNReal.coe_natCast]
    exact mul_le_mul hN hg (reservedScalarFlowGainV5 β (1-(Q d : ℝ))).coe_nonneg (Nat.cast_nonneg _)
  have hp : P.length ≤ nmax := by
    dsimp only [P]
    have hl := reservedScalarLeaves_lengthV5 L
    omega
  have hs : S.length ≤ nmax := by
    dsimp only [S]
    have hl := reservedScalarLeaves_lengthV5 L
    omega
  have oF : Function.Odd F := fun x => by simpa only [P, parityLeft, neg_one_mul] using eF x
  have oG : Function.Odd G := fun x => by simpa only [S, parityRight, neg_one_mul] using eG x
  have gain := (law.rootForkBound 0 (Q d) F G
    (hF.weaken (hold P.length hp)) (hG.weaken (hold S.length hs)) oF oG).2
  have c : (C : ℝ) = (nmax:ℝ)*Real.exp (scalarSpeed D) := by
    simp [C, reservedScalarFlowGainV5_coe, β, Real.sq_sqrt law.speed.le]
  change (∫ x, |F (x 0) * G (x 0)| ∂edgeEndpoint (responseScalarRow D) 0 0 (Q d) 0) ≤ _ at gain
  unfold scalarCutReadout
  simp_rw [law.fork Q mono T U L]
  apply gain.trans_eq
  rw [c]
  unfold cutCost
  ring

theorem oddCut (rows : RowKernelStatement) (semi : RowSemigroupStatement)
    (D : Trial) (law : ScalarCutDomain D) (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} {T : FiniteTerminalGenealogy d} (cut : ForkCut T) (nmax : ℕ)
    (L : List (SpinAddress T)) (hl : L.length ≤ nmax)
    (hLeft : (-1:ℝ)^(cut.counts L).1 = -1) (hRight : (-1:ℝ)^(cut.counts L).2 = -1) :
    scalarCutReadout D 0 Q T L ≤ cutCost D nmax * (Q cut.index : ℝ) := by
  induction cut with
  | here T U => exact oddAtRoot D law Q top mono T U L nmax hl hLeft hRight
  | @advance d T c ih =>
    exact (rootAdvance rows semi law Q top mono T L).trans (ih L hl hLeft hRight)
  | @left d T U c ih =>
    have h := reservedScalarLeaves_lengthV5 L
    exact (rootFork rows law Q top mono T U L).1.trans
      (ih (reservedScalarLeftLeavesV5 L) (by omega) hLeft hRight)
  | @right d T U c ih =>
    have h := reservedScalarLeaves_lengthV5 L
    exact (rootFork rows law Q top mono T U L).2.trans
      (ih (reservedScalarRightLeavesV5 L) (by omega) hLeft hRight)

end SKUpper.Route.MarkedHeat.ThirdNative.ScalarCutDomain
