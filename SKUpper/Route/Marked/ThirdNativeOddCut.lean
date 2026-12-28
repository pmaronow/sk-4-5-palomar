module
public import SKUpper.Assemblies.VI.ReservedScalarSeparatedMomentV5
public import SKUpper.Route.RawOddScalarCut
import all SKUpper.Assemblies.VI.ReservedScalarSeparatedMomentV5
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper QuantitativeFollowup
open scoped Classical NNReal ENNReal
namespace SKUpper.Route.MarkedHeat.ThirdNative
open private scalarRootPrefix scalarRootReadout rootReadout_advanceV5 rootReadout_fork_leV5
  from SKUpper.Assemblies.VI.ReservedScalarSeparatedMomentV5

inductive ForkCut : {d : ℕ} → FiniteTerminalGenealogy d → Type
  | here {d : ℕ} (T U : FiniteTerminalGenealogy d) : ForkCut (.fork T U)
  | advance {d : ℕ} {T : FiniteTerminalGenealogy d} (c : ForkCut T) : ForkCut (.advance T)
  | left {d : ℕ} {T U : FiniteTerminalGenealogy d} (c : ForkCut T) : ForkCut (.fork T U)
  | right {d : ℕ} {T U : FiniteTerminalGenealogy d} (c : ForkCut U) : ForkCut (.fork T U)

def ForkCut.index : {d : ℕ} → {T : FiniteTerminalGenealogy d} → ForkCut T → ℕ
  | d, _, .here _ _ => d
  | _, _, .advance c => c.index
  | _, _, .left c => c.index
  | _, _, .right c => c.index

def ForkCut.counts : {d : ℕ} → {T : FiniteTerminalGenealogy d} → ForkCut T →
    List (SpinAddress T) → ℕ × ℕ
  | _, _, .here _ _, L => ((reservedScalarLeftLeavesV5 L).length,(reservedScalarRightLeavesV5 L).length)
  | _, _, .advance c, L => c.counts L
  | _, _, .left c, L => c.counts (reservedScalarLeftLeavesV5 L)
  | _, _, .right c, L => c.counts (reservedScalarRightLeavesV5 L)

def cutCost (D : Trial) (nmax : ℕ) : ℝ :=
  ((nmax:ℝ)*Real.exp (scalarSpeed D))^2 * (2*scalarSpeed D+2*(scalarSpeed D)^2)

private theorem oddAtRoot (rows : RowKernelStatement) (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : Couplings 1) (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} (T U : FiniteTerminalGenealogy d) (L : List (SpinAddress (.fork T U)))
    (nmax : ℕ) (hLen : L.length ≤ nmax)
    (parityLeft : (-1 : ℝ)^(reservedScalarLeftLeavesV5 L).length = -1)
    (parityRight : (-1 : ℝ)^(reservedScalarRightLeavesV5 L).length = -1) :
    scalarRootReadout D g Q (.fork T U) L ≤ cutCost D nmax * (Q d : ℝ) := by
  let β := Real.sqrt (scalarSpeed D)
  let P := reservedScalarLeftLeavesV5 L
  let S := reservedScalarRightLeavesV5 L
  let F := reservedScalarTreeValueV5 D g Q T P
  let G := reservedScalarTreeValueV5 D g Q U S
  let C : ℝ≥0  := (nmax : ℝ≥0) * reservedScalarFlowGainV5 β 1
  obtain ⟨hF, eF⟩ := reservedScalarTreeValue_regularityV5 rows D clock mass g Q top mono T P
  obtain ⟨hG, eG⟩ := reservedScalarTreeValue_regularityV5 rows D clock mass g Q top mono U S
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
  have gain := (reservedScalarResponseRootForkBoundV5 D clock mass g (Q d) F G
    (hF.weaken (hold P.length hp)) (hG.weaken (hold S.length hs)) oF oG).2
  have c : (C : ℝ) = (nmax:ℝ)*Real.exp (scalarSpeed D) := by
    simp [C, reservedScalarFlowGainV5_coe, β, Real.sq_sqrt clock.2.2.1.le]
  change (∫ x, |F (x 0) * G (x 0)| ∂scalarRootPrefix D g (Q d)) ≤ _ at gain
  unfold scalarRootReadout
  simp_rw [reservedScalarTreeValue_forkV5 rows D clock mass g Q top mono T U L]
  apply gain.trans_eq
  rw [c]
  unfold cutCost
  ring

def scalarCutReadout (D : Trial) (g : Couplings 1) (Q : ℕ → Level)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) : ℝ :=
  ∫ x, |reservedScalarTreeValueV5 D g Q T L (x 0)| ∂edgeEndpoint (responseScalarRow D) g 0 (Q d) 0

theorem oddSelectedCut (rows : RowKernelStatement) (semi : RowSemigroupStatement)
    (D : Trial) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : Couplings 1) (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} {T : FiniteTerminalGenealogy d} (cut : ForkCut T) (nmax : ℕ)
    (L : List (SpinAddress T)) (hl : L.length ≤ nmax)
    (hLeft : (-1:ℝ)^(cut.counts L).1 = -1) (hRight : (-1:ℝ)^(cut.counts L).2 = -1) :
    scalarCutReadout D g Q T L ≤ cutCost D nmax * (Q cut.index : ℝ) := by
  induction cut with
  | here T U => exact oddAtRoot rows D clock mass g Q top mono T U L nmax hl hLeft hRight
  | @advance d T c ih =>
    exact (rootReadout_advanceV5 rows semi D clock mass g Q top mono T L).trans (ih L hl hLeft hRight)
  | @left d T U c ih =>
    have h := reservedScalarLeaves_lengthV5 L
    exact (rootReadout_fork_leV5 rows D clock mass g Q top mono T U L).1.trans
      (ih (reservedScalarLeftLeavesV5 L) (by omega) hLeft hRight)
  | @right d T U c ih =>
    have h := reservedScalarLeaves_lengthV5 L
    exact (rootReadout_fork_leV5 rows D clock mass g Q top mono T U L).2.trans
      (ih (reservedScalarRightLeavesV5 L) (by omega) hLeft hRight)

theorem oddCubicSelectedCut (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (g : Couplings 1) (Q : ℕ → Level)
    (top : Q 0 = 1) (mono : Antitone Q) {d : ℕ} {T : FiniteTerminalGenealogy d}
    (cut : ForkCut T) (L : List (SpinAddress T)) (hl : L.length ≤ 8)
    (hLeft : (-1:ℝ)^(cut.counts L).1 = -1) (hRight : (-1:ℝ)^(cut.counts L).2 = -1) :
    scalarCutReadout D g Q T L ≤ cutCost D 8 * (Q cut.index : ℝ) :=
  oddSelectedCut Marked.normalizedRowLawsV3.1 Marked.rowSemigroupV3 D clock mass g Q top mono
    cut 8 L hl hLeft hRight

end SKUpper.Route.MarkedHeat.ThirdNative
