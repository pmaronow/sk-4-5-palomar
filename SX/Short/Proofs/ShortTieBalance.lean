module
public import SX.Short.Statements.TiesPair

namespace SKSharp.Short.Proofs

open SKSharp SKUpper SKSharp.UpperFlank

public theorem ShortTieBalance : SKSharp.ShortTieBalanceStatement := by
  intro d T hT H W hH hW q u hmem hign
  dsimp only
  intro h0 h2
  have hR := hT 0
  dsimp only at hR
  obtain ⟨-, -, -, -, -, -, -, -, hV⟩ := hR
  obtain ⟨hOff1, -, hMix, hOffScale⟩ := hV _ hmem _ hign
  have hsnoc : shortTieAppend ((![q], u) : JointTimes 1) = ![q, u] := by
    funext i
    fin_cases i <;> rfl
  have hmix1 : T.mixed 1 ((![q], u), shortTieClip d.D H q) =
      H * W * shortTieMixedValue d.D T H W q u := by
    have h := hMix (H * W) (mul_pos hH hW)
    refine h.trans ?_
    unfold shortTieMixedValue shortTieMixed
    rw [hsnoc]
  have hA : T.terms 1 ((![q], u), shortTieClip d.D H q) 1 =
      T.off 1 ((![q], u), shortTieClip d.D H q) := hOff1
  have hfun : (fun w => shortTieClip d.D H q w / H) =
      (fun w => H⁻¹ * shortTieClip d.D H q w) :=
    funext fun w => div_eq_inv_mul _ _
  have hB : T.off 1 ((![q], u), fun w => shortTieClip d.D H q w / H) =
      H⁻¹ * T.off 1 ((![q], u), shortTieClip d.D H q) := by
    rw [hfun]
    exact hOffScale H⁻¹
  have hOffEq : T.terms 1 ((![q], u), shortTieClip d.D H q) 1 =
      H * T.off 1 ((![q], u), fun w => shortTieClip d.D H q w / H) := by
    rw [hA, hB, ← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul]
  have hosg : SKSharp.oneSpinGap d.D u =
      1 - SKSharp.blend d.D * imageMultiplier d.D (varianceMap d.D u) := rfl
  have hE : shortTieError d.D T 1 ((![q], u), shortTieClip d.D H q) =
      T.terms 1 ((![q], u), shortTieClip d.D H q) 4 -
        SKSharp.blend d.D * T.mixed 1 ((![q], u), shortTieClip d.D H q) := rfl
  constructor
  · unfold ShortTieClipGate
    dsimp only
    linear_combination SKSharp.blend d.D * hmix1 - hE
  · unfold ShortTieClipBalance shortTieRemainder
    dsimp only
    rw [Fin.sum_univ_eight]
    linear_combination (clippedCovarianceAt d.D H u q) * hosg + h2 + h0 + hOffEq +
      SKSharp.blend d.D * hmix1 - hE

end SKSharp.Short.Proofs
