module
public import SX.Long.Statements.ExteriorTwig

@[expose] public section
open Set SKUpper
open scoped Classical

namespace SKSharp.Long.Proofs
noncomputable section

open Heat Heat.MarkedNames Heat.Sites LongTwig Scalar UpperFlank

public theorem ExteriorScalarTwig : SKSharp.Long.Exterior.ScalarTwigStatement := by
  intro D geom mass i j hij u q y keep γ μ t a S Z
  let old : X := .inl (side u.1)
  let x : X := mark i u.2.2.1
  let z : X := mark j u.2.2.2
  let R := (CompactTree.twig old).run (Scalar.nativeScalarWeights μ D.s) t [x,z]
    (fun U => Scalar.maskedScalarTree γ μ t keep U y)
  have hOld : keep old = false := by
    simp [keep, old, siteMask, siteMarkMask, keepPair, side, current]
  have hx : keep x = true := by
    simp [keep, x, siteMask, siteMarkMask, keepPair, mark]
  have hz : keep z = true := by
    simp [keep, z, siteMask, siteMarkMask, keepPair, mark]
  have hγ : γ ≠ 0 := by
    dsimp [γ]
    exact (Real.sqrt_pos.mpr geom.2.2.1).ne'
  have hs : D.s ∈ Icc (0 : ℝ) 1 :=
    ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have e : Z = R := by
    dsimp [Z, R, S, old, x, z, γ, μ, t]
    simpa [CompactTree.retimeClocks] using
      (trial_signed_run_retime D (WeakClock.of_upper geom) mass q
        [mark i u.2.2.1, mark j u.2.2.2]
        (.twig (.inl (side u.1))) trivial
        (by intro r P he; cases he)
        (fun U => Scalar.maskedScalarTree (Real.sqrt (scalarSpeed D)) (imageProfile D)
          (varianceMap D q) keep U y))
  have hCDF : Paper.parisiCDF μ t = cdf D q := by
    dsimp [μ, t, imageCDF]
    exact (mass.1 q).1
  have hExact : R = a * Paper.parisiHessian γ μ (t, y) +
      a ^ 2 * Scalar.scalarMagnetization γ μ t y ^ 2 := by
    have h := UpperFlank.exteriorTwig_two_choices γ hγ μ D.s hs mass.2.1 t
      keep old x z hOld hx hz y
    rw [hCDF] at h
    simpa [R, a] using h
  have hBetween : R ∈ Icc 0 a := by
    have h := UpperFlank.exteriorTwig_two_choices_between γ hγ μ D.s hs mass.2.1 t
      keep old x z hOld hx hz y
    rw [hCDF] at h
    simpa [R, a] using h
  constructor
  · exact e.trans hExact
  · rw [e]
    exact hBetween

end
end SKSharp.Long.Proofs
