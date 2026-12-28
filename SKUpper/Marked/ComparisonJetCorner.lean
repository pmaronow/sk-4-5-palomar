module
public import SKUpper.Marked.ComparisonJetBound
public import SKUpper.Marked.Leaves
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section

open Set
open scoped Topology BigOperators

namespace SKUpper.Marked
open QuantitativePaper

def SourceThirdSlopesStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (A : SourceChoices D), RealizedSourceChoices D A →
    ∀ (factors : List (RawTreeTest D)), (∀ X ∈ factors, 0 < X.arity) →
    ∀ (i j : Fin 2) (ζ : SourceParameters) (color : Fin 2),
      HasDerivWithinAt (fun x => sourceJet A (sourceAxis ζ color x) [i,j] factors)
        (sourceJet A ζ [i,j,color] factors) (Icc 0 1) (ζ color : ℝ)

private theorem exists_rawTestsBounded {D : Trial} (xs : List (RawTreeTest D))
    (hxs : ∀ X ∈ xs, 0 < X.arity) :
    ∃ B : ℝ, 1 ≤ B ∧ rawTestsBounded B xs := by
  induction xs with
  | nil => exact ⟨1,le_rfl,by simp [rawTestsBounded]⟩
  | cons X xs IH =>
    obtain ⟨B, hB, hBxs⟩ := IH (fun Y hY => hxs Y (by simp [hY]))
    let C := ∑ σ : Fin X.arity → SourceSpin D, |X.test σ|
    refine ⟨max B C, hB.trans (le_max_left _ _), ?_⟩
    intro Y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · refine ⟨hxs Y (by simp), fun σ => ?_⟩
      exact (Finset.single_le_sum (fun y _ => abs_nonneg (Y.test y)) (Finset.mem_univ σ)).trans
        (le_max_right B C)
    · exact rawTestsBounded_mono hBxs (le_max_left B C) Y hy

private theorem sourceSquare_axis (x y : ℝ) (c : Fin 2) (s : ℝ) :
    sourceAxis (squareParameters x y) c s =
      if c = 0 then squareParameters s y else squareParameters x s := by
  funext i
  fin_cases c <;> fin_cases i <;> simp [sourceAxis, squareParameters, Function.update]

theorem cornerContinuity_of_sourceThirdSlopes (normalize : RawNormalizationStatement)
    (slopes : SourceThirdSlopesStatement) : CornerContinuityStatement := by
  intro D K tag hD A hA factors hf i j _
  obtain ⟨B, hB1, hB⟩ := exists_rawTestsBounded factors hf
  let I : Set ℝ := Icc 0 1
  let L := rawTestArity factors
  let M := sourceJetEnvelope D 3 L B
  have hM : 0 ≤ M := sourceJetEnvelope_nonneg D 3 L (by linarith)
  have hbound (ζ : SourceParameters) (c : Fin 2) :
      |sourceJet A ζ [i,j,c] factors| ≤ M := by
    have hprob (k : ℕ) (H : HistoryTree k) := (normalize D K tag hD.2.1 hD.2.2 ζ).2
      H.original.depth H.original.level H.original.tree H.original.schedule.2.1
      H.original.schedule.1 H.original.schedule.2.2
    exact abs_sourceJet_le A ζ [i,j,c] factors L B hB1 le_rfl hB hprob
  let f := fun x y => sourceJet A (squareParameters x y) [i,j] factors
  have h₀ (x : ℝ) (hx : x ∈ I) (y : ℝ) :
      HasDerivWithinAt (fun s => f s y)
        (sourceJet A (squareParameters x y) [i,j,0] factors) I x := by
    have h := slopes D K tag hD A hA factors hf i j (squareParameters x y) 0
    simp only [sourceSquare_axis, ite_true] at h
    have coord : ((squareParameters x y 0 : Level) : ℝ) = x := by
      simp [squareParameters, sourceParameter, projIcc_of_mem _ hx]
    simpa only [f, coord] using h
  have h₁ (x y : ℝ) (hy : y ∈ I) :
      HasDerivWithinAt (f x)
        (sourceJet A (squareParameters x y) [i,j,1] factors) I y := by
    have h := slopes D K tag hD A hA factors hf i j (squareParameters x y) 1
    simp only [sourceSquare_axis, show (1 : Fin 2) ≠ 0 by decide, ite_false] at h
    have coord : ((squareParameters x y 1 : Level) : ℝ) = y := by
      simp [squareParameters, sourceParameter, projIcc_of_mem _ hy]
    simpa only [f, coord] using h
  have hx (x x' : ℝ) (hx : x ∈ I) (hx' : x' ∈ I) (y : ℝ) :
      |f x' y - f x y| ≤ M * |x'-x| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => h₀ s hs y) (fun s _ => by
        simpa only [Real.norm_eq_abs] using (hbound (squareParameters s y) 0)) (convex_Icc 0 1) hx hx'
  have hy (x y y' : ℝ) (hy : y ∈ I) (hy' : y' ∈ I) :
      |f x y' - f x y| ≤ M * |y'-y| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => h₁ x s hs) (fun s _ => by
        simpa only [Real.norm_eq_abs] using (hbound (squareParameters x s) 1)) (convex_Icc 0 1) hy hy'
  have hLip : LipschitzOnWith ⟨2*M, by positivity⟩ (Function.uncurry f) (I ×ˢ I) := by
    apply lipschitzOnWith_iff_dist_le_mul.2
    intro u hu v hv
    change dist (f u.1 u.2) (f v.1 v.2) ≤ (2*M) * max (dist u.1 v.1) (dist u.2 v.2)
    have hfirst := hx v.1 u.1 hv.1 hu.1 u.2
    have hsecond := hy v.1 v.2 u.2 hv.2 hu.2
    calc
      _ ≤ dist (f u.1 u.2) (f v.1 u.2) + dist (f v.1 u.2) (f v.1 v.2) :=
        dist_triangle _ _ _
      _ ≤ M * dist u.1 v.1 + M * dist u.2 v.2 := by
        simpa only [Real.dist_eq] using add_le_add hfirst hsecond
      _ ≤ _ := by
        have hleft := mul_le_mul_of_nonneg_left (le_max_left (dist u.1 v.1) (dist u.2 v.2)) hM
        have hright := mul_le_mul_of_nonneg_left (le_max_right (dist u.1 v.1) (dist u.2 v.2)) hM
        linarith
  have hzero : (0,0) ∈ I ×ˢ I := by simp [I]
  exact hLip.continuousOn _ hzero

end SKUpper.Marked
