module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Calculus.TangentCone.Prod

@[expose] public section
noncomputable section

open Set
open scoped Topology

namespace SKUpper

theorem source_mixedWithin_corner (H : ℝ → ℝ → ℝ)
    (hH : ContDiffOn ℝ 2 (Function.uncurry H) (Icc 0 1 ×ˢ Icc 0 1)) :
    derivWithin (fun y => derivWithin (fun x => H x y) (Icc 0 1) 0) (Icc 0 1) 0 =
      derivWithin (fun x => derivWithin (H x) (Icc 0 1) 0) (Icc 0 1) 0 := by
  let I : Set ℝ := Icc 0 1
  let S : Set (ℝ × ℝ) := I ×ˢ I
  let f := Function.uncurry H
  let Df := fderivWithin ℝ f S
  let D2f := fderivWithin ℝ Df S (0,0)
  have hzero : (0 : ℝ) ∈ I := by simp [I]
  have hzero₂ : (0,0) ∈ S := ⟨hzero,hzero⟩
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc_zero_one
  have hS : UniqueDiffOn ℝ S := hI.prod hI
  have hi : (0,0) ∈ closure (interior S) := by
    simpa only [S, I, interior_prod_eq, interior_Icc, closure_prod_eq,
      closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] using hzero₂
  have hs := (hH (0,0) hzero₂).isSymmSndFDerivWithinAt (by simp) hS hi hzero₂
  have hF : ∀ z ∈ S, HasFDerivWithinAt f (Df z) S z :=
    fun z hz => (hH.differentiableOn two_ne_zero z hz).hasFDerivWithinAt
  have hD : HasFDerivWithinAt Df D2f S (0,0) :=
    ((hH.fderivWithin (m := 1) hS (by norm_num)).differentiableOn
      one_ne_zero (0,0) hzero₂).hasFDerivWithinAt
  have first (y : ℝ) (hy : y ∈ I) :
      derivWithin (fun x => H x y) I 0 = Df (0,y) (1,0) := by
    have hx := (hasDerivWithinAt_id (s := I) (x := (0 : ℝ))).prodMk
      (hasDerivWithinAt_const (s := I) (x := (0 : ℝ)) (c := y))
    have hd := (hF (0,y) ⟨hzero,hy⟩).comp_hasDerivWithinAt 0 hx
      (fun x hx => show (x,y) ∈ S from ⟨hx,hy⟩)
    exact hd.derivWithin (hI 0 hzero)
  have second (x : ℝ) (hx : x ∈ I) :
      derivWithin (H x) I 0 = Df (x,0) (0,1) := by
    have hy := (hasDerivWithinAt_const (s := I) (x := (0 : ℝ)) (c := x)).prodMk
      (hasDerivWithinAt_id (s := I) (x := (0 : ℝ)))
    have hd := (hF (x,0) ⟨hx,hzero⟩).comp_hasDerivWithinAt 0 hy
      (fun y hy => show (x,y) ∈ S from ⟨hx,hy⟩)
    exact hd.derivWithin (hI 0 hzero)
  have cross₁ :
      HasDerivWithinAt (fun y => Df (0,y) (1,0)) (D2f (0,1) (1,0)) I 0 := by
    have hy := (hasDerivWithinAt_const (s := I) (x := (0 : ℝ)) (c := (0 : ℝ))).prodMk
      (hasDerivWithinAt_id (s := I) (x := (0 : ℝ)))
    have hdy := hD.comp_hasDerivWithinAt 0 hy
      (fun y hy => show (0,y) ∈ S from ⟨hzero,hy⟩)
    simpa using hdy.clm_apply
      (hasDerivWithinAt_const (s := I) (x := (0 : ℝ)) (c := ((1,0) : ℝ × ℝ)))
  have cross₂ :
      HasDerivWithinAt (fun x => Df (x,0) (0,1)) (D2f (1,0) (0,1)) I 0 := by
    have hx := (hasDerivWithinAt_id (s := I) (x := (0 : ℝ))).prodMk
      (hasDerivWithinAt_const (s := I) (x := (0 : ℝ)) (c := (0 : ℝ)))
    have hdx := hD.comp_hasDerivWithinAt (f := fun x : ℝ => (x,0)) 0 hx
      (fun x hx => show (x,0) ∈ S from ⟨hx,hzero⟩)
    simpa using hdx.clm_apply
      (hasDerivWithinAt_const (s := I) (x := (0 : ℝ)) (c := ((0,1) : ℝ × ℝ)))
  rw [(cross₁.congr_of_mem first hzero).derivWithin (hI 0 hzero),
    (cross₂.congr_of_mem second hzero).derivWithin (hI 0 hzero)]
  exact hs (0,1) (1,0)

end SKUpper
