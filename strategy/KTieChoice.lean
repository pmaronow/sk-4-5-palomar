module
public import KScalarTreeMark

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

def fork₂ (q : Paper.Overlap) (u v : CompactTree X) : CompactTree X :=
  .fork q (.cons u (.cons v .nil))

def fork₃ (q : Paper.Overlap) (u v w : CompactTree X) : CompactTree X :=
  .fork q (.cons u (.cons v (.cons w .nil)))

def fork₄ (q : Paper.Overlap) (u v w z : CompactTree X) : CompactTree X :=
  .fork q (.cons u (.cons v (.cons w (.cons z .nil))))

def retainedBinaryPairChoice (w : CompactWeights) (q : Paper.Overlap) (o p x y : X)
    (f : CompactTree X → ℝ) : ℝ :=
  let C (z c : X) := CompactTree.choose w z q (.twig c)
  let a := w.left q-2*w.right q
  C x o (fun u => C y p (fun v => f (fork₂ q u v)))+
  C y o (fun u => C x p (fun v => f (fork₂ q u v)))+
  a*(C x o (fun u => f (fork₃ q (.twig y) u (.twig p)))+
    C x p (fun v => f (fork₃ q (.twig y) (.twig o) v))+
    C y o (fun u => f (fork₃ q (.twig x) u (.twig p)))+
    C y p (fun v => f (fork₃ q (.twig x) (.twig o) v)))+
  a*(w.left q-3*w.right q)*f (fork₄ q (.twig y) (.twig x) (.twig o) (.twig p))

private theorem fork₂_value (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (q : Paper.Overlap) (u v : CompactTree X) (b : ℝ) :
    scalarTreeValue β μ q (fork₂ q u v) b = scalarTreeValue β μ q u b*scalarTreeValue β μ q v b := by
  rw [fork₂,scalarTreeValue_fork_on_level β hβ μ]
  simp only [scalarForestValue,mul_one]

private theorem fork₃_value (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (q : Paper.Overlap) (u v w : CompactTree X) (b : ℝ) :
    scalarTreeValue β μ q (fork₃ q u v w) b =
      scalarTreeValue β μ q u b*scalarTreeValue β μ q v b*scalarTreeValue β μ q w b := by
  rw [fork₃,scalarTreeValue_fork_on_level β hβ μ]
  simp only [scalarForestValue,mul_one,mul_assoc]

private theorem fork₄_value (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (q : Paper.Overlap) (u v w z : CompactTree X) (b : ℝ) :
    scalarTreeValue β μ q (fork₄ q u v w z) b =
      scalarTreeValue β μ q u b*scalarTreeValue β μ q v b*scalarTreeValue β μ q w b*scalarTreeValue β μ q z b := by
  rw [fork₄,scalarTreeValue_fork_on_level β hβ μ]
  simp only [scalarForestValue,mul_one,mul_assoc]

theorem retainedBinaryPairChoice_scalar (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s)
    (q : Paper.Overlap) (hq : (μ:Measure Paper.Overlap) {q} = 0)
    (o p x y : X) (b : ℝ) :
    retainedBinaryPairChoice (nativeScalarWeights μ s) q o p x y (fun T => scalarTreeValue β μ q T b) =
      2*parisiHessian β μ (q,b)^2 := by
  let A := parisiCDF μ q
  let m := scalarMagnetization β μ q b
  let h := parisiHessian β μ (q,b)
  let U := h+A*m^2
  let w := nativeScalarWeights μ s
  let f (T : CompactTree X) := scalarTreeValue β μ q T b
  have hM (c z : X) : CompactTree.choose w z q (.twig c) f = U :=
    scalarTwig_oneMark β hβ μ s hs hμ q c z b
  have h₂ (c d z z' : X) :
      CompactTree.choose w z q (.twig c) (fun t =>
        CompactTree.choose w z' q (.twig d) (fun u => f (fork₂ q t u))) = U*U := by
    have he (t u : CompactTree X) : f (fork₂ q t u) = f t*f u := fork₂_value β hβ μ q t u b
    simp only [he,chooseTwig_mulConst,hM]
    simp_rw [mul_comm (f _) U,chooseTwig_mulConst,hM]
  have h₃₁ (c d z z' : X) : CompactTree.choose w z q (.twig c)
      (fun u => f (fork₃ q (.twig z') u (.twig d))) = m^2*U := by
    have he (u : CompactTree X) : f (fork₃ q (.twig z') u (.twig d)) = m^2*f u := by
      simp only [f,fork₃_value β hβ μ,scalarTreeValue_twig,m]
      ring
    simp only [he,chooseTwig_mulConst,hM]
  have h₃₂ (c d z z' : X) : CompactTree.choose w z q (.twig d)
      (fun v => f (fork₃ q (.twig z') (.twig c) v)) = m^2*U := by
    have he (u : CompactTree X) : f (fork₃ q (.twig z') (.twig c) u) = m^2*f u := by
      simp only [f,fork₃_value β hβ μ,scalarTreeValue_twig,m,sq]
    simp only [he,chooseTwig_mulConst,hM]
  have h₄ : f (fork₄ q (.twig y) (.twig x) (.twig o) (.twig p)) = m^4 := by
    simp only [f,fork₄_value β hβ μ,scalarTreeValue_twig,m]
    ring
  change retainedBinaryPairChoice w q o p x y f = 2*h^2
  rw [retainedBinaryPairChoice]
  dsimp only
  rw [h₂,h₂,h₃₁,h₃₂,h₃₁,h₃₂,h₄]
  have hleft : w.left q = A := nativeScalarWeights_left_eq_right μ s q hq
  have hright : w.right q = A := rfl
  rw [hleft,hright]
  unfold U
  ring

theorem retainedBinaryPairChoice_const (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : Paper.Overlap)
    (hq : (μ:Measure Paper.Overlap) {q} = 0) (o p x y : X) :
    retainedBinaryPairChoice (nativeScalarWeights μ s) q o p x y (fun _ => 1) = 0 := by
  let w := nativeScalarWeights μ s
  let A := parisiCDF μ q
  have h₁ (c z : X) : CompactTree.choose w z q (.twig c) (fun _ => 1) = A :=
    scalarTwig_oneMark_const μ s hs hμ q c z
  have h₂ (c z : X) : CompactTree.choose w z q (.twig c) (fun _ => A) = A^2 := by
    have he : (fun _ : CompactTree X => A) = fun _ => A*(1:ℝ) := by simp
    rw [he,chooseTwig_mulConst,h₁,sq]
  have hleft : w.left q = A := nativeScalarWeights_left_eq_right μ s q hq
  have hright : w.right q = A := rfl
  change retainedBinaryPairChoice w q o p x y (fun _ => 1) = 0
  simp only [retainedBinaryPairChoice,h₁,h₂,hleft,hright]
  ring

theorem retainedBinaryPairChoice_mean (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s)
    (q : Paper.Overlap) (hq : (μ:Measure Paper.Overlap) {q} = 0)
    (o p x y : X) (D : ℝ) :
    (∫ ω, retainedBinaryPairChoice (nativeScalarWeights μ s) q o p x y
      (fun T => scalarTreeValue β μ q T (optimalStateReal β μ ω q))-
      D*retainedBinaryPairChoice (nativeScalarWeights μ s) q o p x y (fun _ => 1) ∂canonicalBrownianMeasure) =
      2*(∫ ω, C β μ q ω^2 ∂canonicalBrownianMeasure) := by
  simp_rw [retainedBinaryPairChoice_scalar β hβ μ s hs hμ q hq,
    retainedBinaryPairChoice_const μ s hs hμ q hq,mul_zero,sub_zero]
  rw [integral_const_mul]
  simp only [C,jetProcess,parisiSpatialJet_two]

end
end SKSharp.Scalar
