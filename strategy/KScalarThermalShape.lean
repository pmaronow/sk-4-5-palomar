module
public import KScalarThermalSpine
public import ShortThermalParallel

@[expose] public section

open MeasureTheory Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat CompactShape SKSharp.Thermal

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

private theorem leafSide_ordered (a : Paper.Overlap) (L : List X) :
    forestClockOrdered a (leafSideForest L) (leafSideClocks L) := by
  induction L with
  | nil => trivial
  | cons x L ih => exact ⟨trivial,ih⟩

private theorem selectedPivot_scalar (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a : Paper.Overlap) (x : X) (v : ℝ) :
    scalarTreeValue β μ a (selectTreeMarks keep (.leaf (x ::ₘ 0))) v =
      scalarMagnetization β μ a v^(if keep x then 1 else 0) := by
  simp only [selectTreeMarks,scalarTreeValue,Multiset.filter_cons]
  cases keep x <;> simp

private theorem leafSide_scalar (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a : Paper.Overlap) (L : List X) (v : ℝ) :
    scalarForestValue β μ a (selectForestMarks keep (realizeForest (leafSideForest L) (leafSideClocks L))) v =
      scalarMagnetization β μ a v^(L.filter keep).length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have hx := selectedPivot_scalar β μ keep a x v
    change scalarTreeValue β μ a (selectTreeMarks keep (.leaf (x ::ₘ 0))) v *
      scalarForestValue β μ a (selectForestMarks keep (realizeForest (leafSideForest L) (leafSideClocks L))) v = _
    rw [hx,ih]
    cases hk : keep x <;> simp [hk,pow_succ,mul_comm]

private theorem leafSpine_value (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool) (x : X)
    (U Q P : List X) (p q u : Paper.Overlap) (hpq : p ≤ q) (hqu : q ≤ u) :
    scalarRootValue β μ (selectTreeMarks keep (realize (leafSpineShape x U Q P) (leafSpineClocks x U Q P p q u))) =
      scalarSpineValue β μ p q u (P.filter keep).length (Q.filter keep).length
        ((if keep x then 1 else 0)+(U.filter keep).length) := by
  unfold scalarRootValue scalarSpineValue
  simp only [leafSpineShape,leafSpineClocks,threeSpineShape,threeSpineClocks,twoSpineShape,twoSpineClocks,
    realize,realizeForest,selectTreeMarks,selectForestMarks,scalarTreeValue,scalarForestValue,
    max_eq_right (show (0:Paper.Overlap) ≤ p from p.property.1),max_eq_right hpq,max_eq_right hqu,leafSide_scalar]
  let F (w : ℝ) := scalarMagnetization β μ u w^((if keep x then 1 else 0)+(U.filter keep).length)
  have hU : (fun w => (if ((x ::ₘ 0 : Multiset X).filter (fun z => keep z = true)).card%2 = 0
      then 1 else scalarMagnetization β μ u w)*scalarMagnetization β μ u w^(U.filter keep).length) = F := by
    funext w
    change scalarTreeValue β μ u (selectTreeMarks keep (.leaf (x ::ₘ 0))) w * _ = _
    rw [selectedPivot_scalar]
    unfold F
    rw [pow_add]
  rw [hU]
  have hQ : (fun b => compactTransition β μ q u F b*scalarMagnetization β μ q b^(Q.filter keep).length) =
      fun b => scalarMagnetization β μ q b^(Q.filter keep).length*compactTransition β μ q u F b := by
    funext b
    exact mul_comm _ _
  rw [hQ]
  congr 1
  funext v
  exact mul_comm _ _

theorem nativeScalar_leafSpine_moment (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (keep : X → Bool) (x : X) (U Q P : List X) (p q u : Paper.Overlap) (hpq : p ≤ q) (hqu : q ≤ u) :
    (∫ σ, tensor (selectedScalarFeature keep) (leafSpineShape x U Q P) σ
      ∂spinLaw (scalarRestartSpinModel β hβ) μ s (leafSpineShape x U Q P) (leafSpineClocks x U Q P p q u)) =
      ∫ ω, (scalarPathMagnetization β μ p ω)^((P.filter keep).length)*
        (scalarPathMagnetization β μ q ω)^((Q.filter keep).length)*
        (scalarPathMagnetization β μ u ω)^((if keep x then 1 else 0)+(U.filter keep).length)
      ∂canonicalBrownianMeasure := by
  have hord : clockOrdered 0 (leafSpineShape x U Q P) (leafSpineClocks x U Q P p q u) :=
    ⟨p.property.1,⟨⟨hpq,⟨⟨hqu,⟨trivial,leafSide_ordered u U⟩⟩,leafSide_ordered q Q⟩⟩,leafSide_ordered p P⟩⟩
  rw [nativeScalarSpinLaw_selectedProduct β hβ μ s keep _ _ hord,leafSpine_value β μ keep x U Q P p q u hpq hqu,
    scalarSpineValue_eq_path β hβ.ne' μ p q u hpq hqu]

private theorem leafTwoSpine_value (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool) (x : X)
    (Q P : List X) (p q : Paper.Overlap) (hpq : p ≤ q) :
    scalarRootValue β μ (selectTreeMarks keep (realize (twoSpineShape (x ::ₘ 0) (leafSideForest Q) (leafSideForest P))
      (twoSpineClocks p q (leafSideClocks Q) (leafSideClocks P)))) =
      scalarSpineValue β μ p q q (P.filter keep).length ((if keep x then 1 else 0)+(Q.filter keep).length) 0 := by
  unfold scalarRootValue scalarSpineValue
  simp only [twoSpineShape,twoSpineClocks,realize,realizeForest,selectTreeMarks,selectForestMarks,scalarTreeValue,
    scalarForestValue,max_eq_right (show (0:Paper.Overlap) ≤ p from p.property.1),max_eq_right hpq,
    leafSide_scalar,pow_zero,compactTransition_const,mul_one]
  let F (w : ℝ) := scalarMagnetization β μ q w^((if keep x then 1 else 0)+(Q.filter keep).length)
  have hQ : (fun w => (if ((x ::ₘ 0 : Multiset X).filter (fun z => keep z = true)).card%2 = 0
      then 1 else scalarMagnetization β μ q w)*scalarMagnetization β μ q w^(Q.filter keep).length) = F := by
    funext w
    change scalarTreeValue β μ q (selectTreeMarks keep (.leaf (x ::ₘ 0))) w * _ = _
    rw [selectedPivot_scalar]
    unfold F
    rw [pow_add]
  rw [hQ]
  congr 1
  funext v
  exact mul_comm _ _

theorem nativeScalar_leafTwoSpine_moment (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (keep : X → Bool) (x : X) (Q P : List X) (p q : Paper.Overlap) (hpq : p ≤ q) :
    let t := twoSpineShape (x ::ₘ 0) (leafSideForest Q) (leafSideForest P)
    let c := twoSpineClocks (A := (x ::ₘ 0)) p q (leafSideClocks Q) (leafSideClocks P)
    (∫ σ, tensor (selectedScalarFeature keep) t σ ∂spinLaw (scalarRestartSpinModel β hβ) μ s t c) =
      ∫ ω, (scalarPathMagnetization β μ p ω)^((P.filter keep).length)*
        (scalarPathMagnetization β μ q ω)^((if keep x then 1 else 0)+(Q.filter keep).length)
      ∂canonicalBrownianMeasure := by
  intro t c
  have hord : clockOrdered 0 t c :=
    ⟨p.property.1,⟨⟨hpq,⟨trivial,leafSide_ordered q Q⟩⟩,leafSide_ordered p P⟩⟩
  rw [nativeScalarSpinLaw_selectedProduct β hβ μ s keep t c hord,leafTwoSpine_value β μ keep x Q P p q hpq,
    scalarSpineValue_eq_path β hβ.ne' μ p q q hpq le_rfl]
  simp only [pow_zero,mul_one]

end
end SKSharp.Scalar
