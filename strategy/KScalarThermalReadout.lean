module
public import KScalarThermalShape

@[expose] public section

open MeasureTheory Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat CompactShape SKSharp.Thermal

namespace SKSharp.Scalar
noncomputable section

def oldNewSelection (activeA : Bool) (i : Fin 5) : Bool :=
  if activeA then decide (i = 1 ∨ i = 2) else decide (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4)

def parallelSelection (activeA : Bool) (i : Fin 6) : Bool :=
  if activeA then decide (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3)
  else decide (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5)

def twigSelection (activeA : Bool) (i : Fin 6) : Bool :=
  if activeA then parallelSelection true i else decide (i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 5)

def nativeOldNewMoment (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (p q : Paper.Overlap) (activeA : Bool) : ℝ :=
  ∫ σ, tensor (selectedScalarFeature (oldNewSelection activeA)) oldNewShape σ
    ∂oldNewNativeLaw (scalarRestartSpinModel β hβ) μ s p q

def nativeParallelMoment (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (p q u : Paper.Overlap) (activeA : Bool) : ℝ :=
  ∫ σ, tensor (selectedScalarFeature (parallelSelection activeA)) parallelShape σ
    ∂spinLaw (scalarRestartSpinModel β hβ) μ s parallelShape
      (leafSpineClocks (0:Fin 6) [2] [1] [3,4,5] p q u)

def nativeTwigMoment (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (p t q : Paper.Overlap) (activeA : Bool) : ℝ :=
  ∫ σ, tensor (selectedScalarFeature (twigSelection activeA)) parallelShape σ
    ∂spinLaw (scalarRestartSpinModel β hβ) μ s parallelShape
      (leafSpineClocks (0:Fin 6) [2] [1] [3,4,5] p t q)

private theorem nativeOldNewMoment_A (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (p q : Paper.Overlap) (hpq : p ≤ q) :
    nativeOldNewMoment β hβ μ s p q true =
      ∫ ω, (scalarPathMagnetization β μ p ω)^2 ∂canonicalBrownianMeasure := by
  let keep := oldNewSelection true
  have h := nativeScalar_leafTwoSpine_moment β hβ μ s keep (0:Fin 5) [1] [2,3,4] p q hpq
  have hP : (([2,3,4]:List (Fin 5)).filter keep).length = 1 := by decide
  have hQ : (if keep 0 then 1 else 0)+(([1]:List (Fin 5)).filter keep).length = 1 := by decide
  change nativeOldNewMoment β hβ μ s p q true = _ at h
  simp only [hP,hQ,pow_one] at h
  calc
    _ = ∫ ω, (scalarPathMagnetization β μ p ω)^1*(scalarPathMagnetization β μ p ω)^0*
        scalarPathMagnetization β μ q ω ∂canonicalBrownianMeasure := by simpa only [pow_one,pow_zero,mul_one] using h
    _ = _ := by
      simpa only [Nat.zero_add,pow_one,pow_two] using scalarPathPowers_merge_last_sign β hβ.ne' μ p p q le_rfl hpq 1 0

private theorem nativeOldNewMoment_D (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (p q : Paper.Overlap) (hpq : p ≤ q) :
    nativeOldNewMoment β hβ μ s p q false =
      ∫ ω, (scalarPathMagnetization β μ p ω)^2*(scalarPathMagnetization β μ q ω)^2 ∂canonicalBrownianMeasure := by
  let keep := oldNewSelection false
  have h := nativeScalar_leafTwoSpine_moment β hβ μ s keep (0:Fin 5) [1] [2,3,4] p q hpq
  have hP : (([2,3,4]:List (Fin 5)).filter keep).length = 2 := by decide
  have hQ : (if keep 0 then 1 else 0)+(([1]:List (Fin 5)).filter keep).length = 2 := by decide
  change nativeOldNewMoment β hβ μ s p q false = _ at h
  simpa only [hP,hQ] using h

theorem nativeOldNewMoment_sub_eq (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (p q : Paper.Overlap) (hpq : p ≤ q) :
    nativeOldNewMoment β hβ μ s p q true-nativeOldNewMoment β hβ μ s p q false = coefficientA β μ p q := by
  have hp : Integrable (fun ω => (scalarPathMagnetization β μ p ω)^2) canonicalBrownianMeasure := by
    simpa only [pow_zero,mul_one] using integrable_scalarPathPowers β hβ.ne' μ p q q 2 0 0
  have hq : Integrable (fun ω => (scalarPathMagnetization β μ p ω)^2*(scalarPathMagnetization β μ q ω)^2)
      canonicalBrownianMeasure := by
    simpa only [pow_zero,mul_one] using integrable_scalarPathPowers β hβ.ne' μ p q q 2 2 0
  rw [nativeOldNewMoment_A β hβ μ s p q hpq,nativeOldNewMoment_D β hβ μ s p q hpq,←integral_sub hp hq,coefficientA]
  apply integral_congr_ae
  exact .of_forall fun ω => by ring

private theorem nativeParallelMoment_A (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (p q u : Paper.Overlap) (hpq : p ≤ q) (hqu : q ≤ u) :
    nativeParallelMoment β hβ μ s p q u true =
      ∫ ω, scalarPathMagnetization β μ p ω*scalarPathMagnetization β μ q ω*
        (scalarPathMagnetization β μ u ω)^2 ∂canonicalBrownianMeasure := by
  let keep := parallelSelection true
  have h := nativeScalar_leafSpine_moment β hβ μ s keep (0:Fin 6) [2] [1] [3,4,5] p q u hpq hqu
  have hP : (([3,4,5]:List (Fin 6)).filter keep).length = 1 := by decide
  have hQ : (([1]:List (Fin 6)).filter keep).length = 1 := by decide
  have hU : (if keep 0 then 1 else 0)+(([2]:List (Fin 6)).filter keep).length = 2 := by decide
  change nativeParallelMoment β hβ μ s p q u true = _ at h
  simpa only [hP,hQ,hU,pow_one] using h

private theorem nativeParallelMoment_D (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (p q u : Paper.Overlap) (hpq : p ≤ q) (hqu : q ≤ u) :
    nativeParallelMoment β hβ μ s p q u false =
      ∫ ω, (scalarPathMagnetization β μ p ω)^2*(scalarPathMagnetization β μ q ω)^2 ∂canonicalBrownianMeasure := by
  let keep := parallelSelection false
  have h := nativeScalar_leafSpine_moment β hβ μ s keep (0:Fin 6) [2] [1] [3,4,5] p q u hpq hqu
  have hP : (([3,4,5]:List (Fin 6)).filter keep).length = 2 := by decide
  have hQ : (([1]:List (Fin 6)).filter keep).length = 1 := by decide
  have hU : (if keep 0 then 1 else 0)+(([2]:List (Fin 6)).filter keep).length = 1 := by decide
  change nativeParallelMoment β hβ μ s p q u false = _ at h
  rw [hP,hQ,hU] at h
  exact h.trans (by simpa only [pow_one] using scalarPathPowers_merge_last_sign β hβ.ne' μ p q u hpq hqu 2 1)

theorem nativeParallelMoment_sub_eq (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (p q u : Paper.Overlap) (hpq : p ≤ q) (hqu : q ≤ u) :
    nativeParallelMoment β hβ μ s p q u true-nativeParallelMoment β hβ μ s p q u false =
      coefficientC β μ p q u := by
  have hp : Integrable (fun ω => scalarPathMagnetization β μ p ω*scalarPathMagnetization β μ q ω*
      (scalarPathMagnetization β μ u ω)^2) canonicalBrownianMeasure := by
    simpa only [pow_one] using integrable_scalarPathPowers β hβ.ne' μ p q u 1 1 2
  have hq : Integrable (fun ω => (scalarPathMagnetization β μ p ω)^2*(scalarPathMagnetization β μ q ω)^2)
      canonicalBrownianMeasure := by
    simpa only [pow_zero,mul_one] using integrable_scalarPathPowers β hβ.ne' μ p q q 2 2 0
  rw [nativeParallelMoment_A β hβ μ s p q u hpq hqu,nativeParallelMoment_D β hβ μ s p q u hpq hqu,←integral_sub hp hq]
  exact (coefficientC_eq_moment β hβ.ne' μ hpq hqu).symm

theorem nativeParallelMoment_sub_eq_same (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (p q : Paper.Overlap) (hpq : p ≤ q) :
    nativeParallelMoment β hβ μ s p q q true-nativeParallelMoment β hβ μ s p q q false = coefficientB β μ p q := by
  rw [nativeParallelMoment_sub_eq β hβ μ s p q q hpq le_rfl,coefficientC_eq_moment β hβ.ne' μ hpq le_rfl,coefficientB]
  apply integral_congr_ae
  exact .of_forall fun ω => by ring

private theorem nativeTwigMoment_D (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (p t q : Paper.Overlap) (hpt : p ≤ t) (htq : t ≤ q) :
    nativeTwigMoment β hβ μ s p t q false =
      ∫ ω, (scalarPathMagnetization β μ p ω)^2*(scalarPathMagnetization β μ q ω)^2 ∂canonicalBrownianMeasure := by
  let keep := twigSelection false
  have h := nativeScalar_leafSpine_moment β hβ μ s keep (0:Fin 6) [2] [1] [3,4,5] p t q hpt htq
  have hP : (([3,4,5]:List (Fin 6)).filter keep).length = 2 := by decide
  have hT : (([1]:List (Fin 6)).filter keep).length = 0 := by decide
  have hQ : (if keep 0 then 1 else 0)+(([2]:List (Fin 6)).filter keep).length = 2 := by decide
  change nativeTwigMoment β hβ μ s p t q false = _ at h
  simpa only [hP,hT,hQ,pow_zero,mul_one] using h

theorem nativeTwigMoment_sub_eq (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (p t q : Paper.Overlap) (hpt : p ≤ t) (htq : t ≤ q) :
    nativeTwigMoment β hβ μ s p t q true-nativeTwigMoment β hβ μ s p t q false = coefficientD β μ p t q := by
  have hp : Integrable (fun ω => scalarPathMagnetization β μ p ω*scalarPathMagnetization β μ t ω*
      (scalarPathMagnetization β μ q ω)^2) canonicalBrownianMeasure := by
    simpa only [pow_one] using integrable_scalarPathPowers β hβ.ne' μ p t q 1 1 2
  have hq : Integrable (fun ω => (scalarPathMagnetization β μ p ω)^2*(scalarPathMagnetization β μ q ω)^2)
      canonicalBrownianMeasure := by
    simpa only [pow_zero,mul_one] using integrable_scalarPathPowers β hβ.ne' μ p q q 2 2 0
  change nativeParallelMoment β hβ μ s p t q true-nativeTwigMoment β hβ μ s p t q false = _
  rw [nativeParallelMoment_A β hβ μ s p t q hpt htq,nativeTwigMoment_D β hβ μ s p t q hpt htq,←integral_sub hp hq]
  rfl

end
end SKSharp.Scalar
