module
public import ShortThermalStarScalarRead
public import ShortThermalScalarOldArm

@[expose] public section

open MeasureTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

theorem finSix_exists (P : Fin 6 → Prop) : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 ∨ P 4 ∨ P 5 := by
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i <;> tauto
  · rintro (h|h|h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩

theorem finFive_prod {α : Type*} [CommMonoid α] (f : Fin 5 → α) :
    (∏ k, f k) = f 0*f 1*f 2*f 3*f 4 := by
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  change f 0*(f 1*(f 2*(f 3*f 4))) = _
  ac_rfl

def starArmDensity (β : ℝ) (μ : Paper.ParisiMeasure) (p : Level) (U : Fin 5 → Option Level)
    (a b : Fin 5) (keep : Fin 6 → Bool) (x : ℝ) : ℝ :=
  ∏ k, scalarArmMoment β μ p (U k)
    (liftStarKeep a b keep (k,false)) (liftStarKeep a b keep (k,true)) x

def singleScalarArm (β : ℝ) (μ : Paper.ParisiMeasure) (p : Level) (x : ℝ) : ℝ :=
  SKSharp.Scalar.scalarMagnetization β μ p x

def doubleScalarArm (β : ℝ) (μ : Paper.ParisiMeasure) (p : Level) (U : Option Level) (x : ℝ) : ℝ :=
  scalarArmMoment β μ p U true true x

theorem starArmDensity_observed (β : ℝ) (μ : Paper.ParisiMeasure) (p : Level)
    (U : Fin 5 → Option Level) (a b : Fin 5) (x : ℝ) :
    starArmDensity β μ p U a b (thermalOldKeep 0) x = (singleScalarArm β μ p x)^2 := by
  simp [starArmDensity,finFive_prod,liftStarKeep,finSix_exists,starSource,thermalOldKeep,scalarArmMoment,
    singleScalarArm,pow_two]

theorem starArmDensity_inserted (β : ℝ) (μ : Paper.ParisiMeasure) (p : Level)
    (U : Fin 5 → Option Level) (a b : Fin 5) (hab : a ≠ b) (x : ℝ) :
    starArmDensity β μ p U a b (fun i => decide (i=4 ∨ i=5)) x = (singleScalarArm β μ p x)^2 := by
  fin_cases a <;> fin_cases b <;> simp_all [starArmDensity,finFive_prod,liftStarKeep,finSix_exists,
    starSource,scalarArmMoment,singleScalarArm,pow_two]

theorem starArmDensity_activeA (β : ℝ) (μ : Paper.ParisiMeasure) (p : Level)
    (U : Fin 5 → Option Level) (b : Fin 5) (hb : b ≠ 0) (x : ℝ) :
    starArmDensity β μ p U 0 b (thermalJointKeep 0) x =
      doubleScalarArm β μ p (U 0) x *
        (if b=1 then doubleScalarArm β μ p (U 1) x else (singleScalarArm β μ p x)^2) := by
  fin_cases b <;> simp_all [starArmDensity,finFive_prod,liftStarKeep,finSix_exists,starSource,thermalJointKeep,
    scalarArmMoment,doubleScalarArm,singleScalarArm,pow_two] <;> ring

theorem starArmDensity_activeD (β : ℝ) (μ : Paper.ParisiMeasure) (p : Level)
    (U : Fin 5 → Option Level) (b : Fin 5) (hb : b ≠ 3) (x : ℝ) :
    starArmDensity β μ p U 3 b (thermalJointKeep 0) x =
      (singleScalarArm β μ p x)^2 *
        (if b=0 then doubleScalarArm β μ p (U 0) x else
          if b=1 then doubleScalarArm β μ p (U 1) x else (singleScalarArm β μ p x)^2) := by
  fin_cases b <;> simp_all [starArmDensity,finFive_prod,liftStarKeep,finSix_exists,starSource,thermalJointKeep,
    scalarArmMoment,doubleScalarArm,singleScalarArm,pow_two] <;> ring

theorem finiteStar_scalarCovariance (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (p : Level) (U : Fin 5 → Option Level) (hU : ∀ k u, u ∈ U k → p ≤ u)
    (a b : Fin 5) (hab : a ≠ b) :
    scalarThermalCovariance β hβ μ s (finiteStarTree p U a b) 0 1 4 5 =
      compactTransition β μ 0 p (starArmDensity β μ p U a b (thermalJointKeep 0)) 0 -
        (compactTransition β μ 0 p (fun x => (singleScalarArm β μ p x)^2) 0)^2 := by
  unfold scalarThermalCovariance
  change scalarNamedMoment β hβ μ s (finiteStarTree p U a b) (thermalJointKeep 0) -
    scalarNamedMoment β hβ μ s (finiteStarTree p U a b) (thermalOldKeep 0) *
      scalarNamedMoment β hβ μ s (finiteStarTree p U a b) (fun i => decide (i=4 ∨ i=5)) = _
  rw [finiteStar_namedMoment β hβ μ s p U hU a b hab, finiteStar_namedMoment β hβ μ s p U hU a b hab,
    finiteStar_namedMoment β hβ μ s p U hU a b hab]
  change compactTransition β μ 0 p (starArmDensity β μ p U a b (thermalJointKeep 0)) 0 -
    compactTransition β μ 0 p (starArmDensity β μ p U a b (thermalOldKeep 0)) 0 *
      compactTransition β μ 0 p (starArmDensity β μ p U a b (fun i => decide (i=4 ∨ i=5))) 0 = _
  have hOld : starArmDensity β μ p U a b (thermalOldKeep 0) =
      (fun x => (singleScalarArm β μ p x)^2) := funext (starArmDensity_observed β μ p U a b)
  have hNew : starArmDensity β μ p U a b (fun i => decide (i=4 ∨ i=5)) =
      (fun x => (singleScalarArm β μ p x)^2) := funext (starArmDensity_inserted β μ p U a b hab)
  rw [hOld,hNew,pow_two]

end
end SKSharp.Thermal
