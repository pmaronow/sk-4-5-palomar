module
public import ShortThermalNamedStar
public import ShortThermalScalarGeometry
public import KScalarThermalSpine

@[expose] public section

open MeasureTheory Paper QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

def scalarArmMoment (β : ℝ) (μ : Paper.ParisiMeasure) (p : Level)
    (U : Option Level) (keptOld keptNew : Bool) (x : ℝ) : ℝ :=
  match keptOld, keptNew with
  | false, false => 1
  | false, true | true, false => SKSharp.Scalar.scalarMagnetization β μ p x
  | true, true => match U with
    | none => 1
    | some u => scalarFutureVariance β μ p u x

theorem scalarPairedArm_value (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (p : Level) (k : Fin 5) (U : Option Level) (hU : ∀ u ∈ U, p ≤ u)
    (keep : StarName → Bool) (x : ℝ) :
    scalarTreeValue β μ p (selectTreeMarks keep (realize (pairedArmShape k U) (pairedArmClocks k U))) x =
      scalarArmMoment β μ p U (keep (k,false)) (keep (k,true)) x := by
  cases U with
  | none =>
    cases h₀ : keep (k,false) <;> cases h₁ : keep (k,true) <;>
      simp [pairedArmShape,pairedArmClocks,realize,selectTreeMarks,scalarTreeValue,scalarArmMoment,Multiset.filter_singleton,h₀,h₁]
  | some u =>
    have hpu := hU u (by simp)
    have h1 := compactTransition_magnetization β hβ μ p u hpu x
    have h2 := conditionalMoment_gradientSquare β μ p u hpu x
    have hF : scalarFutureVariance β μ p u x =
        compactTransition β μ p u (fun y => SKSharp.Scalar.scalarMagnetization β μ u y ^ 2) x := h2
    cases h₀ : keep (k,false) <;> cases h₁ : keep (k,true) <;>
      simp [pairedArmShape,pairedArmClocks,realize,realizeForest,selectTreeMarks,selectForestMarks,scalarTreeValue,
        scalarForestValue,scalarArmMoment,Multiset.filter_singleton,h₀,h₁,max_eq_right hpu,h1,hF,pow_two]

theorem scalarIndexedForest_value (β : ℝ) (μ : Paper.ParisiMeasure) (p : Level) (keep : StarName → Bool)
    {k : ℕ} (T : Fin k → CompactShape StarName) (q : ∀ i, clocks (T i)) (x : ℝ) :
    scalarForestValue β μ p (selectForestMarks keep
      (realizeForest (indexedForestShape T) (indexedForestClocks T q))) x =
      ∏ i, scalarTreeValue β μ p (selectTreeMarks keep (realize (T i) (q i))) x := by
  induction k with
  | zero => simp [indexedForestShape,indexedForestClocks,realizeForest,selectForestMarks,scalarForestValue]
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    simp only [indexedForestShape,indexedForestClocks,realizeForest,selectForestMarks,scalarForestValue,ih]

theorem indexedForest_clockOrdered {X : Type} {k : ℕ} (T : Fin k → CompactShape X)
    (p : Level) (q : ∀ i, clocks (T i)) (hq : ∀ i, clockOrdered p (T i) (q i)) :
    forestClockOrdered p (indexedForestShape T) (indexedForestClocks T q) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨hq 0,ih _ _ fun i => hq i.succ⟩

theorem starClock_ordered (p : Level) (U : Fin 5 → Option Level) (hU : ∀ k u, u ∈ U k → p ≤ u) :
    clockOrdered 0 (starShape U) (starClocks p U) := by
  change 0 ≤ p ∧ forestClockOrdered p (indexedForestShape (fun k : Fin 5 => pairedArmShape k (U k)))
    (indexedForestClocks (fun k : Fin 5 => pairedArmShape k (U k)) (fun k => pairedArmClocks k (U k)))
  refine ⟨p.property.1,indexedForest_clockOrdered _ _ _ ?_⟩
  intro k
  generalize he : U k = W
  cases W with
  | none => trivial
  | some u =>
    exact ⟨hU k u (by simp [he]),trivial,trivial,trivial⟩

theorem scalarStar_native_moment (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (p : Level) (U : Fin 5 → Option Level) (hU : ∀ k u, u ∈ U k → p ≤ u)
    (keep : StarName → Bool) :
    (∫ σ, tensor (selectedScalarFeature keep) (starShape U) σ ∂
      spinLaw (scalarRestartSpinModel β hβ) μ s (starShape U) (starClocks p U)) =
      compactTransition β μ 0 p (fun x => ∏ k, scalarArmMoment β μ p (U k) (keep (k,false)) (keep (k,true)) x) 0 := by
  rw [nativeScalarSpinLaw_selectedProduct β hβ μ s keep _ _ (starClock_ordered p U hU)]
  unfold scalarRootValue
  simp only [starShape,starClocks,realize,selectTreeMarks,scalarTreeValue]
  congr 1
  funext x
  rw [max_eq_right (show (0:Level) ≤ p from p.property.1), scalarIndexedForest_value]
  exact Finset.prod_congr rfl (fun k _ => scalarPairedArm_value β hβ.ne' μ p k (U k) (hU k) keep x)

end
end SKSharp.Thermal
