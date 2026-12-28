module
public import WeakClock
public import ShortThermalTreeNames
public import ShortThermalActualScalar
public import ShortThermalPhysicalGeometry
public import SpineLabels

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape MarkedNames SKSharp.Cavity
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

def thermalHeatName (i : ℕ) : FourNames → ThermalMark :=
  ![.inl 0,.inl 1,.inl 2,.inl 3,mark i false,mark i true]

theorem thermalHeatName_injective (i : ℕ) : Function.Injective (thermalHeatName i) := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [thermalHeatName,MarkedNames.mark]

def actualFourFork (i : ℕ) (p : Level) : CompactTree ThermalMark :=
  (observedFour p).rename (thermalHeatName i)

theorem actualFourFork_labels (i : ℕ) (p : Level) :
    (actualFourFork i p).labels =
      (.inl 0 ::ₘ .inl 1 ::ₘ .inl 2 ::ₘ .inl 3 ::ₘ 0 : Multiset ThermalMark) := rfl

theorem thermalTags_eq (i : ℕ) (p : Level) :
    ((tags (marks (O := Fin 4)) {i} : List ThermalMark) : Multiset ThermalMark) +
      (actualFourFork i p).labels = thermalTags i := by
  rw [actualFourFork_labels]
  simp only [tags,Finset.toList_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil,marks]
  change (mark i false ::ₘ mark i true ::ₘ 0) + _ = _
  rw [add_comm]
  simp only [thermalTags,Multiset.cons_add,zero_add]

theorem thermal_run_rankOne (w : CompactWeights) (i : ℕ) (p : Level)
    (f : CompactTree ThermalMark → ℝ) :
    CompactTree.run w 0 (tags (marks (O := Fin 4)) {i}) (actualFourFork i p) f =
      CompactTree.run w 0 [4,5] (observedFour p) (fun T => f (T.rename (thermalHeatName i))) := by
  rw [show tags (marks (O := Fin 4)) ({i}:Labels) = [4,5].map (thermalHeatName i) by
    simp [tags,marks,thermalHeatName]]
  exact CompactTree.run_rename _ _ _ _ _ _

def scalarCharge (D : Trial) (h : WeakClock D) (i : ℕ) (T : CompactTree ThermalMark) : ℝ :=
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  scalarThermalCovariance (thermalBeta D) (thermalBeta_pos D h) (imageProfile D) D.s
    (realize t (mapClocks (varianceMap D) t (clip 0 t q))) (.inl 0) (.inl 1) (mark i false) (mark i true)

theorem scalarCharge_eq_cumulant (D : Trial) {n : ℕ} (hn : 0 < n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (h : WeakClock D) (i : ℕ)
    (T : CompactTree ThermalMark) (hT : T.labels = thermalTags i) :
    Cavity.cumulant (fun b U => (CompactRow.ofTrial D hn hρ h).m D.profile.val observedScalarPair b U T) {i} =
      scalarCharge D h i T := by
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  have hR : realize t q = T := realize_shapeOf T
  have ht : shapeLabels t = thermalTags i := by
    rw [← labels_realize t q,hR,hT]
  have e := actualScalarCovariance_eq D hn hN hρ h i t q ht
  rw [hR] at e
  exact e

theorem actualCoefficient_scalarCharge (D : Trial) {n : ℕ} (hn : 0 < n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (h : WeakClock D) (w : CompactWeights)
    (F : (Fin 4 → Configuration n) → ℝ) (i : ℕ) (p : Level) :
    let Q := CompactRow.ofTrial D hn hρ h
    Q.coefficient D.profile.val w F observedScalarPair (actualFourFork i p) {i} =
      CompactTree.run w 0 (tags (marks (O := Fin 4)) {i}) (actualFourFork i p)
        (fun T => scalarCharge D h i T*Q.W D.profile.val F observedScalarPair false {i} ∅ T) := by
  intro Q
  unfold CompactRow.coefficient
  apply CompactTree.run_labels
  intro T hT
  rw [thermalTags_eq i p] at hT
  rw [scalarCharge_eq_cumulant D hn hN hρ h i T hT]

end
end SKSharp.Thermal
