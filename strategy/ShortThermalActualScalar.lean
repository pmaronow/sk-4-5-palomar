module
public import WeakClock
public import ShortThermalScalarGeometry
public import HeatTrialExpansion

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape MarkedNames SKRow.Schedule
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

abbrev ThermalMark := Name (Fin 4)

def observedScalarPair (z : Fin 4 → Bool) : ℝ :=
  Paper.spinSign (z 0)*Paper.spinSign (z 1)

def thermalTags (i : ℕ) : Multiset ThermalMark :=
  .inl 0 ::ₘ .inl 1 ::ₘ .inl 2 ::ₘ .inl 3 ::ₘ mark i false ::ₘ mark i true ::ₘ 0

def thermalSelect (i : ℕ) (b u : Bool) (x : ThermalMark) : Bool :=
  decide ((b = true ∧ (x = .inl 0 ∨ x = .inl 1)) ∨
    (u = true ∧ (x = mark i false ∨ x = mark i true)))

theorem model_eq_of_entries {n : ℕ} {D E : AnisotropicSpinModel n}
    (hv : D.variance = E.variance) (hc : D.coupling = E.coupling) : D = E := by
  cases D
  cases E
  exact AnisotropicSpinModel.mk.injEq _ _ _ _ _ _ ▸ ⟨hv,hc⟩

theorem compactRow_scalarModel_eq {n : ℕ} (Q : CompactRow n) (β : ℝ)
    (hβ : 0 < β) (hRate : Q.scalarRate = β^2) :
    Q.scalarModel = scalarRestartSpinModel β hβ := by
  apply model_eq_of_entries
  · funext i
    rw [scalarRestartSpinModel_variance]
    exact hRate
  · funext e
    have he : (e.val.1 : Fin 1) = e.val.2 := Subsingleton.elim _ _
    simp only [CompactRow.scalarModel,scalarRestartSpinModel,followupCavitySpinModel,he,ite_true]

def thermalBeta (D : Trial) : ℝ := √(scalarSpeed D)

theorem thermalBeta_pos (D : Trial) (h : WeakClock D) : 0 < thermalBeta D :=
  Real.sqrt_pos.mpr h.2.2.1

theorem actualScalarMoment_eq (D : Trial) {n : ℕ} (hn : 0 < n) (hN : D.N = n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (h : WeakClock D)
    (i : ℕ) (b u : Bool) (T : CompactShape ThermalMark) (q : clocks T)
    (hT : shapeLabels T = thermalTags i) :
    (CompactRow.ofTrial D hn hρ h).m D.profile.val observedScalarPair b (if u then {i} else ∅) (realize T q) =
      scalarNamedMoment (thermalBeta D) (thermalBeta_pos D h) (imageProfile D) D.s
        (realize T (mapClocks (varianceMap D) T (clip 0 T q))) (thermalSelect i b u) := by
  let Q := CompactRow.ofTrial D hn hρ h
  have hm : Q.scalarModel = scalarRestartSpinModel (thermalBeta D) (thermalBeta_pos D h) := by
    apply compactRow_scalarModel_eq
    rw [CompactRow.ofTrial_scalarRate D hn hN hρ h,thermalBeta,Real.sq_sqrt h.2.2.1.le]
  change endpointValue Q.scalarModel (D.profile.val.map Q.levelClock) D.s Q.levelClock
    (scalarObservable observedScalarPair b (if u then {i} else ∅)) (realize T q) = _
  rw [endpointValue_realize, hm,
    show Q.levelClock = varianceMap D from CompactRow.ofTrial_levelClock D hn hρ h,
    scalarNamedMoment,CompactTree.namedEval_realize]
  exact integral_congr_ae (.of_forall fun σ => by
    unfold scalarObservable scalarNamedProduct observedScalarPair lastPart lastPair
    rw [labels_realize,hT]
    cases b <;> cases u <;>
      simp [thermalTags,thermalSelect,Scalar.selectedScalarFeature,MarkedNames.mark]; ring)

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
theorem actualScalarCovariance_eq (D : Trial) {n : ℕ} (hn : 0 < n) (hN : D.N = n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (h : WeakClock D)
    (i : ℕ) (T : CompactShape ThermalMark) (q : clocks T)
    (hT : shapeLabels T = thermalTags i) :
    Cavity.cumulant (fun b U => (CompactRow.ofTrial D hn hρ h).m D.profile.val observedScalarPair b U
      (realize T q)) {i} =
      scalarThermalCovariance (thermalBeta D) (thermalBeta_pos D h) (imageProfile D) D.s
        (realize T (mapClocks (varianceMap D) T (clip 0 T q))) (.inl 0) (.inl 1) (mark i false) (mark i true) := by
  rw [Cavity.cumulant_one]
  have hm := actualScalarMoment_eq D hn hN hρ h i
  have hm₁ := hm true true T q hT
  have hm₂ := hm true false T q hT
  have hm₃ := hm false true T q hT
  simp only [Bool.false_eq_true,ite_true,ite_false] at hm₁ hm₂ hm₃
  rw [hm₁,hm₂,hm₃]
  unfold scalarThermalCovariance
  have he₁ : thermalSelect i true true =
      fun x => decide (x = .inl 0 ∨ x = .inl 1 ∨ x = mark i false ∨ x = mark i true) := by
    funext x
    unfold thermalSelect
    exact decide_eq_decide.mpr (by simp [or_assoc])
  have he₂ : thermalSelect i true false =
      fun x => decide (x = .inl 0 ∨ x = .inl 1) := by
    funext x
    unfold thermalSelect
    exact decide_eq_decide.mpr (by simp)
  have he₃ : thermalSelect i false true =
      fun x => decide (x = mark i false ∨ x = mark i true) := by
    funext x
    unfold thermalSelect
    exact decide_eq_decide.mpr (by simp)
  rw [he₁,he₂,he₃]

end
end SKSharp.Thermal
