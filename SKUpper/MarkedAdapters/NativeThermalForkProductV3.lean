module
public import SKUpper.MarkedAdapters.NativeThermalOneV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

private theorem map_exchange_middle {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E]
    (μ : Measure A) (ν : Measure B) (κ : Measure C) (τ : Measure E)
    [SFinite μ] [SFinite ν] [SFinite κ] [SFinite τ] :
    ((μ.prod ν).prod (κ.prod τ)).map (fun z => ((z.1.1,z.2.1),z.1.2,z.2.2)) =
      (μ.prod κ).prod (ν.prod τ) := by
  let e₁ : (A × B) × (C × E) ≃ᵐ A × (B × (C × E)) := MeasurableEquiv.prodAssoc
  let e₂ : B × (C × E) ≃ᵐ (B × C) × E := MeasurableEquiv.prodAssoc.symm
  let e₃ : (B × C) × E → (C × B) × E := Prod.map Prod.swap id
  let e₄ : (C × B) × E ≃ᵐ C × (B × E) := MeasurableEquiv.prodAssoc
  let e₅ : A × (C × (B × E)) ≃ᵐ (A × C) × (B × E) := MeasurableEquiv.prodAssoc.symm
  have h₁ : MeasurePreserving e₁ ((μ.prod ν).prod (κ.prod τ)) (μ.prod (ν.prod (κ.prod τ))) :=
    measurePreserving_prodAssoc μ ν (κ.prod τ)
  have h₂ : MeasurePreserving e₂ (ν.prod (κ.prod τ)) ((ν.prod κ).prod τ) :=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc ν κ τ)
  have h₃ : MeasurePreserving e₃ ((ν.prod κ).prod τ) ((κ.prod ν).prod τ) :=
    (Measure.measurePreserving_swap (μ := ν) (ν := κ)).prod (MeasurePreserving.id τ)
  have h₄ : MeasurePreserving e₄ ((κ.prod ν).prod τ) (κ.prod (ν.prod τ)) :=
    measurePreserving_prodAssoc κ ν τ
  have h₅ : MeasurePreserving e₅ (μ.prod (κ.prod (ν.prod τ))) ((μ.prod κ).prod (ν.prod τ)) :=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ κ (ν.prod τ))
  have hMid := (MeasurePreserving.id μ).prod (h₄.comp (h₃.comp h₂))
  exact (h₅.comp (hMid.comp h₁)).map_eq

theorem rowRecordKernel_map_retainedOppositeSpinsAtCutV3 {m d : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ i, IsMarkovKernel (edge i))
    (ha : ∀ i z, edge i z = freshEdge R z.1 (q (i+1)) (q i) z.2)
    (U V : FiniteTerminalGenealogy d) (a : SpinAddress U) (b : SpinAddress V) (z : RowEntrance m) :
    let T := FiniteTerminalGenealogy.fork U V
    let leave := retainedThermalRecordV3 (m := m) q (q d) T (fun c => c = .inl a ∨ c = .inr b)
    let μ := rowRecordKernel R q edge T z
    let draw := rowTerminalFromV3 R (q d) z
    μ.map (fun y => (leave y, spinAt a y.1, spinAt b y.2)) = (μ.map leave).prod (draw.prod draw) := by
  dsimp only
  let := rowRecordKernel_markov R q edge he U
  let := rowRecordKernel_markov R q edge he V
  let leaveU := retainedThermalRecordV3 (m := m) q (q d) U (fun c => c = a)
  let leaveV := retainedThermalRecordV3 (m := m) q (q d) V (fun c => c = b)
  have hLeave : retainedThermalRecordV3 (m := m) q (q d) (.fork U V) (fun c => c = .inl a ∨ c = .inr b) =
      Prod.map leaveU leaveV := by
    funext y
    simp [retainedThermalRecordV3, Function.comp_def, leaveU, leaveV, Prod.map]
  have hu := measurable_retainedThermalRecordV3 (m := m) q (q d) U (fun c => c = a)
  have hv := measurable_retainedThermalRecordV3 (m := m) q (q d) V (fun c => c = b)
  have hA := hu.prodMk (measurable_observationLeafSpin (E := VectorBrownianSample m) (S := Configuration m) U a)
  have hB := hv.prodMk (measurable_observationLeafSpin (E := VectorBrownianSample m) (S := Configuration m) V b)
  have hC : Measurable (fun yz : (RowRecords m U × Configuration m) × (RowRecords m V × Configuration m) =>
      ((yz.1.1,yz.2.1),yz.1.2,yz.2.2)) := by fun_prop
  rw [hLeave, rowRecordKernel, Kernel.prod_apply, ← Measure.map_prod_map _ _ hu hv]
  rw [show (fun y : RowRecords m U × RowRecords m V =>
      (Prod.map leaveU leaveV y, spinAt a y.1, spinAt b y.2)) =
        (fun yz : (RowRecords m U × Configuration m) × (RowRecords m V × Configuration m) =>
          ((yz.1.1,yz.2.1),yz.1.2,yz.2.2)) ∘
        Prod.map (fun y => (leaveU y,spinAt a y)) (fun y => (leaveV y,spinAt b y)) from rfl,
    ← Measure.map_map hC (hA.prodMap hB), ← Measure.map_prod_map _ _ hA hB,
    rowRecordKernel_map_retainedSpinAtCutV3 R hR q h0 hq edge he ha U a z,
    rowRecordKernel_map_retainedSpinAtCutV3 R hR q h0 hq edge he ha V b z]
  have hDraw : IsProbabilityMeasure (rowTerminalFromV3 R (q d) z) := by
    rw [← rowRecordKernel_map_spinAtV3 R hR q h0 hq edge he ha U a]
    have := Kernel.IsMarkovKernel.map (rowRecordKernel R q edge U) (measurable_observationLeafSpin U a)
    infer_instance
  exact map_exchange_middle _ _ _ _

end SKUpper.Marked
