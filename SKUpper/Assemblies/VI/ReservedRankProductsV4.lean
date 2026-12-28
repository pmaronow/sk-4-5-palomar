module

public import SKUpper.Marked.ComparisonJetMass
public import Mathlib.Data.List.OfFn

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper

def reservedRankAppendV4 (m n : ℕ) :
    ((Fin m → ℝ) × (Fin n → ℝ)) ≃ᵐ (Fin (m+n) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (m+n) => ℝ) finSumFinEquiv)

theorem reservedRankAppendV4_apply {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    reservedRankAppendV4 m n (u,v) = Fin.append u v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [reservedRankAppendV4, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  · simp [reservedRankAppendV4, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]

theorem reservedRankAppendV4_list {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    List.ofFn (reservedRankAppendV4 m n (u,v)) = List.ofFn u ++ List.ofFn v := by
  rw [reservedRankAppendV4_apply, List.ofFn_fin_append]

theorem reservedRankAppendV4_preserving (D : Trial) (m n : ℕ) :
    MeasurePreserving (reservedRankAppendV4 m n)
      ((Measure.pi fun _ : Fin m => freeRanks D.s).prod (Measure.pi fun _ : Fin n => freeRanks D.s))
      (Measure.pi fun _ : Fin (m+n) => freeRanks D.s) := by
  let _ := Marked.freeRanks_finite D
  exact (measurePreserving_piCongrLeft (fun _ : Fin (m+n) => freeRanks D.s)
    (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n))).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n => freeRanks D.s))

theorem reservedRankIntegral_appendV4 (D : Trial) {m n : ℕ} (F : (Fin (m+n) → ℝ) → ℝ)
    (hF : Integrable F (Measure.pi fun _ : Fin (m+n) => freeRanks D.s)) :
    (∫ w, F w ∂(Measure.pi fun _ : Fin (m+n) => freeRanks D.s)) =
      ∫ u, (∫ v, F (Fin.append u v) ∂(Measure.pi fun _ : Fin n => freeRanks D.s))
        ∂(Measure.pi fun _ : Fin m => freeRanks D.s) := by
  let _ := Marked.freeRanks_finite D
  have h := reservedRankAppendV4_preserving D m n
  have hIntegral := (h.integrable_comp hF.aestronglyMeasurable).mpr hF
  rw [← h.integral_comp (reservedRankAppendV4 m n).measurableEmbedding]
  change (∫ z, (F ∘ reservedRankAppendV4 m n) z
    ∂((Measure.pi fun _ : Fin m => freeRanks D.s).prod (Measure.pi fun _ : Fin n => freeRanks D.s))) = _
  rw [integral_prod _ hIntegral]
  simp only [Function.comp_apply, reservedRankAppendV4_apply]

end SKUpper
