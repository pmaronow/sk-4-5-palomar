module

public import SKUpper.Assemblies.VI.ReservedAddressRankIntegralV4
public import SKUpper.Assemblies.VI.ReservedMoveShapeReadV4
public import SKUpper.Assemblies.VI.ReservedRankProductsV4

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators
namespace SKUpper

abbrev ReservedAddressIndexV4 (v : ℕ) := Fin (v+1) ⊕ Fin (v+1)

def reservedAddressShapeV4 {v : ℕ} : ReservedAddressIndexV4 v → ReservedAddressShape
  | .inl i => .structural i.val
  | .inr i => .free i.val

def reservedAddressReadV4 {v : ℕ} (b : ReservedAddressIndexV4 v) :
    (Fin (reservedAddressShapeV4 b).rankCount → ℝ) → AddressChoice v :=
  match b with
  | .inl i => fun _ => .inl i
  | .inr i => fun w => .inr (i,w (0 : Fin 1))

theorem reservedAddressShapeV4_read {v : ℕ} (b : ReservedAddressIndexV4 v)
    (w : Fin (reservedAddressShapeV4 b).rankCount → ℝ) (tail : List ℝ) :
    (reservedAddressShapeV4 b).read (List.ofFn w ++ tail) = some (reservedAddressReadV4 b w) := by
  rcases b with i | i
  · simp [reservedAddressShapeV4, reservedAddressReadV4, ReservedAddressShape.read, i.isLt]
  · change (Fin 1 → ℝ) at w
    change (ReservedAddressShape.free i.val).read (@List.ofFn ℝ 1 w ++ tail) = some (.inr (i,w 0))
    have ofFnOne (x : Fin 1 → ℝ) : List.ofFn x = [x 0] := by rw [List.ofFn_succ]; rfl
    rw [ofFnOne w]
    simp [ReservedAddressShape.read, i.isLt]

def reservedAddressChartV4 (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (b : ReservedAddressIndexV4 v) (F : AddressChoice v → ℝ)
    (w : Fin (reservedAddressShapeV4 b).rankCount → ℝ) : ℝ :=
  addressCoefficient D T (reservedAddressReadV4 b w) * F (reservedAddressReadV4 b w)

theorem reservedRankIntegral_zeroV4 (D : Trial) (F : (Fin 0 → ℝ) → ℝ) :
    (∫ w, F w ∂(Measure.pi fun _ : Fin 0 => freeRanks D.s)) = F Fin.elim0 := by
  rw [Measure.pi_of_empty _ Fin.elim0, integral_dirac]

theorem reservedRankIntegral_oneV4 (D : Trial) (F : ℝ → ℝ) :
    (∫ w : Fin 1 → ℝ, F (w 0) ∂(Measure.pi fun _ : Fin 1 => freeRanks D.s)) =
      ∫ x, F x ∂freeRanks D.s := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  exact (measurePreserving_funUnique (freeRanks D.s) (Fin 1)).integral_comp e.measurableEmbedding F

theorem reservedRankIntegrable_oneV4 (D : Trial) (F : ℝ → ℝ) :
    Integrable (fun w : Fin 1 → ℝ => F (w 0)) (Measure.pi fun _ : Fin 1 => freeRanks D.s) ↔
      Integrable F (freeRanks D.s) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hm : MeasurePreserving e (Measure.pi fun _ : Fin 1 => freeRanks D.s) (freeRanks D.s) :=
    measurePreserving_funUnique (freeRanks D.s) (Fin 1)
  have h := e.measurableEmbedding.integrable_map_iff
    (μ := Measure.pi fun _ : Fin 1 => freeRanks D.s) (g := F)
  rw [hm.map_eq] at h
  exact h.symm

theorem integrable_addressRankMeasure_iff_chartsV4 (D : Trial) {v k : ℕ}
    (T : MarkedSkeleton v k) (F : AddressChoice v → ℝ) :
    Integrable F (addressRankMeasure D T) ↔ ∀ b : ReservedAddressIndexV4 v,
      Integrable (reservedAddressChartV4 D T b F)
        (Measure.pi fun _ : Fin (reservedAddressShapeV4 b).rankCount => freeRanks D.s) := by
  rw [integrable_addressRankMeasure_iff_fibersV4]
  constructor
  · rintro h (i | i)
    · change Integrable (fun _ : Fin 0 → ℝ => addressCoefficient D T (.inl i) * F (.inl i))
        (Measure.pi fun _ : Fin 0 => freeRanks D.s)
      rw [Measure.pi_of_empty _ Fin.elim0]
      exact integrable_const _
    · exact (reservedRankIntegrable_oneV4 D (fun w => addressCoefficient D T (.inr (i,w)) * F (.inr (i,w)))).mpr (h i)
  · intro h i
    exact (reservedRankIntegrable_oneV4 D (fun w => addressCoefficient D T (.inr (i,w)) * F (.inr (i,w)))).mp (h (.inr i))

theorem integral_addressRankMeasure_eq_chartsV4 (D : Trial) {v k : ℕ}
    (T : MarkedSkeleton v k) (F : AddressChoice v → ℝ) (hF : Integrable F (addressRankMeasure D T)) :
    (∫ b, F b ∂addressRankMeasure D T) = ∑ b : ReservedAddressIndexV4 v,
      ∫ w, reservedAddressChartV4 D T b F w
        ∂(Measure.pi fun _ : Fin (reservedAddressShapeV4 b).rankCount => freeRanks D.s) := by
  rw [integral_addressRankMeasure_eq_fibersV4 D T F hF, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  · change _ = ∫ _ : Fin 0 → ℝ, addressCoefficient D T (.inl i) * F (.inl i)
      ∂(Measure.pi fun _ : Fin 0 => freeRanks D.s)
    rw [reservedRankIntegral_zeroV4]
    simp [addressCoefficient, legalChoice]
  · rw [integral_addressRank_fiber_eq_coefficientV4]
    exact (reservedRankIntegral_oneV4 D _).symm

end SKUpper
