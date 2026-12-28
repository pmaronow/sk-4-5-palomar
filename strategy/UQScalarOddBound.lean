module
public import UQSmallScalar
public import KScalarSpineContraction
public import KScalarMaskCross
public import KScalarSpineMask

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Scalar SKSharp.Thermal CompactShape CompactTree
open scoped Classical

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem compactTransition_abs_dom (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Level) {F H : ℝ → ℝ} (hM : Measurable H)
    {B : ℝ} (hB : ∀ y, ‖H y‖ ≤ B) (hF : ∀ y, |F y| ≤ H y) (x : ℝ) :
    |compactTransition β μ a b F x| ≤ compactTransition β μ a b H x := by
  unfold compactTransition scalarTransitionExpectation
  exact abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (compactTransition_integrable β μ a b hM hB x) (.of_forall fun _ => hF _))

variable {X : Type}
theorem scalarSpineLift_abs_dom (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (keep : X → Bool) (a : Level) (S : Spine X) (hS : scalarSpineOrdered a S)
    {F H : ℝ → ℝ} (hM : Measurable H) {B : ℝ} (hB : ∀ y, ‖H y‖ ≤ B)
    (hF : ∀ y, |F y| ≤ H y) (x : ℝ) :
    |scalarSpineLift β μ keep a S F x| ≤ compactTransition β μ a (S.cut a) H x := by
  induction S generalizing a x with
  | hole =>
    rw [scalarSpineLift,Spine.cut,compactTransition_self β hβ μ a hM]
    exact hF x
  | fork q L S R ih =>
    simp only [scalarSpineLift,Spine.cut]
    rw [compactTransition_semigroup β hβ μ a q (S.cut q) hS.1
      (scalarSpineOrdered_le_cut _ _ hS.2) hM hB x]
    apply compactTransition_abs_dom β μ a q (measurable_compactTransition β hβ μ q (S.cut q) hM)
      (compactTransition_bound β μ q (S.cut q) hB) _ x
    intro y
    rw [abs_mul,abs_mul]
    have hL := (Real.norm_eq_abs _).symm.trans_le (norm_maskedScalarForest_le_one β μ q keep L y)
    have hR := (Real.norm_eq_abs _).symm.trans_le (norm_maskedScalarForest_le_one β μ q keep R y)
    exact ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hR).trans
      (mul_le_of_le_one_left (abs_nonneg _) hL)).trans (ih q hS.2 y)

private theorem compactTransition_oddSquare (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (q : Level) :
    compactTransition β μ 0 q (fun w => (scalarMagnetization β μ q w)^2) 0 = Gamma β μ q := by
  have hF : Measurable (fun w => (scalarMagnetization β μ q w)^2) :=
    (((continuous_scalarMagnetization β μ).comp (continuous_const.prodMk continuous_id)).pow 2).measurable
  have hB (w : ℝ) : ‖(scalarMagnetization β μ q w)^2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (scalarMagnetization_bound β μ q w)
  rw [scalarTransition_root_expectation β hβ μ q hF hB]
  unfold Gamma
  apply integral_congr_ae
  exact .of_forall fun w => by
    simp [M,jetProcess,parisiSpatialJet_one,Scalar.scalarMagnetization]

variable {k : ℕ}

theorem maskedFork_two_odd_bound (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (S : Spine X) (hS : scalarSpineOrdered 0 S) {q : Level} (hCut : S.cut 0 ≤ q)
    (T : Fin k → CompactTree X) (keep : X → Bool) {i j : Fin k} (hij : i ≠ j)
    (hi : ∀ w, maskedScalarTree β μ q keep (T i) w = scalarMagnetization β μ q w)
    (hj : ∀ w, maskedScalarTree β μ q keep (T j) w = scalarMagnetization β μ q w) :
    |scalarSelected β μ keep (S.plug (indexedFork q T))| ≤ Gamma β μ q := by
  let G (w : ℝ) := (scalarMagnetization β μ q w)^2
  let U := indexedFork q T
  let F := maskedScalarTree β μ q keep U
  have hG : Measurable G :=
    (((continuous_scalarMagnetization β μ).comp (continuous_const.prodMk continuous_id)).pow 2).measurable
  have hB (w : ℝ) : ‖G w‖ ≤ 1 := by
    unfold G
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (scalarMagnetization_bound β μ q w)
  have hD (w : ℝ) : |F w| ≤ G w := by
    unfold F U G
    rw [maskedTree_indexedFork β hβ μ q keep T,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩),hi,hj,
      ← mul_assoc,← pow_two,abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply mul_le_of_le_one_right (sq_nonneg _)
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ =>
      (Real.norm_eq_abs _).symm.trans_le (norm_maskedScalarTree_le_one β μ q keep (T l) w)
  unfold scalarSelected
  rw [scalarSpineLift_plug β μ keep 0 S hS U]
  have e : maskedScalarTree β μ (S.cut 0) keep U = compactTransition β μ (S.cut 0) q F := by
    symm
    exact funext (maskedScalarTree_compactTransition β hβ μ (S.cut 0) q hCut keep U
      (fun c cs h => (CompactTree.fork.inj h).1 ▸ le_rfl))
  rw [e]
  have hE (w : ℝ) : |compactTransition β μ (S.cut 0) q F w| ≤ compactTransition β μ (S.cut 0) q G w :=
    compactTransition_abs_dom β μ (S.cut 0) q hG hB hD w
  have h := scalarSpineLift_abs_dom β hβ μ keep 0 S hS
    (measurable_compactTransition β hβ μ (S.cut 0) q hG)
    (compactTransition_bound β μ (S.cut 0) q hB) hE 0
  rw [← compactTransition_semigroup β hβ μ 0 (S.cut 0) q (scalarSpineOrdered_le_cut 0 S hS) hCut hG hB,
    compactTransition_oddSquare β hβ μ q] at h
  exact h

end
end SKSharp.UpperFlank
