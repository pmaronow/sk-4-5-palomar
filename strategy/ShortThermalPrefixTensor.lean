module
public import ShortThermalPrefixStar
public import ShortThermalPrefixSpine

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

def prefixTensor (D : Trial) (ht : 0 < D.ρ) (p : Level) (H : NativeMarkedSample D → ℝ)
    (F : FourNames → Configuration D.N → ℝ) (T : CompactForestShape FourNames) (q : forestClocks T) : ℝ :=
  ∫ ω, H ω * (∫ σ, forestTensor F T σ ∂forestKernel (trialCompleted D ht) D.profile.val p T q
    (trialState D ht p ω)) ∂trialNativeLaw D ht

def thermalTensorFeature {n : ℕ} (left : FourNames) (i j : Fin n) (inserted : Bool)
    (x : FourNames) (σ : Configuration n) : ℝ :=
  (if inserted = true ∧ (x.val=4 ∨ x.val=5) then Paper.spinSign (σ i) else 1) *
    (if x.val=left.val ∨ x.val=2 then Paper.spinSign (σ j) else 1)

theorem thermalTensorFeature_bound {n : ℕ} (left : FourNames) (i j : Fin n) (inserted : Bool)
    (x : FourNames) (σ : Configuration n) : ‖thermalTensorFeature left i j inserted x σ‖ ≤ 1 := by
  unfold thermalTensorFeature
  rw [norm_mul]
  split_ifs <;> simp [show ∀ b, ‖Paper.spinSign b‖ = 1 by intro b; cases b <;> simp [Paper.spinSign]]

def thermalTensorLabels : Multiset FourNames := 0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 0

theorem thermalTensorLabels_nodup : thermalTensorLabels.Nodup := by decide

theorem thermalTensor_eval {n : ℕ} (T : CompactForestShape FourNames) (z : ForestOutcome (Configuration n) T)
    (hT : forestShapeLabels T = thermalTensorLabels) (left : FourNames) (hleft : left=0 ∨ left=3)
    (i j : Fin n) (ins : Bool) :
    forestTensor (thermalTensorFeature left i j ins) T z =
      (if ins then Paper.spinSign (readName (.fork T) z 4 i)*Paper.spinSign (readName (.fork T) z 5 i) else 1) *
        (Paper.spinSign (readName (.fork T) z left j)*Paper.spinSign (readName (.fork T) z 2 j)) := by
  have hc (x : FourNames) : @Multiset.count FourNames (Classical.decEq _) x (shapeLabels (.fork T)) ≤ 1 := by
    let _ : DecidableEq FourNames := Classical.decEq _
    have hn : (shapeLabels (.fork T)).Nodup := by
      change (forestShapeLabels T).Nodup
      rw [hT]
      exact thermalTensorLabels_nodup
    exact Multiset.nodup_iff_count_le_one.mp hn x
  have he := tensor_eq_readNames (thermalTensorFeature left i j ins) (.fork T) z hc
  change forestTensor (thermalTensorFeature left i j ins) T z = _ at he
  rw [he,show shapeLabels (.fork T) = thermalTensorLabels from hT]
  rcases hleft with rfl|rfl <;> cases ins <;>
    simp [thermalTensorLabels,thermalTensorFeature] <;> ring

theorem thermalSpinTest_tensor {n : ℕ} (hn : 0 < n) (g : ℝ)
    (T : CompactForestShape FourNames) (z : ForestOutcome (Configuration n) T) (hT : forestShapeLabels T = thermalTensorLabels) :
    thermalSpinTest g (readName (.fork T) z) =
      (1/(n:ℝ))^2*(∑ i, ∑ j, (
        forestTensor (thermalTensorFeature 0 i j true) T z-forestTensor (thermalTensorFeature 3 i j true) T z -
          g*(forestTensor (thermalTensorFeature 0 i j false) T z-forestTensor (thermalTensorFeature 3 i j false) T z))) := by
  let a (i : Fin n) := Paper.spinSign (readName (.fork T) z 4 i)*Paper.spinSign (readName (.fork T) z 5 i)
  let b (j : Fin n) := Paper.spinSign (readName (.fork T) z 0 j)*Paper.spinSign (readName (.fork T) z 2 j)
  let c (j : Fin n) := Paper.spinSign (readName (.fork T) z 3 j)*Paper.spinSign (readName (.fork T) z 2 j)
  have h0 (i j : Fin n) := thermalTensor_eval T z hT 0 (Or.inl rfl) i j true
  have h3 (i j : Fin n) := thermalTensor_eval T z hT 3 (Or.inr rfl) i j true
  have h0' (i j : Fin n) := thermalTensor_eval T z hT 0 (Or.inl rfl) i j false
  have h3' (i j : Fin n) := thermalTensor_eval T z hT 3 (Or.inr rfl) i j false
  simp_rw [h0,h3,h0',h3',Bool.false_eq_true,ite_true,ite_false,one_mul]
  have hP : 0 < (n:ℝ) := by exact_mod_cast hn
  change (((1/(n:ℝ))*(∑ i, a i))-g)*((1/(n:ℝ))*(∑ j, b j)-(1/(n:ℝ))*(∑ j, c j)) =
    (1/(n:ℝ))^2*(∑ i, ∑ j, (a i*b j-a i*c j-g*(b j-c j)))
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem prefixTensor_inner_measurable (D : Trial) (ht : 0 < D.ρ) (p : Level)
    (F : FourNames → Configuration D.N → ℝ) (T : CompactForestShape FourNames) (q : forestClocks T) :
    Measurable (fun ω => ∫ σ, forestTensor F T σ ∂forestKernel (trialCompleted D ht) D.profile.val p T q
      (trialState D ht p ω)) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) T
  exact (((measurable_of_finite (forestTensor F T)).stronglyMeasurable.integral_kernel).measurable).comp
    (trialState_measurable D ht p)

theorem prefixTensor_inner_integrable (D : Trial) (ht : 0 < D.ρ) (p : Level)
    {H : NativeMarkedSample D → ℝ} (hH : Measurable H) {C : ℝ} (hC : 0 ≤ C)
    (hHb : ∀ᵐ z ∂trialNativeLaw D ht, ‖H z‖ ≤ C)
    (F : FourNames → Configuration D.N → ℝ) (T : CompactForestShape FourNames) (q : forestClocks T) :
    Integrable (fun ω => H ω * (∫ σ, forestTensor F T σ ∂forestKernel (trialCompleted D ht) D.profile.val p T q
      (trialState D ht p ω))) (trialNativeLaw D ht) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) T
  let _ := forestKernel_markov (trialCompleted D ht) D.profile.val p T q
  let _ := anisotropicMeasureSpinPathLaw_probability (trialCompleted D ht) D.profile.val D.s
  let B := ∑ σ : ForestOutcome (Configuration D.N) T, ‖forestTensor F T σ‖
  have hb (σ) : ‖forestTensor F T σ‖ ≤ B := Finset.single_le_sum (fun σ _ => norm_nonneg _) (Finset.mem_univ σ)
  apply Integrable.of_bound (hH.mul (prefixTensor_inner_measurable D ht p F T q)).aestronglyMeasurable (C*B)
  filter_upwards [hHb] with ω hω
  rw [Pi.mul_apply,norm_mul]
  refine mul_le_mul hω ?_ (norm_nonneg _) hC
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := forestKernel (trialCompleted D ht) D.profile.val p T q (trialState D ht p ω)) (.of_forall hb)

set_option maxHeartbeats 1250000 in
theorem prefixPhysicalNamedResponse_eq_tensors (D : Trial) (ht : 0 < D.ρ) (p q : Level)
    {H : NativeMarkedSample D → ℝ} (hH : Measurable H) {C : ℝ} (hC : 0 ≤ C)
    (hHb : ∀ᵐ z ∂trialNativeLaw D ht, ‖H z‖ ≤ C)
    (T : CompactForestShape FourNames) (r : forestClocks T) (hT : forestShapeLabels T = thermalTensorLabels) :
    prefixPhysicalNamedResponse D ht p q H (.fork p (realizeForest T r)) =
      (1/(D.N:ℝ))^2*(∑ i, ∑ j, (
        prefixTensor D ht p H (thermalTensorFeature 0 i j true) T r -
        prefixTensor D ht p H (thermalTensorFeature 3 i j true) T r -
        expectedSelfOverlap D q*(prefixTensor D ht p H (thermalTensorFeature 0 i j false) T r -
          prefixTensor D ht p H (thermalTensorFeature 3 i j false) T r))) := by
  let M := trialCompleted D ht
  let μ := D.profile.val
  let P := trialNativeLaw D ht
  let K := forestKernel M μ p T r
  let Z := trialState D ht p
  let g := expectedSelfOverlap D q
  let F (a b : FourNames) (i j : Fin D.N) (s : Bool) (σ : ForestOutcome (Configuration D.N) T) :=
    forestTensor (thermalTensorFeature a i j s) T σ - forestTensor (thermalTensorFeature b i j s) T σ
  let _ := forestOutcomeSingleton (S := Configuration D.N) T
  let _ : IsMarkovKernel K := forestKernel_markov M μ p T r
  have hf (i j : Fin D.N) (s : Bool) (ω : NativeMarkedSample D) :
      (∫ σ, F 0 3 i j s σ ∂K (Z ω)) =
        (∫ σ, forestTensor (thermalTensorFeature 0 i j s) T σ ∂K (Z ω)) -
          (∫ σ, forestTensor (thermalTensorFeature 3 i j s) T σ ∂K (Z ω)) :=
    integral_sub Integrable.of_finite Integrable.of_finite
  change prefixForestPhysicalResponse D ht p q H (realizeForest T r) = _
  rw [prefixForestPhysicalResponse_realize]
  simp_rw [thermalSpinTest_tensor D.positiveSize (expectedSelfOverlap D q) T _ hT,integral_const_mul]
  have hI (ω : NativeMarkedSample D) :
      (∫ σ, ∑ i, ∑ j, (F 0 3 i j true σ - g*F 0 3 i j false σ) ∂K (Z ω)) =
        ∑ i, ∑ j, ((∫ σ, F 0 3 i j true σ ∂K (Z ω)) - g*(∫ σ, F 0 3 i j false σ ∂K (Z ω))) := by
    rw [integral_finsetSum _ (fun i _ => Integrable.of_finite)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => Integrable.of_finite)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_sub Integrable.of_finite Integrable.of_finite,integral_const_mul]
  change (∫ ω, H ω * ((1/(D.N:ℝ))^2 * (∫ σ, ∑ i, ∑ j,
    (F 0 3 i j true σ - g*F 0 3 i j false σ) ∂K (Z ω))) ∂P) = _
  simp_rw [← mul_assoc]
  simp_rw [hI,hf,mul_comm (H _) ((1/(D.N:ℝ))^2),mul_assoc,integral_const_mul]
  apply congrArg ((1/(D.N:ℝ))^2 * ·)
  let A (a : FourNames) (i j : Fin D.N) (s : Bool) (ω : NativeMarkedSample D) :=
    H ω * ∫ σ, forestTensor (thermalTensorFeature a i j s) T σ ∂K (Z ω)
  have hA (a : FourNames) (i j : Fin D.N) (s : Bool) : Integrable (A a i j s) P :=
    prefixTensor_inner_integrable D ht p hH hC hHb (thermalTensorFeature a i j s) T r
  have hE (i j : Fin D.N) : Integrable (fun ω => A 0 i j true ω-A 3 i j true ω-
      g*(A 0 i j false ω-A 3 i j false ω)) P :=
    ((hA 0 i j true).sub (hA 3 i j true)).sub (((hA 0 i j false).sub (hA 3 i j false)).const_mul _)
  refine Eq.trans (b := ∫ ω, ∑ i, ∑ j, (A 0 i j true ω-A 3 i j true ω-g*(A 0 i j false ω-A 3 i j false ω)) ∂P) ?_ ?_
  · apply integral_congr_ae
    filter_upwards with z
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold A
    ring
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hE i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hE i j)]
  apply Finset.sum_congr rfl
  intro j _
  have hAt : Integrable (fun ω => A 0 i j true ω-A 3 i j true ω) P := (hA 0 i j true).sub (hA 3 i j true)
  have hAf : Integrable (fun ω => A 0 i j false ω-A 3 i j false ω) P := (hA 0 i j false).sub (hA 3 i j false)
  have hAg : Integrable (fun ω => g*(A 0 i j false ω-A 3 i j false ω)) P := hAf.const_mul g
  rw [integral_sub hAt hAg,
    integral_sub (hA 0 i j true) (hA 3 i j true),integral_const_mul,integral_sub (hA 0 i j false) (hA 3 i j false)]
  rfl

end
end SKSharp.Thermal
