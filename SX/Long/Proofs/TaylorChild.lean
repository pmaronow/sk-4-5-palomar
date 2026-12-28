module
public import SX.Long.Statements.TaylorParity
public import ShortThermalParity
public import KScalarTreeSlope
public import UQScalarSingleton

namespace SKSharp.Long.Proofs

open MeasureTheory Set Paper FRSB QuantitativeFollowup FourPapersCommon
open SKSharp.Heat SKSharp.Scalar
open scoped Classical

noncomputable section

private theorem transition_sign (t : ℝ) (hβ : t ≠ 0) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (hab : a ≤ b) (n : ℕ) (F : ℝ → ℝ) (hF : Measurable F)
    (hs : ∀ z, F (-z) = (-1:ℝ)^n * F z) (x : ℝ) :
    scalarTransitionExpectation t μ a b hab F (-x) =
      (-1:ℝ)^n * scalarTransitionExpectation t μ a b hab F x := by
  rw [scalarTransition_reflection t hβ μ a b hab hF x,
    show (fun z => F (-z)) = fun z => (-1:ℝ)^n * F z from funext hs]
  unfold scalarTransitionExpectation
  simp only [integral_const_mul]

mutual

  private theorem tree_neg (t : ℝ) (hβ : t ≠ 0) (μ : Paper.ParisiMeasure) {X : Type} :
      (T : CompactTree X) → ∀ (a : Paper.Overlap) (x : ℝ),
        scalarTreeValue t μ a T (-x) = (-1:ℝ)^(CompactTree.labels T).card * scalarTreeValue t μ a T x
    | .leaf A, a, x => by
      by_cases h : A.card % 2 = 0
      · have he : (-1:ℝ)^A.card = 1 := Even.neg_one_pow (Nat.even_iff.mpr h)
        simp only [scalarTreeValue, CompactTree.labels, h, ite_true]
        rw [he, one_mul]
      · have ho : Odd A.card := Nat.odd_iff.mpr (by omega)
        have hm : scalarMagnetization t μ a (-x) = -scalarMagnetization t μ a x :=
          FRSB.parisiGradient_odd t hβ μ (a:ℝ) x a.property
        simp only [scalarTreeValue, CompactTree.labels, h, ite_false]
        rw [ho.neg_one_pow, neg_one_mul]
        exact hm
    | .fork q cs, a, x => by
      have hF : Measurable (scalarForestValue t μ (max a q) cs) :=
        (scalarForestValue_control t μ cs (max a q)).1.measurable
      have hs : ∀ z, scalarForestValue t μ (max a q) cs (-z) =
          (-1:ℝ)^(CompactTree.forestLabels cs).card * scalarForestValue t μ (max a q) cs z :=
        fun z => forest_neg t hβ μ cs (max a q) z
      have key := transition_sign t hβ μ a (max a q) (le_max_left a q)
        (CompactTree.forestLabels cs).card (scalarForestValue t μ (max a q) cs) hF hs x
      simp only [scalarTreeValue, CompactTree.labels]
      unfold compactTransition
      exact key

  private theorem forest_neg (t : ℝ) (hβ : t ≠ 0) (μ : Paper.ParisiMeasure) {X : Type} :
      (cs : CompactForest X) → ∀ (a : Paper.Overlap) (x : ℝ),
        scalarForestValue t μ a cs (-x) =
          (-1:ℝ)^(CompactTree.forestLabels cs).card * scalarForestValue t μ a cs x
    | .nil, a, x => by
      simp [scalarForestValue, CompactTree.forestLabels]
    | .cons T ts, a, x => by
      have hl : (CompactTree.forestLabels (CompactForest.cons T ts)).card =
          (CompactTree.labels T).card + (CompactTree.forestLabels ts).card := by
        simp only [CompactTree.forestLabels, Multiset.card_add]
      simp only [scalarForestValue]
      rw [tree_neg t hβ μ T a x, forest_neg t hβ μ ts a x, hl, pow_add]
      ring
end

private theorem slopeCap_le (t β : ℝ) (ht : 0 ≤ t) (htβ : t ≤ β) (n : ℕ) :
    scalarTreeSlopeCap t n ≤ scalarTreeSlopeCap β n := by
  unfold scalarTreeSlopeCap
  have hsq : t^2 ≤ β^2 := by nlinarith
  have hexp : Real.exp (t^2) ≤ Real.exp (β^2) := Real.exp_le_exp.mpr hsq
  have hp : (Real.exp (t^2))^n ≤ (Real.exp (β^2))^n := by gcongr
  exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n)

private theorem lip_of_deriv (f J : ℝ → ℝ) (C : ℝ) (hd : ∀ x, HasDerivAt f (J x) x)
    (hb : ∀ x, ‖J x‖ ≤ C) : LipschitzWith (Real.toNNReal C) f := by
  refine LipschitzWith.of_dist_le' (fun x y => ?_)
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hd z).differentiableAt)
    (fun z _ => by rw [(hd z).deriv]; exact hb z) (mem_univ y) (mem_univ x)
  simpa only [Real.dist_eq, Real.norm_eq_abs] using h

private theorem speed_bounds (D : SKUpper.Trial) (β : ℝ) (hDβ : D.β = β) (hβ : 0 < β)
    (hρ : D.ρ ∈ Set.Ioo (0:ℝ) 1) :
    0 < SKUpper.scalarSpeed D ∧ SKUpper.scalarSpeed D ≤ β ^ 2 := by
  obtain ⟨h0, h1⟩ := hρ
  have hN : (1:ℝ) ≤ (D.N:ℝ) := by exact_mod_cast D.positiveSize
  unfold SKUpper.scalarSpeed SKUpper.fieldSpeed SKUpper.incidentVariance SKUpper.oldTime
  rw [hDβ]
  have hb2 : 0 < β ^ 2 := pow_pos hβ 2
  have hr : 0 ≤ 1 - D.ρ := by linarith
  have hinc : 0 ≤ β ^ 2 * (1 - D.ρ) * ((D.N:ℝ) - 1) / (D.N:ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg hb2.le hr) (sub_nonneg.2 hN)) (by linarith)
  have hinc1 : β ^ 2 * (1 - D.ρ) * ((D.N:ℝ) - 1) / (D.N:ℝ) ≤ β ^ 2 * (1 - D.ρ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hb2.le hr]
  constructor
  · nlinarith [mul_pos hb2 h0]
  · nlinarith [hinc1]

private theorem child_core {X : Type} (b β t : ℝ) (μ : Paper.ParisiMeasure) (hb : 0 < b)
    (hbβ : b ≤ β) (hcap : scalarTreeSlopeCap β 18 ≤ t) (s : Paper.Overlap) (keep : X → Bool)
    (T : CompactTree X) (hsize : T.size ≤ 18)
    (hodd : Odd ((CompactTree.labels T).filter (fun x => keep x = true)).card) :
    Function.Odd (maskedScalarTree b μ s keep T) ∧
      LipschitzWith t.toNNReal (maskedScalarTree b μ s keep T) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hodd' : Odd (CompactTree.labels (selectTreeMarks keep T)).card := by
    rw [SKSharp.UpperFlank.selectTreeMarks_labels]
    exact hodd
  have hodd_f : Function.Odd (maskedScalarTree b μ s keep T) := by
    intro x
    show scalarTreeValue b μ s (selectTreeMarks keep T) (-x) =
      -scalarTreeValue b μ s (selectTreeMarks keep T) x
    rw [tree_neg b hb0 μ (selectTreeMarks keep T) s x, hodd'.neg_one_pow]
    ring
  have hbound : ∀ x, ‖(scalarTreePayoffJet b hb0 μ s (selectTreeMarks keep T)).first x‖ ≤
      scalarTreeSlopeCap b 18 := by
    intro x
    refine (scalarTree_spatialSlope_bound b hb0 μ s (selectTreeMarks keep T) x).trans ?_
    rw [selectTreeMarks_size]
    exact scalarTreeSlopeCap_mono b hsize
  have hd : ∀ x, HasDerivAt (scalarTreeValue b μ s (selectTreeMarks keep T))
      ((scalarTreePayoffJet b hb0 μ s (selectTreeMarks keep T)).first x) x :=
    fun x => (scalarTreePayoffJet b hb0 μ s (selectTreeMarks keep T)).hasFirst x
  have hcapb : scalarTreeSlopeCap b 18 ≤ t :=
    (slopeCap_le b β hb.le hbβ 18).trans hcap
  have hL := lip_of_deriv (scalarTreeValue b μ s (selectTreeMarks keep T))
    (fun x => (scalarTreePayoffJet b hb0 μ s (selectTreeMarks keep T)).first x)
    (scalarTreeSlopeCap b 18) hd hbound
  exact ⟨hodd_f, hL.weaken (Real.toNNReal_le_toNNReal hcapb)⟩

public theorem TaylorChild : SKSharp.Long.Taylor.ChildStatement := by
  unfold SKSharp.Long.Taylor.ChildStatement SKSharp.Long.Across
  intro β hβ K R _hR
  refine ⟨max 1 (scalarTreeSlopeCap β 18), 0, le_max_left _ _, le_rfl,
    Filter.Eventually.of_forall ?_⟩
  intro n d hdβ _hK _hRd _hN t ht _hBase
  rw [Real.rpow_zero, mul_one] at ht
  have hDβ : d.D.β = β := d.hDB.trans hdβ
  have hspeed := speed_bounds d.D β hDβ (by linarith) d.ht
  have hb : 0 < Real.sqrt (SKUpper.scalarSpeed d.D) := Real.sqrt_pos.mpr hspeed.1
  have hbβ : Real.sqrt (SKUpper.scalarSpeed d.D) ≤ β :=
    (Real.sqrt_le_sqrt hspeed.2).trans_eq (Real.sqrt_sq (by linarith))
  have hcap : scalarTreeSlopeCap β 18 ≤ t := le_trans (le_max_right _ _) ht
  unfold SKSharp.Long.Taylor.Child
  intro b₀ μ T s keep hsize _hfwd hodd f
  exact child_core (Real.sqrt (SKUpper.scalarSpeed d.D)) β t (SKUpper.imageProfile d.D) hb hbβ
    hcap s keep T hsize hodd

end

end SKSharp.Long.Proofs
