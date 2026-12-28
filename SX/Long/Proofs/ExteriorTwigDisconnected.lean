module
public import SX.Long.Statements.ExteriorTwig

namespace SKSharp.Long.Proofs

open MeasureTheory Set SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.LongTwig SKSharp.Long.Exterior

variable {X : Type}

private theorem norm_setIntegral_le {T : Type} [MeasurableSpace T] (ν : Measure T) [IsFiniteMeasure ν]
    (S : Set T) (hS : MeasurableSet S) (g : T → ℝ) (C : ℝ) (h : ∀ x ∈ S, ‖g x‖ ≤ C) :
    ‖∫ x in S, g x ∂ν‖ ≤ C * ν.real S := by
  have h1 : ∀ᵐ x ∂(ν.restrict S), ‖g x‖ ≤ C := (ae_restrict_iff' hS).2 (.of_forall h)
  have h2 := norm_integral_le_of_norm_le_const h1
  rw [measureReal_restrict_apply_univ] at h2
  exact h2

private theorem bounded_integrable {T : Type} [MeasurableSpace T] (ν : Measure T) [IsFiniteMeasure ν]
    (S : Set T) (g : T → ℝ) (K : ℝ) (hg : Measurable g) (hK : ∀ x, ‖g x‖ ≤ K) :
    Integrable g (ν.restrict S) :=
  Integrable.of_bound hg.aestronglyMeasurable K (.of_forall hK)

private theorem expand_bound {T : Type} [MeasurableSpace T] (ν : Measure T) [IsFiniteMeasure ν]
    (S : Set T) (hS : MeasurableSet S) (hm : ν.real S ≤ 1)
    (c00 d00 B K : ℝ) (c01 d01 c10 d10 : T → ℝ) (c11 d11 : T → T → ℝ)
    (hc01 : Measurable c01) (hd01 : Measurable d01) (hc10 : Measurable c10) (hd10 : Measurable d10)
    (hc11 : Measurable (fun z : T × T => c11 z.1 z.2)) (hd11 : Measurable (fun z : T × T => d11 z.1 z.2))
    (hc01K : ∀ x, ‖c01 x‖ ≤ K) (hd01K : ∀ x, ‖d01 x‖ ≤ K)
    (hc10K : ∀ x, ‖c10 x‖ ≤ K) (hd10K : ∀ x, ‖d10 x‖ ≤ K)
    (hc11K : ∀ x y, ‖c11 x y‖ ≤ K) (hd11K : ∀ x y, ‖d11 x y‖ ≤ K)
    (h00 : |c00 - d00| ≤ B) (h01 : ∀ x ∈ S, |c01 x - d01 x| ≤ B)
    (h10 : ∀ x ∈ S, |c10 x - d10 x| ≤ B) (h11 : ∀ x ∈ S, ∀ y ∈ S, |c11 x y - d11 x y| ≤ B) :
    |(c00 - ∫ x in S, c01 x ∂ν - ∫ r in S, (c10 r - ∫ r' in S, c11 r r' ∂ν) ∂ν) -
      (d00 - ∫ x in S, d01 x ∂ν - ∫ r in S, (d10 r - ∫ r' in S, d11 r r' ∂ν) ∂ν)| ≤ 4 * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans h00
  have hm0 : 0 ≤ ν.real S := measureReal_nonneg
  have hIc_m : Measurable (fun r => ∫ r' in S, c11 r r' ∂ν) := by
    have h := (hc11.stronglyMeasurable).integral_prod_right' (ν := ν.restrict S)
    exact h.measurable
  have hId_m : Measurable (fun r => ∫ r' in S, d11 r r' ∂ν) := by
    have h := (hd11.stronglyMeasurable).integral_prod_right' (ν := ν.restrict S)
    exact h.measurable
  have hIc_b : ∀ r, ‖∫ r' in S, c11 r r' ∂ν‖ ≤ K * ν.real S := fun r =>
    norm_setIntegral_le ν S hS (fun r' => c11 r r') K (fun r' _ => hc11K r r')
  have hId_b : ∀ r, ‖∫ r' in S, d11 r r' ∂ν‖ ≤ K * ν.real S := fun r =>
    norm_setIntegral_le ν S hS (fun r' => d11 r r') K (fun r' _ => hd11K r r')
  have hIc_int := bounded_integrable ν S _ (K * ν.real S) hIc_m hIc_b
  have hId_int := bounded_integrable ν S _ (K * ν.real S) hId_m hId_b
  have hJc_m : Measurable (fun r => c10 r - ∫ r' in S, c11 r r' ∂ν) := hc10.sub hIc_m
  have hJd_m : Measurable (fun r => d10 r - ∫ r' in S, d11 r r' ∂ν) := hd10.sub hId_m
  have hJc_int : Integrable (fun r => c10 r - ∫ r' in S, c11 r r' ∂ν) (ν.restrict S) :=
    bounded_integrable ν S _ (K + K * ν.real S) hJc_m (fun r =>
      (norm_sub_le _ _).trans (add_le_add (hc10K r) (hIc_b r)))
  have hJd_int : Integrable (fun r => d10 r - ∫ r' in S, d11 r r' ∂ν) (ν.restrict S) :=
    bounded_integrable ν S _ (K + K * ν.real S) hJd_m (fun r =>
      (norm_sub_le _ _).trans (add_le_add (hd10K r) (hId_b r)))
  have hc01_int : Integrable c01 (ν.restrict S) := bounded_integrable ν S _ K hc01 hc01K
  have hd01_int : Integrable d01 (ν.restrict S) := bounded_integrable ν S _ K hd01 hd01K
  have eA : (∫ x in S, c01 x ∂ν) - ∫ x in S, d01 x ∂ν = ∫ x in S, (c01 x - d01 x) ∂ν :=
    (integral_sub hc01_int hd01_int).symm
  have bA : |(∫ x in S, c01 x ∂ν) - ∫ x in S, d01 x ∂ν| ≤ B * ν.real S := by
    rw [eA, ← Real.norm_eq_abs]
    exact norm_setIntegral_le ν S hS (fun x => c01 x - d01 x) B (fun x hx => by
      rw [Real.norm_eq_abs]; exact h01 x hx)
  have bI : ∀ r ∈ S, |(∫ r' in S, c11 r r' ∂ν) - ∫ r' in S, d11 r r' ∂ν| ≤ B * ν.real S := by
    intro r hr
    have hc_int : Integrable (fun r' => c11 r r') (ν.restrict S) :=
      bounded_integrable ν S _ K (hc11.comp (measurable_const.prodMk measurable_id)) (fun r' => hc11K r r')
    have hd_int : Integrable (fun r' => d11 r r') (ν.restrict S) :=
      bounded_integrable ν S _ K (hd11.comp (measurable_const.prodMk measurable_id)) (fun r' => hd11K r r')
    rw [← integral_sub hc_int hd_int, ← Real.norm_eq_abs]
    exact norm_setIntegral_le ν S hS (fun r' => c11 r r' - d11 r r') B (fun r' hr' => by
      rw [Real.norm_eq_abs]; exact h11 r hr r' hr')
  have eJ : (∫ r in S, (c10 r - ∫ r' in S, c11 r r' ∂ν) ∂ν) - ∫ r in S, (d10 r - ∫ r' in S, d11 r r' ∂ν) ∂ν =
      ∫ r in S, ((c10 r - d10 r) - ((∫ r' in S, c11 r r' ∂ν) - ∫ r' in S, d11 r r' ∂ν)) ∂ν := by
    rw [← integral_sub hJc_int hJd_int]
    congr 1
    funext r
    ring
  have bJ : |(∫ r in S, (c10 r - ∫ r' in S, c11 r r' ∂ν) ∂ν) - ∫ r in S, (d10 r - ∫ r' in S, d11 r r' ∂ν) ∂ν| ≤
      (B + B * ν.real S) * ν.real S := by
    rw [eJ, ← Real.norm_eq_abs]
    refine norm_setIntegral_le ν S hS _ (B + B * ν.real S) (fun r hr => ?_)
    rw [Real.norm_eq_abs]
    have h1 := h10 r hr
    have h2 := bI r hr
    have h3 : |(c10 r - d10 r) - ((∫ r' in S, c11 r r' ∂ν) - ∫ r' in S, d11 r r' ∂ν)| ≤
        |c10 r - d10 r| + |(∫ r' in S, c11 r r' ∂ν) - ∫ r' in S, d11 r r' ∂ν| := abs_sub _ _
    linarith
  have hA := abs_le.1 bA
  have hJ := abs_le.1 bJ
  have h0 := abs_le.1 h00
  have hfin : B + B * ν.real S + (B + B * ν.real S) * ν.real S ≤ 4 * B := by
    nlinarith [mul_nonneg (mul_nonneg hB0 (sub_nonneg.2 hm)) hm0]
  have expr : (c00 - ∫ x in S, c01 x ∂ν - ∫ r in S, (c10 r - ∫ r' in S, c11 r r' ∂ν) ∂ν) -
      (d00 - ∫ x in S, d01 x ∂ν - ∫ r in S, (d10 r - ∫ r' in S, d11 r r' ∂ν) ∂ν) =
      (c00 - d00) - ((∫ x in S, c01 x ∂ν) - ∫ x in S, d01 x ∂ν) -
        ((∫ r in S, (c10 r - ∫ r' in S, c11 r r' ∂ν) ∂ν) - ∫ r in S, (d10 r - ∫ r' in S, d11 r r' ∂ν) ∂ν) := by
    ring
  rw [expr]
  apply abs_le.2
  constructor <;> linarith [h0.1, h0.2, hA.1, hA.2, hJ.1, hJ.2]

private theorem three_diff {X : Type} (β : ℝ) (μ : Paper.ParisiMeasure) (A B C : X → Bool)
    (T : SKSharp.Heat.CompactTree X) (b : ℝ)
    (hA : |SKSharp.Scalar.scalarSelected β μ A T| ≤ b)
    (hB : |SKSharp.Scalar.scalarSelected β μ B T| ≤ b)
    (hC : |SKSharp.Scalar.scalarSelected β μ C T| ≤ b) :
    |SKSharp.Scalar.scalarThreeConnected β μ A B C T -
      SKSharp.Scalar.scalarSelected β μ (fun z => (A z || B z) || C z) T| ≤ 5 * b := by
  have one (K : X → Bool) : |SKSharp.Scalar.scalarSelected β μ K T| ≤ 1 := by
    have h := SKSharp.Scalar.scalarSelected_bound β μ K T
    rwa [Real.norm_eq_abs] at h
  have hA1 := one A
  have hB1 := one B
  have hC1 := one C
  have hBC := one (fun z => B z || C z)
  have hAC := one (fun z => A z || C z)
  have hAB := one (fun z => A z || B z)
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hA
  have e : SKSharp.Scalar.scalarThreeConnected β μ A B C T -
      SKSharp.Scalar.scalarSelected β μ (fun z => (A z || B z) || C z) T =
      -(SKSharp.Scalar.scalarSelected β μ A T * SKSharp.Scalar.scalarSelected β μ (fun z => B z || C z) T)
      - SKSharp.Scalar.scalarSelected β μ B T * SKSharp.Scalar.scalarSelected β μ (fun z => A z || C z) T
      - SKSharp.Scalar.scalarSelected β μ (fun z => A z || B z) T * SKSharp.Scalar.scalarSelected β μ C T
      + 2 * (SKSharp.Scalar.scalarSelected β μ A T * SKSharp.Scalar.scalarSelected β μ B T *
          SKSharp.Scalar.scalarSelected β μ C T) := by
    unfold SKSharp.Scalar.scalarThreeConnected
    ring
  have p1 : |SKSharp.Scalar.scalarSelected β μ A T * SKSharp.Scalar.scalarSelected β μ (fun z => B z || C z) T| ≤ b := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hBC).trans hA
  have p2 : |SKSharp.Scalar.scalarSelected β μ B T * SKSharp.Scalar.scalarSelected β μ (fun z => A z || C z) T| ≤ b := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hAC).trans hB
  have p3 : |SKSharp.Scalar.scalarSelected β μ (fun z => A z || B z) T * SKSharp.Scalar.scalarSelected β μ C T| ≤ b := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hAB).trans hC
  have p4 : |2 * (SKSharp.Scalar.scalarSelected β μ A T * SKSharp.Scalar.scalarSelected β μ B T *
          SKSharp.Scalar.scalarSelected β μ C T)| ≤ 2 * b := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_mul]
    have hab : |SKSharp.Scalar.scalarSelected β μ A T * SKSharp.Scalar.scalarSelected β μ B T| ≤ b := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hB1).trans hA
    have := mul_le_mul hab hC1 (abs_nonneg _) hb0
    linarith [this]
  rw [e]
  have h1 := abs_le.1 p1
  have h2 := abs_le.1 p2
  have h3 := abs_le.1 p3
  have h4 := abs_le.1 p4
  apply abs_le.2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

private theorem run_leaf_one {X : Type} (w : CompactWeights) (p : ClockLevel) (x h : X)
    (F : CompactTree X → ℝ) :
    CompactTree.run w p [x] (CompactTree.twig h) F =
      F (.leaf (x ::ₘ h ::ₘ 0)) -
        ∫ r in Ioc p 1, F (CompactTree.branchAt r x (CompactTree.twig h)) ∂w.free := rfl

private theorem run_two {X : Type} (w : CompactWeights) (p : ClockLevel) (h k x y : X)
    (F : CompactTree X → CompactTree X → ℝ) :
    CompactTree.run w p [x] (CompactTree.twig h)
        (fun V => CompactTree.run w p [y] (CompactTree.twig k) (F V)) =
      (F (.leaf (x ::ₘ h ::ₘ 0)) (.leaf (y ::ₘ k ::ₘ 0)) -
        ∫ r' in Ioc p 1, F (.leaf (x ::ₘ h ::ₘ 0)) (CompactTree.branchAt r' y (CompactTree.twig k)) ∂w.free) -
      ∫ r in Ioc p 1, (F (CompactTree.branchAt r x (CompactTree.twig h)) (.leaf (y ::ₘ k ::ₘ 0)) -
        ∫ r' in Ioc p 1, F (CompactTree.branchAt r x (CompactTree.twig h))
          (CompactTree.branchAt r' y (CompactTree.twig k)) ∂w.free) ∂w.free := by
  rw [run_leaf_one]
  simp only [run_leaf_one]

private theorem jointName_cases (o : JointName 1) :
    o = (some 0, false) ∨ o = (some 0, true) ∨ o = (none, false) ∨ o = (none, true) := by
  obtain ⟨a, b⟩ := o
  rcases a with _ | ⟨k⟩
  · rcases b with _ | _ <;> simp
  · have : k = 0 := Fin.ext (by have := k.isLt; omega)
    subst this
    rcases b with _ | _ <;> simp

mutual
  private theorem shareLeaf_mem (x y : X) : (T : CompactTree X) → T.shareLeaf x y → x ∈ T.labels ∧ y ∈ T.labels
    | .leaf A, h => by
      simp only [CompactTree.shareLeaf, CompactTree.labels] at h ⊢
      exact h
    | .fork q cs, h => by
      simp only [CompactTree.shareLeaf, CompactTree.labels] at h ⊢
      exact shareLeafForest_mem x y cs h

  private theorem shareLeafForest_mem (x y : X) : (cs : CompactForest X) → CompactTree.shareLeafForest x y cs →
      x ∈ CompactTree.forestLabels cs ∧ y ∈ CompactTree.forestLabels cs
    | .nil, h => by
      simp only [CompactTree.shareLeafForest] at h
    | .cons t ts, h => by
      simp only [CompactTree.shareLeafForest, CompactTree.forestLabels, Multiset.mem_add] at h ⊢
      rcases h with h | h
      · have := shareLeaf_mem x y t h
        exact ⟨Or.inl this.1, Or.inl this.2⟩
      · have := shareLeafForest_mem x y ts h
        exact ⟨Or.inr this.1, Or.inr this.2⟩
end

private theorem not_shareLeaf_of_labels (x y : X) (t : CompactTree X)
    (h : ¬(x ∈ t.labels ∧ y ∈ t.labels)) : ¬ t.shareLeaf x y :=
  fun hs => h (shareLeaf_mem x y t hs)

mutual
  private theorem labels_retime (g : ClockLevel → ClockLevel) : (T : CompactTree X) →
      (T.retimeClocks g).labels = T.labels
    | .leaf A => rfl
    | .fork q cs => by
      simp only [CompactTree.retimeClocks, CompactTree.labels]
      exact forestLabels_retime g cs

  private theorem forestLabels_retime (g : ClockLevel → ClockLevel) : (cs : CompactForest X) →
      CompactTree.forestLabels (cs.retimeClocks g) = CompactTree.forestLabels cs
    | .nil => rfl
    | .cons t ts => by
      simp only [CompactForest.retimeClocks, CompactTree.forestLabels]
      rw [labels_retime g t, forestLabels_retime g ts]
end

@[simp] private theorem side_eq (c : Bool) : (side c : JointName 1) = (some 0, c) := rfl
@[simp] private theorem current_eq (c : Bool) : (current c : JointName 1) = (none, c) := rfl
@[simp] private theorem mark_eq (i : ℕ) (b : Bool) : (mark i b : Name (JointName 1)) = Sum.inr (i, b) := rfl
@[simp] private theorem twig_labels_eq (x : Name (JointName 1)) :
    (CompactTree.twig x).labels = x ::ₘ 0 := rfl
@[simp] private theorem labels_retime_eq (g : ClockLevel → ClockLevel) (T : CompactTree (Name (JointName 1))) :
    (T.retimeClocks g).labels = T.labels := labels_retime g T

mutual

  private theorem retime_ordered (g : ClockLevel → ClockLevel) (hg : StrictMono g) :
      (T : CompactTree X) → T.orderedForks → (T.retimeClocks g).orderedForks
    | .leaf A, _ => trivial
    | .fork q cs, h => by
      simp only [CompactTree.retimeClocks, CompactTree.orderedForks]
      exact retime_ordered_forest g hg q cs h

  private theorem retime_ordered_forest (g : ClockLevel → ClockLevel) (hg : StrictMono g)
      (lower : ClockLevel) : (cs : CompactForest X) → CompactTree.orderedForest lower cs →
      CompactTree.orderedForest (g lower) (cs.retimeClocks g)
    | .nil, _ => trivial
    | .cons t ts, h => by
      obtain ⟨h1, h2, h3⟩ := h
      simp only [CompactForest.retimeClocks, CompactTree.orderedForest]
      refine ⟨?_, retime_ordered g hg t h2, retime_ordered_forest g hg lower ts h3⟩
      intro q' cs' e
      cases t with
      | leaf A => cases e
      | fork q1 cs1 =>
        simp only [CompactTree.retimeClocks, CompactTree.fork.injEq] at e
        obtain ⟨he, _⟩ := e
        rw [← he]
        exact hg (h1 q1 cs1 rfl)
end

private theorem pair_bound (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (T : CompactTree X)
    (x y : X) (hO : T.orderedForks) (hd : T.labels.Nodup) (hxy : x ≠ y)
    (hx : x ∈ T.labels) (hy : y ∈ T.labels) (hS : ¬T.shareLeaf x y) :
    |SKSharp.Scalar.scalarSelected β μ (SKSharp.Scalar.keepPair x y) T| ≤
      β ^ 2 * ((T.sharedLevel x y : ClockLevel) : ℝ) := by
  unfold SKSharp.Scalar.scalarSelected
  rw [SKSharp.Scalar.maskedScalarTree_pair_gamma β hβ μ T hO hd hxy hx hy hS]
  obtain ⟨h0, h1⟩ := SKSharp.UpperFlank.gamma_small_level β hβ μ (T.sharedLevel x y)
  rw [abs_of_nonneg h0]
  exact h1

private theorem sharedLevel_inner (x y : X) (g : ClockLevel → ClockLevel) (q' p' : ClockLevel)
    (C D A B : CompactTree X)
    (hC : ¬(x ∈ C.labels ∧ y ∈ C.labels)) (hD : ¬(x ∈ D.labels ∧ y ∈ D.labels))
    (hA : ¬(x ∈ A.labels ∧ y ∈ A.labels)) (hB : ¬(x ∈ B.labels ∧ y ∈ B.labels))
    (hxP : x ∈ A.labels ∨ x ∈ B.labels) (hyP : y ∈ A.labels ∨ y ∈ B.labels) :
    (CompactTree.fork (g q') (CompactForest.cons (C.retimeClocks g) (CompactForest.cons (D.retimeClocks g)
      (CompactForest.cons (CompactTree.fork (g p') (CompactForest.cons (A.retimeClocks g)
        (CompactForest.cons (B.retimeClocks g) CompactForest.nil))) CompactForest.nil)))).sharedLevel x y
      = g p' := by
  have hA' : ¬(x ∈ (A.retimeClocks g).labels ∧ y ∈ (A.retimeClocks g).labels) := by
    rw [labels_retime]; exact hA
  have hB' : ¬(x ∈ (B.retimeClocks g).labels ∧ y ∈ (B.retimeClocks g).labels) := by
    rw [labels_retime]; exact hB
  have hC' : ¬(x ∈ (C.retimeClocks g).labels ∧ y ∈ (C.retimeClocks g).labels) := by
    rw [labels_retime]; exact hC
  have hD' : ¬(x ∈ (D.retimeClocks g).labels ∧ y ∈ (D.retimeClocks g).labels) := by
    rw [labels_retime]; exact hD
  have hxP' : x ∈ (A.retimeClocks g).labels ∨ x ∈ (B.retimeClocks g).labels := by
    rw [labels_retime, labels_retime]; exact hxP
  have hyP' : y ∈ (A.retimeClocks g).labels ∨ y ∈ (B.retimeClocks g).labels := by
    rw [labels_retime, labels_retime]; exact hyP
  have hP : x ∈ (CompactTree.fork (g p') (CompactForest.cons (A.retimeClocks g)
      (CompactForest.cons (B.retimeClocks g) CompactForest.nil))).labels ∧
      y ∈ (CompactTree.fork (g p') (CompactForest.cons (A.retimeClocks g)
      (CompactForest.cons (B.retimeClocks g) CompactForest.nil))).labels := by
    simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.mem_add, Multiset.add_zero]
    exact ⟨hxP', hyP'⟩
  simp only [CompactTree.sharedLevel, CompactTree.sharedLevelForest, eq_false hC', eq_false hD',
    eq_true hP, eq_false hA', eq_false hB', ite_true, ite_false]

private theorem sharedLevel_outer (x y : X) (g : ClockLevel → ClockLevel) (q' : ClockLevel)
    (C D P : CompactTree X)
    (hC : ¬(x ∈ C.labels ∧ y ∈ C.labels)) (hD : ¬(x ∈ D.labels ∧ y ∈ D.labels))
    (hP : ¬(x ∈ P.labels ∧ y ∈ P.labels)) :
    (CompactTree.fork (g q') (CompactForest.cons (C.retimeClocks g) (CompactForest.cons (D.retimeClocks g)
      (CompactForest.cons (P.retimeClocks g) CompactForest.nil)))).sharedLevel x y = g q' := by
  have hC' : ¬(x ∈ (C.retimeClocks g).labels ∧ y ∈ (C.retimeClocks g).labels) := by
    rw [labels_retime]; exact hC
  have hD' : ¬(x ∈ (D.retimeClocks g).labels ∧ y ∈ (D.retimeClocks g).labels) := by
    rw [labels_retime]; exact hD
  have hP' : ¬(x ∈ (P.retimeClocks g).labels ∧ y ∈ (P.retimeClocks g).labels) := by
    rw [labels_retime]; exact hP
  simp only [CompactTree.sharedLevel, CompactTree.sharedLevelForest, eq_false hC', eq_false hD',
    eq_false hP', ite_false]

private theorem not_shareLeaf_three (x y : X) (q' : ClockLevel) (C D P : CompactTree X)
    (hC : ¬ C.shareLeaf x y) (hD : ¬ D.shareLeaf x y) (hP : ¬ P.shareLeaf x y) :
    ¬ (CompactTree.fork q' (CompactForest.cons C (CompactForest.cons D
      (CompactForest.cons P CompactForest.nil)))).shareLeaf x y := by
  simp only [CompactTree.shareLeaf, CompactTree.shareLeafForest]
  tauto

private theorem not_shareLeaf_two (x y : X) (p' : ClockLevel) (A B : CompactTree X)
    (hA : ¬ A.shareLeaf x y) (hB : ¬ B.shareLeaf x y) :
    ¬ (CompactTree.fork p' (CompactForest.cons A (CompactForest.cons B CompactForest.nil))).shareLeaf x y := by
  simp only [CompactTree.shareLeaf, CompactTree.shareLeafForest]
  tauto

private theorem retime_outer (g : ClockLevel → ClockLevel) (q : ClockLevel) (C D P : CompactTree X) :
    (CompactTree.fork q (CompactForest.cons C (CompactForest.cons D
      (CompactForest.cons P CompactForest.nil)))).retimeClocks g =
    CompactTree.fork (g q) (CompactForest.cons (C.retimeClocks g) (CompactForest.cons (D.retimeClocks g)
      (CompactForest.cons (P.retimeClocks g) CompactForest.nil))) := rfl

private theorem pack_FF (p q : ClockLevel) (e f : Bool) (U V W : CompactTree (Name (JointName 1))) :
    LongTwig.pack p q (false, false, e, f) U V W = CompactTree.fork q (CompactForest.cons U
      (CompactForest.cons (CompactTree.twig (Sum.inl (side true)))
        (CompactForest.cons (CompactTree.fork p (CompactForest.cons V (CompactForest.cons W CompactForest.nil)))
          CompactForest.nil))) := rfl

private theorem pack_FT (p q : ClockLevel) (e f : Bool) (U V W : CompactTree (Name (JointName 1))) :
    LongTwig.pack p q (false, true, e, f) U V W = CompactTree.fork q (CompactForest.cons U
      (CompactForest.cons (CompactTree.twig (Sum.inl (side true)))
        (CompactForest.cons (CompactTree.fork p (CompactForest.cons W (CompactForest.cons V CompactForest.nil)))
          CompactForest.nil))) := rfl

private theorem pack_TF (p q : ClockLevel) (e f : Bool) (U V W : CompactTree (Name (JointName 1))) :
    LongTwig.pack p q (true, false, e, f) U V W = CompactTree.fork q (CompactForest.cons
      (CompactTree.twig (Sum.inl (side false))) (CompactForest.cons U
        (CompactForest.cons (CompactTree.fork p (CompactForest.cons V (CompactForest.cons W CompactForest.nil)))
          CompactForest.nil))) := rfl

private theorem pack_TT (p q : ClockLevel) (e f : Bool) (U V W : CompactTree (Name (JointName 1))) :
    LongTwig.pack p q (true, true, e, f) U V W = CompactTree.fork q (CompactForest.cons
      (CompactTree.twig (Sum.inl (side false))) (CompactForest.cons U
        (CompactForest.cons (CompactTree.fork p (CompactForest.cons W (CompactForest.cons V CompactForest.nil)))
          CompactForest.nil))) := rfl

private theorem pack_pairs (i j : ℕ) (hij : i ≠ j) (p q : ClockLevel) (φ : ClockLevel → ClockLevel)
    (u : Choice) (U V W : CompactTree (Name (JointName 1)))
    (hU : U.labels = (Sum.inl (side u.1) : Name (JointName 1)) ::ₘ mark i u.2.2.1 ::ₘ mark j u.2.2.2 ::ₘ 0)
    (hV : V.labels = (Sum.inl (current u.2.1) : Name (JointName 1)) ::ₘ mark i (!u.2.2.1) ::ₘ 0)
    (hW : W.labels = (Sum.inl (current (!u.2.1)) : Name (JointName 1)) ::ₘ mark j (!u.2.2.2) ::ₘ 0) :
    ¬ ((LongTwig.pack p q u U V W).retimeClocks φ).shareLeaf (Sum.inl (current false)) (Sum.inl (current true)) ∧
    ((LongTwig.pack p q u U V W).retimeClocks φ).sharedLevel (Sum.inl (current false)) (Sum.inl (current true)) = φ p ∧
    ¬ ((LongTwig.pack p q u U V W).retimeClocks φ).shareLeaf (mark i false) (mark i true) ∧
    ((LongTwig.pack p q u U V W).retimeClocks φ).sharedLevel (mark i false) (mark i true) = φ q ∧
    ¬ ((LongTwig.pack p q u U V W).retimeClocks φ).shareLeaf (mark j false) (mark j true) ∧
    ((LongTwig.pack p q u U V W).retimeClocks φ).sharedLevel (mark j false) (mark j true) = φ q := by
  obtain ⟨c, h, e, f⟩ := u
  have hji : j ≠ i := Ne.symm hij
  cases c <;> cases h
  · rw [pack_FF, retime_outer]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply not_shareLeaf_three
      · apply not_shareLeaf_of_labels; cases e <;> cases f <;> simp [*]
      · apply not_shareLeaf_of_labels; simp [*]
      · apply not_shareLeaf_two
        · apply not_shareLeaf_of_labels; rw [labels_retime, hV]; simp [*]
        · apply not_shareLeaf_of_labels; rw [labels_retime, hW]; simp [*]
    · apply sharedLevel_inner
      · rw [hU]; cases e <;> cases f <;> simp [*]
      · simp [*]
      · rw [hV]; simp [*]
      · rw [hW]; simp [*]
      · left; rw [hV]; simp [*]
      · right; rw [hW]; simp [*]
    · apply not_shareLeaf_three
      · apply not_shareLeaf_of_labels; cases e <;> cases f <;> simp [*]
      · apply not_shareLeaf_of_labels; simp [*]
      · apply not_shareLeaf_two
        · apply not_shareLeaf_of_labels; rw [labels_retime, hV]; cases e <;> cases f <;> simp [*]
        · apply not_shareLeaf_of_labels; rw [labels_retime, hW]; cases e <;> cases f <;> simp [*]
    · apply sharedLevel_outer
      · rw [hU]; cases e <;> cases f <;> simp [*]
      · simp [*]
      · simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.add_zero, hV, hW]
        cases e <;> cases f <;> simp [*]
    · apply not_shareLeaf_three
      · apply not_shareLeaf_of_labels; cases e <;> cases f <;> simp [*]
      · apply not_shareLeaf_of_labels; simp [*]
      · apply not_shareLeaf_two
        · apply not_shareLeaf_of_labels; rw [labels_retime, hV]; cases e <;> cases f <;> simp [*]
        · apply not_shareLeaf_of_labels; rw [labels_retime, hW]; cases e <;> cases f <;> simp [*]
    · apply sharedLevel_outer
      · rw [hU]; cases e <;> cases f <;> simp [*]
      · simp [*]
      · simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.add_zero, hV, hW]
        cases e <;> cases f <;> simp [*]
  · rw [pack_FT, retime_outer]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply not_shareLeaf_three
      · apply not_shareLeaf_of_labels; cases e <;> cases f <;> simp [*]
      · apply not_shareLeaf_of_labels; simp [*]
      · apply not_shareLeaf_two
        · apply not_shareLeaf_of_labels; rw [labels_retime, hW]; simp [*]
        · apply not_shareLeaf_of_labels; rw [labels_retime, hV]; simp [*]
    · apply sharedLevel_inner
      · rw [hU]; cases e <;> cases f <;> simp [*]
      · simp [*]
      · rw [hW]; simp [*]
      · rw [hV]; simp [*]
      · left; rw [hW]; simp [*]
      · right; rw [hV]; simp [*]
    · apply not_shareLeaf_three
      · apply not_shareLeaf_of_labels; cases e <;> cases f <;> simp [*]
      · apply not_shareLeaf_of_labels; simp [*]
      · apply not_shareLeaf_two
        · apply not_shareLeaf_of_labels; rw [labels_retime, hW]; cases e <;> cases f <;> simp [*]
        · apply not_shareLeaf_of_labels; rw [labels_retime, hV]; cases e <;> cases f <;> simp [*]
    · apply sharedLevel_outer
      · rw [hU]; cases e <;> cases f <;> simp [*]
      · simp [*]
      · simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.add_zero, hV, hW]
        cases e <;> cases f <;> simp [*]
    · apply not_shareLeaf_three
      · apply not_shareLeaf_of_labels; cases e <;> cases f <;> simp [*]
      · apply not_shareLeaf_of_labels; simp [*]
      · apply not_shareLeaf_two
        · apply not_shareLeaf_of_labels; rw [labels_retime, hW]; cases e <;> cases f <;> simp [*]
        · apply not_shareLeaf_of_labels; rw [labels_retime, hV]; cases e <;> cases f <;> simp [*]
    · apply sharedLevel_outer
      · rw [hU]; cases e <;> cases f <;> simp [*]
      · simp [*]
      · simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.add_zero, hV, hW]
        cases e <;> cases f <;> simp [*]
  · rw [pack_TF, retime_outer]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply not_shareLeaf_three
      · apply not_shareLeaf_of_labels; simp [*]
      · apply not_shareLeaf_of_labels; cases e <;> cases f <;> simp [*]
      · apply not_shareLeaf_two
        · apply not_shareLeaf_of_labels; rw [labels_retime, hV]; simp [*]
        · apply not_shareLeaf_of_labels; rw [labels_retime, hW]; simp [*]
    · apply sharedLevel_inner
      · simp [*]
      · rw [hU]; cases e <;> cases f <;> simp [*]
      · rw [hV]; simp [*]
      · rw [hW]; simp [*]
      · left; rw [hV]; simp [*]
      · right; rw [hW]; simp [*]
    · apply not_shareLeaf_three
      · apply not_shareLeaf_of_labels; simp [*]
      · apply not_shareLeaf_of_labels; cases e <;> cases f <;> simp [*]
      · apply not_shareLeaf_two
        · apply not_shareLeaf_of_labels; rw [labels_retime, hV]; cases e <;> cases f <;> simp [*]
        · apply not_shareLeaf_of_labels; rw [labels_retime, hW]; cases e <;> cases f <;> simp [*]
    · apply sharedLevel_outer
      · simp [*]
      · rw [hU]; cases e <;> cases f <;> simp [*]
      · simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.add_zero, hV, hW]
        cases e <;> cases f <;> simp [*]
    · apply not_shareLeaf_three
      · apply not_shareLeaf_of_labels; simp [*]
      · apply not_shareLeaf_of_labels; cases e <;> cases f <;> simp [*]
      · apply not_shareLeaf_two
        · apply not_shareLeaf_of_labels; rw [labels_retime, hV]; cases e <;> cases f <;> simp [*]
        · apply not_shareLeaf_of_labels; rw [labels_retime, hW]; cases e <;> cases f <;> simp [*]
    · apply sharedLevel_outer
      · simp [*]
      · rw [hU]; cases e <;> cases f <;> simp [*]
      · simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.add_zero, hV, hW]
        cases e <;> cases f <;> simp [*]
  · rw [pack_TT, retime_outer]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply not_shareLeaf_three
      · apply not_shareLeaf_of_labels; simp [*]
      · apply not_shareLeaf_of_labels; cases e <;> cases f <;> simp [*]
      · apply not_shareLeaf_two
        · apply not_shareLeaf_of_labels; rw [labels_retime, hW]; simp [*]
        · apply not_shareLeaf_of_labels; rw [labels_retime, hV]; simp [*]
    · apply sharedLevel_inner
      · simp [*]
      · rw [hU]; cases e <;> cases f <;> simp [*]
      · rw [hW]; simp [*]
      · rw [hV]; simp [*]
      · left; rw [hW]; simp [*]
      · right; rw [hV]; simp [*]
    · apply not_shareLeaf_three
      · apply not_shareLeaf_of_labels; simp [*]
      · apply not_shareLeaf_of_labels; cases e <;> cases f <;> simp [*]
      · apply not_shareLeaf_two
        · apply not_shareLeaf_of_labels; rw [labels_retime, hW]; cases e <;> cases f <;> simp [*]
        · apply not_shareLeaf_of_labels; rw [labels_retime, hV]; cases e <;> cases f <;> simp [*]
    · apply sharedLevel_outer
      · simp [*]
      · rw [hU]; cases e <;> cases f <;> simp [*]
      · simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.add_zero, hV, hW]
        cases e <;> cases f <;> simp [*]
    · apply not_shareLeaf_three
      · apply not_shareLeaf_of_labels; simp [*]
      · apply not_shareLeaf_of_labels; cases e <;> cases f <;> simp [*]
      · apply not_shareLeaf_two
        · apply not_shareLeaf_of_labels; rw [labels_retime, hW]; cases e <;> cases f <;> simp [*]
        · apply not_shareLeaf_of_labels; rw [labels_retime, hV]; cases e <;> cases f <;> simp [*]
    · apply sharedLevel_outer
      · simp [*]
      · rw [hU]; cases e <;> cases f <;> simp [*]
      · simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.add_zero, hV, hW]
        cases e <;> cases f <;> simp [*]

private theorem labels_pack_eq (i j : ℕ) (hij : i ≠ j) (p q : ClockLevel) (u : Choice)
    (U V W : CompactTree (Name (JointName 1)))
    (hU : U.labels = (Sum.inl (side u.1) : Name (JointName 1)) ::ₘ mark i u.2.2.1 ::ₘ mark j u.2.2.2 ::ₘ 0)
    (hV : V.labels = (Sum.inl (current u.2.1) : Name (JointName 1)) ::ₘ mark i (!u.2.2.1) ::ₘ 0)
    (hW : W.labels = (Sum.inl (current (!u.2.1)) : Name (JointName 1)) ::ₘ mark j (!u.2.2.2) ::ₘ 0) :
    (LongTwig.pack p q u U V W).labels = (active ({i,j} : Finset ℕ)).val := by
  obtain ⟨c, h, e, f⟩ := u
  have hji : j ≠ i := Ne.symm hij
  have key : ∀ a, a ∈ (LongTwig.pack p q (c,h,e,f) U V W).labels ↔
      a ∈ (active ({i,j} : Finset ℕ)).val := by
    intro a
    rcases a with o | ⟨l, b⟩
    · rcases jointName_cases o with rfl | rfl | rfl | rfl <;> cases c <;> cases h <;>
        simp [LongTwig.pack, CompactTree.labels, CompactTree.forestLabels, CompactTree.twig,
          hU, hV, hW, side, current, mark, Finset.mem_val]
    · show _ ↔ mark l b ∈ (active ({i,j} : Finset ℕ)).val
      rw [Finset.mem_val, active_mark]
      cases c <;> cases h <;>
        simp [LongTwig.pack, CompactTree.labels, CompactTree.forestLabels, CompactTree.twig,
          hU, hV, hW, side, current, mark, Finset.mem_insert, Finset.mem_singleton] <;>
        cases b <;> cases e <;> cases f <;> by_cases hli : l = i <;> by_cases hlj : l = j <;>
        simp_all
  have nd : (LongTwig.pack p q (c,h,e,f) U V W).labels.Nodup := by
    cases c <;> cases h <;>
      simp [LongTwig.pack, CompactTree.labels, CompactTree.forestLabels, CompactTree.twig,
        hU, hV, hW, side, current, mark, Multiset.nodup_cons, hij, hji]
  exact (Multiset.Nodup.ext nd (active ({i,j} : Finset ℕ)).nodup).2 key

private theorem arm_facts (p : ClockLevel) (x y : X) (V : CompactTree X)
    (hV : V = CompactTree.leaf (y ::ₘ x ::ₘ 0) ∨
      ∃ r : ClockLevel, p < r ∧ V = CompactTree.branchAt r y (CompactTree.twig x)) :
    V.labels = x ::ₘ y ::ₘ 0 ∧ V.orderedForks ∧ ∀ r cs, V = .fork r cs → p < r := by
  rcases hV with rfl | ⟨r, hr, rfl⟩
  · refine ⟨?_, trivial, ?_⟩
    · simp only [CompactTree.labels]
      exact Multiset.cons_swap _ _ _
    · intro r cs h
      cases h
  · refine ⟨?_, ?_, ?_⟩
    · simp [CompactTree.branchAt, CompactTree.twig, CompactTree.labels, CompactTree.forestLabels]
    · simp [CompactTree.branchAt, CompactTree.twig, CompactTree.orderedForks,
        CompactTree.orderedForest]
    · intro r' cs h
      cases h
      exact hr

mutual
  private theorem clockOrd_tree (q : ClockLevel) : (T : CompactTree X) → T.orderedForks →
      (∀ r cs, T = .fork r cs → q ≤ r) → CompactShape.clockOrdered q (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2
    | .leaf A, _, _ => by
      simp [CompactShape.shapeOf, CompactShape.clockOrdered]
    | .fork r cs, h, hr => by
      simp only [CompactShape.shapeOf, CompactShape.clockOrdered]
      exact ⟨hr r cs rfl, clockOrd_forest r cs h⟩

  private theorem clockOrd_forest (q : ClockLevel) : (cs : CompactForest X) → CompactTree.orderedForest q cs →
      CompactShape.forestClockOrdered q (CompactShape.forestShapeOf cs).1 (CompactShape.forestShapeOf cs).2
    | .nil, _ => by
      simp [CompactShape.forestShapeOf, CompactShape.forestClockOrdered]
    | .cons t ts, h => by
      obtain ⟨h1, h2, h3⟩ := h
      simp only [CompactShape.forestShapeOf, CompactShape.forestClockOrdered]
      exact ⟨clockOrd_tree q t h2 (fun r cs e => (h1 r cs e).le), clockOrd_forest q ts h3⟩
end

private theorem ordered_forward_zero (T : CompactTree X) (h : T.orderedForks) : T.forward 0 :=
  clockOrd_tree 0 T h (fun r _ _ => by simp)

private theorem twig_ordered (x : X) : (CompactTree.twig x).orderedForks := trivial

private theorem twig_not_fork (x : X) (r : ClockLevel) (cs : CompactForest X) :
    CompactTree.twig x ≠ CompactTree.fork r cs := fun h => by
  simp [CompactTree.twig] at h

private theorem pack_ordered (p q : ClockLevel) (u : Choice) (U V W : CompactTree (Name (JointName 1)))
    (hU : U.orderedForks) (hUq : ∀ r cs, U = .fork r cs → q < r) (hqp : q < p)
    (hV : V.orderedForks) (hVp : ∀ r cs, V = .fork r cs → p < r)
    (hW : W.orderedForks) (hWp : ∀ r cs, W = .fork r cs → p < r) :
    (LongTwig.pack p q u U V W).orderedForks := by
  obtain ⟨c, h, e, f⟩ := u
  cases c <;> cases h
  · rw [pack_FF]
    show CompactTree.orderedForest q _
    refine ⟨fun r cs hr => hUq r cs hr, hU, fun r cs hr => (twig_not_fork _ r cs hr).elim,
      twig_ordered _, fun r cs hr => ?_, ?_, trivial⟩
    · have := (CompactTree.fork.inj hr).1
      rw [← this]; exact hqp
    · show CompactTree.orderedForest p _
      exact ⟨fun r cs hr => hVp r cs hr, hV, fun r cs hr => hWp r cs hr, hW, trivial⟩
  · rw [pack_FT]
    show CompactTree.orderedForest q _
    refine ⟨fun r cs hr => hUq r cs hr, hU, fun r cs hr => (twig_not_fork _ r cs hr).elim,
      twig_ordered _, fun r cs hr => ?_, ?_, trivial⟩
    · have := (CompactTree.fork.inj hr).1
      rw [← this]; exact hqp
    · show CompactTree.orderedForest p _
      exact ⟨fun r cs hr => hWp r cs hr, hW, fun r cs hr => hVp r cs hr, hV, trivial⟩
  · rw [pack_TF]
    show CompactTree.orderedForest q _
    refine ⟨fun r cs hr => (twig_not_fork _ r cs hr).elim, twig_ordered _,
      fun r cs hr => hUq r cs hr, hU, fun r cs hr => ?_, ?_, trivial⟩
    · have := (CompactTree.fork.inj hr).1
      rw [← this]; exact hqp
    · show CompactTree.orderedForest p _
      exact ⟨fun r cs hr => hVp r cs hr, hV, fun r cs hr => hWp r cs hr, hW, trivial⟩
  · rw [pack_TT]
    show CompactTree.orderedForest q _
    refine ⟨fun r cs hr => (twig_not_fork _ r cs hr).elim, twig_ordered _,
      fun r cs hr => hUq r cs hr, hU, fun r cs hr => ?_, ?_, trivial⟩
    · have := (CompactTree.fork.inj hr).1
      rw [← this]; exact hqp
    · show CompactTree.orderedForest p _
      exact ⟨fun r cs hr => hWp r cs hr, hW, fun r cs hr => hVp r cs hr, hV, trivial⟩

private def armBranchShape (x h : Name (JointName 1)) : CompactShape (Name (JointName 1)) :=
  .fork (.cons (.leaf (h ::ₘ 0)) (.cons (.leaf (x ::ₘ 0)) .nil))

private def armLeafShape (x h : Name (JointName 1)) : CompactShape (Name (JointName 1)) :=
  .leaf (x ::ₘ h ::ₘ 0)

private theorem realize_armBranchShape (x h : Name (JointName 1)) (r : ClockLevel) :
    CompactShape.realize (armBranchShape x h) (r, ((), ((), ()))) =
      CompactTree.branchAt r x (CompactTree.twig h) := rfl

private theorem realize_armLeafShape (x h : Name (JointName 1)) :
    CompactShape.realize (armLeafShape x h) () = .leaf (x ::ₘ h ::ₘ 0) := rfl

private theorem meas_branch_leaf (Ψ : CompactTree (Name (JointName 1)) → ℝ)
    (hΨ : SKSharp.Heat.Sites.Admissible Ψ) (p q : ClockLevel) (u : Choice)
    (SU : CompactShape (Name (JointName 1))) (cU : CompactShape.clocks SU) (x h y k : Name (JointName 1)) :
    Measurable (fun r : ClockLevel => Ψ (LongTwig.pack p q u (CompactShape.realize SU cU)
      (CompactTree.branchAt r x (CompactTree.twig h)) (.leaf (y ::ₘ k ::ₘ 0)))) := by
  obtain ⟨c, h', e, f⟩ := u
  cases c <;> cases h'
  · exact (hΨ.meas (.fork (.cons SU (.cons (.leaf (Sum.inl (side true) ::ₘ 0))
      (.cons (.fork (.cons (armBranchShape x h) (.cons (armLeafShape y k) .nil))) .nil))))).comp
      (f := fun r : ClockLevel => (q, (cU, ((), ((p, ((r, ((), ((), ()))), ((), ()))), ())))))
      (by fun_prop)
  · exact (hΨ.meas (.fork (.cons SU (.cons (.leaf (Sum.inl (side true) ::ₘ 0))
      (.cons (.fork (.cons (armLeafShape y k) (.cons (armBranchShape x h) .nil))) .nil))))).comp
      (f := fun r : ClockLevel => (q, (cU, ((), ((p, ((), ((r, ((), ((), ()))), ()))), ())))))
      (by fun_prop)
  · exact (hΨ.meas (.fork (.cons (.leaf (Sum.inl (side false) ::ₘ 0)) (.cons SU
      (.cons (.fork (.cons (armBranchShape x h) (.cons (armLeafShape y k) .nil))) .nil))))).comp
      (f := fun r : ClockLevel => (q, ((), (cU, ((p, ((r, ((), ((), ()))), ((), ()))), ())))))
      (by fun_prop)
  · exact (hΨ.meas (.fork (.cons (.leaf (Sum.inl (side false) ::ₘ 0)) (.cons SU
      (.cons (.fork (.cons (armLeafShape y k) (.cons (armBranchShape x h) .nil))) .nil))))).comp
      (f := fun r : ClockLevel => (q, ((), (cU, ((p, ((), ((r, ((), ((), ()))), ()))), ())))))
      (by fun_prop)

private theorem meas_leaf_branch (Ψ : CompactTree (Name (JointName 1)) → ℝ)
    (hΨ : SKSharp.Heat.Sites.Admissible Ψ) (p q : ClockLevel) (u : Choice)
    (SU : CompactShape (Name (JointName 1))) (cU : CompactShape.clocks SU) (x h y k : Name (JointName 1)) :
    Measurable (fun r : ClockLevel => Ψ (LongTwig.pack p q u (CompactShape.realize SU cU)
      (.leaf (x ::ₘ h ::ₘ 0)) (CompactTree.branchAt r y (CompactTree.twig k)))) := by
  obtain ⟨c, h', e, f⟩ := u
  cases c <;> cases h'
  · exact (hΨ.meas (.fork (.cons SU (.cons (.leaf (Sum.inl (side true) ::ₘ 0))
      (.cons (.fork (.cons (armLeafShape x h) (.cons (armBranchShape y k) .nil))) .nil))))).comp
      (f := fun r : ClockLevel => (q, (cU, ((), ((p, ((), ((r, ((), ((), ()))), ()))), ())))))
      (by fun_prop)
  · exact (hΨ.meas (.fork (.cons SU (.cons (.leaf (Sum.inl (side true) ::ₘ 0))
      (.cons (.fork (.cons (armBranchShape y k) (.cons (armLeafShape x h) .nil))) .nil))))).comp
      (f := fun r : ClockLevel => (q, (cU, ((), ((p, ((r, ((), ((), ()))), ((), ()))), ())))))
      (by fun_prop)
  · exact (hΨ.meas (.fork (.cons (.leaf (Sum.inl (side false) ::ₘ 0)) (.cons SU
      (.cons (.fork (.cons (armLeafShape x h) (.cons (armBranchShape y k) .nil))) .nil))))).comp
      (f := fun r : ClockLevel => (q, ((), (cU, ((p, ((), ((r, ((), ((), ()))), ()))), ())))))
      (by fun_prop)
  · exact (hΨ.meas (.fork (.cons (.leaf (Sum.inl (side false) ::ₘ 0)) (.cons SU
      (.cons (.fork (.cons (armBranchShape y k) (.cons (armLeafShape x h) .nil))) .nil))))).comp
      (f := fun r : ClockLevel => (q, ((), (cU, ((p, ((r, ((), ((), ()))), ((), ()))), ())))))
      (by fun_prop)

private theorem meas_branch_branch (Ψ : CompactTree (Name (JointName 1)) → ℝ)
    (hΨ : SKSharp.Heat.Sites.Admissible Ψ) (p q : ClockLevel) (u : Choice)
    (SU : CompactShape (Name (JointName 1))) (cU : CompactShape.clocks SU) (x h y k : Name (JointName 1)) :
    Measurable (fun z : ClockLevel × ClockLevel => Ψ (LongTwig.pack p q u (CompactShape.realize SU cU)
      (CompactTree.branchAt z.1 x (CompactTree.twig h)) (CompactTree.branchAt z.2 y (CompactTree.twig k)))) := by
  obtain ⟨c, h', e, f⟩ := u
  cases c <;> cases h'
  · exact (hΨ.meas (.fork (.cons SU (.cons (.leaf (Sum.inl (side true) ::ₘ 0))
      (.cons (.fork (.cons (armBranchShape x h) (.cons (armBranchShape y k) .nil))) .nil))))).comp
      (f := fun z : ClockLevel × ClockLevel => (q, (cU, ((), ((p, ((z.1, ((), ((), ()))), ((z.2, ((), ((), ()))), ()))), ())))))
      (by fun_prop)
  · exact (hΨ.meas (.fork (.cons SU (.cons (.leaf (Sum.inl (side true) ::ₘ 0))
      (.cons (.fork (.cons (armBranchShape y k) (.cons (armBranchShape x h) .nil))) .nil))))).comp
      (f := fun z : ClockLevel × ClockLevel => (q, (cU, ((), ((p, ((z.2, ((), ((), ()))), ((z.1, ((), ((), ()))), ()))), ())))))
      (by fun_prop)
  · exact (hΨ.meas (.fork (.cons (.leaf (Sum.inl (side false) ::ₘ 0)) (.cons SU
      (.cons (.fork (.cons (armBranchShape x h) (.cons (armBranchShape y k) .nil))) .nil))))).comp
      (f := fun z : ClockLevel × ClockLevel => (q, ((), (cU, ((p, ((z.1, ((), ((), ()))), ((z.2, ((), ((), ()))), ()))), ())))))
      (by fun_prop)
  · exact (hΨ.meas (.fork (.cons (.leaf (Sum.inl (side false) ::ₘ 0)) (.cons SU
      (.cons (.fork (.cons (armBranchShape y k) (.cons (armBranchShape x h) .nil))) .nil))))).comp
      (f := fun z : ClockLevel × ClockLevel => (q, ((), (cU, ((p, ((z.2, ((), ((), ()))), ((z.1, ((), ((), ()))), ()))), ())))))
      (by fun_prop)

private theorem speed_le (D : SKUpper.Trial) (hN : (1:ℝ) ≤ (D.N : ℝ))
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) : SKUpper.scalarSpeed D ≤ D.β ^ 2 := by
  unfold SKUpper.scalarSpeed SKUpper.fieldSpeed SKUpper.incidentVariance SKUpper.oldTime
  have ht : ((D.N : ℝ) - 1) / (D.N : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have e1 : D.β ^ 2 * (1 - D.ρ) * ((D.N : ℝ) - 1) / (D.N : ℝ) =
      D.β ^ 2 * (1 - D.ρ) * (((D.N : ℝ) - 1) / (D.N : ℝ)) := by ring
  have hb : 0 ≤ D.β ^ 2 * (1 - D.ρ) := mul_nonneg (sq_nonneg _) (by linarith [hρ.2])
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left ht hb]

private theorem pair_le (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (T : CompactTree X) (x y : X)
    (hO : T.orderedForks) (hd : T.labels.Nodup) (hxy : x ≠ y) (hx : x ∈ T.labels) (hy : y ∈ T.labels)
    (hS : ¬T.shareLeaf x y) (c e : ℝ) (hc : 0 ≤ c) (hbc : β ^ 2 ≤ c) (L : ClockLevel)
    (hL : T.sharedLevel x y = L) (hLe : (L : ℝ) ≤ e) :
    |SKSharp.Scalar.scalarSelected β μ (SKSharp.Scalar.keepPair x y) T| ≤ c * e := by
  have h1 := pair_bound β hβ μ T x y hO hd hxy hx hy hS
  rw [hL] at h1
  have hL0 : (0:ℝ) ≤ (L : ℝ) := L.property.1
  calc _ ≤ β ^ 2 * (L : ℝ) := h1
    _ ≤ c * (L : ℝ) := mul_le_mul_of_nonneg_right hbc hL0
    _ ≤ c * e := mul_le_mul_of_nonneg_left hLe hc

private theorem admissible_retime_selected (β : ℝ) (μ : Paper.ParisiMeasure)
    (K : Name (JointName 1) → Bool) (φ : ClockLevel → ClockLevel) (hφ : Measurable φ) :
    SKSharp.Heat.Sites.Admissible (fun T : CompactTree (Name (JointName 1)) =>
      SKSharp.Scalar.scalarSelected β μ K (T.retimeClocks φ)) := by
  refine ⟨fun S => ?_, ⟨1, zero_le_one, fun T => ?_⟩⟩
  · have hm := (SKSharp.Scalar.admissible_maskedScalarTree β μ 0 K 0).meas S
    have hpair : Measurable (fun c : CompactShape.clocks S => (((), c) : Unit × CompactShape.clocks S)) :=
      measurable_const.prodMk measurable_id
    have hmap : Measurable (fun c : CompactShape.clocks S => CompactShape.mapClocks φ S c) :=
      (SKSharp.Heat.measurable_mapClocks_family (Z := Unit) (fun _ => φ)
        (hφ.comp measurable_snd) S).comp hpair
    have hfun : (fun c : CompactShape.clocks S =>
        SKSharp.Scalar.scalarSelected β μ K ((CompactShape.realize S c).retimeClocks φ)) =
        (fun c : CompactShape.clocks S => SKSharp.Scalar.maskedScalarTree β μ 0 K
          (CompactShape.realize S (CompactShape.mapClocks φ S c)) 0) := by
      funext c
      rw [SKSharp.Heat.realize_mapClocks_retime]
      rfl
    rw [hfun]
    exact hm.comp hmap
  · exact SKSharp.Scalar.scalarSelected_bound β μ K (T.retimeClocks φ)

private theorem mem_active_inl (i j : ℕ) (o : JointName 1) :
    (Sum.inl o : Name (JointName 1)) ∈ (active ({i, j} : Finset ℕ)).val := by
  rw [Finset.mem_val]; exact active_original _ o

private theorem mem_active_mark (i j l : ℕ) (b : Bool) (h : l ∈ ({i, j} : Finset ℕ)) :
    (mark l b : Name (JointName 1)) ∈ (active ({i, j} : Finset ℕ)).val := by
  rw [Finset.mem_val, active_mark]; exact h

private theorem pointwise_bound (d : SKSharp.Long.Row) (t : ℝ) (_hD : SKSharp.Long.Exterior.Data d t)
    (f : SKSharp.Long.Exterior.Panel) (u : LongTwig.Choice) (z : SKUpper.Level × SKUpper.Level)
    (hG : SKSharp.Long.Exterior.Good d z) (U : CompactTree (Name (JointName 1)))
    (hL : SKSharp.Long.Exterior.Legal f u z.2 U)
    (V W : CompactTree (Name (JointName 1)))
    (hV : SKSharp.Long.Exterior.Arm z.1 (SKSharp.Long.Exterior.hName u) (SKSharp.Long.Exterior.xMate f u) V)
    (hW : SKSharp.Long.Exterior.Arm z.1 (SKSharp.Long.Exterior.kName u) (SKSharp.Long.Exterior.yMate f u) W) :
    |SKSharp.Heat.Sites.scalarFactor d.Q d.D.profile.val
        (SKSharp.Heat.Sites.pair SKSharp.Long.Exterior.a SKSharp.Long.Exterior.b) {f.i, f.j}
        (LongTwig.pack z.1 z.2 u U V W) -
      SKSharp.Scalar.scalarSelected (Real.sqrt (SKUpper.scalarSpeed d.D)) (SKUpper.imageProfile d.D)
        (SKSharp.Long.Exterior.mask f) ((LongTwig.pack z.1 z.2 u U V W).retimeClocks (SKUpper.varianceMap d.D))| ≤
      5 * (d.β ^ 2 * (d.K.far * d.v)) := by
  obtain ⟨⟨_, hqp, _⟩, hn1, hn2, -⟩ := hG
  obtain ⟨hUo, hUb, -, hUl⟩ := hL
  obtain ⟨hVl, hVo, hVp⟩ := arm_facts z.1 (SKSharp.Long.Exterior.hName u) (SKSharp.Long.Exterior.xMate f u) V hV
  obtain ⟨hWl, hWo, hWp⟩ := arm_facts z.1 (SKSharp.Long.Exterior.kName u) (SKSharp.Long.Exterior.yMate f u) W hW
  have hT := pack_ordered z.1 z.2 u U V W hUo hUb hqp hVo hVp hWo hWp
  have hfwd := ordered_forward_zero _ hT
  have hlab := labels_pack_eq f.i f.j f.ne z.1 z.2 u U V W hUl hVl hWl
  have hQlev : d.Q.levelClock = SKUpper.varianceMap d.D :=
    SKSharp.Heat.CompactRow.ofTrial_levelClock d.D d.hm d.ht d.hc
  have hQrate : d.Q.scalarRate = SKUpper.scalarSpeed d.D :=
    SKSharp.Heat.CompactRow.ofTrial_scalarRate d.D d.hm d.size d.ht d.hc
  have hQmono : StrictMono d.Q.levelClock := by
    rw [hQlev]; exact (SKSharp.Heat.CompactRow.trialVarianceClock_properties d.D d.hc).2.1
  have hβpos : 0 < Real.sqrt d.Q.scalarRate := Real.sqrt_pos.mpr d.Q.scalarRate_pos
  have hβ : Real.sqrt d.Q.scalarRate ≠ 0 := hβpos.ne'
  have hβsq : Real.sqrt d.Q.scalarRate ^ 2 = d.Q.scalarRate := Real.sq_sqrt d.Q.scalarRate_pos.le
  have hN1 : (1:ℝ) ≤ (d.D.N : ℝ) := by
    have hs := d.size
    have : 1 ≤ d.D.N := by omega
    exact_mod_cast this
  have hrate : d.Q.scalarRate ≤ d.β ^ 2 := by
    rw [hQrate]
    have := speed_le d.D hN1 d.ht
    rwa [d.hDB] at this
  have hbc : Real.sqrt d.Q.scalarRate ^ 2 ≤ d.β ^ 2 := by rw [hβsq]; exact hrate
  have hfar1 : ((d.Q.levelClock z.1 : ClockLevel) : ℝ) ≤ d.K.far * d.v := by
    rw [hQlev]; exact hn1.2
  have hfar2 : ((d.Q.levelClock z.2 : ClockLevel) : ℝ) ≤ d.K.far * d.v := by
    rw [hQlev]; exact hn2.2
  have hO' := retime_ordered d.Q.levelClock hQmono _ hT
  have hlab' : ((LongTwig.pack z.1 z.2 u U V W).retimeClocks d.Q.levelClock).labels =
      (active ({f.i, f.j} : Finset ℕ)).val := by
    rw [labels_retime_eq, hlab]
  have hd' : ((LongTwig.pack z.1 z.2 u U V W).retimeClocks d.Q.levelClock).labels.Nodup := by
    rw [hlab']; exact (active ({f.i, f.j} : Finset ℕ)).nodup
  have hmem : ∀ x, x ∈ (active ({f.i, f.j} : Finset ℕ)).val →
      x ∈ ((LongTwig.pack z.1 z.2 u U V W).retimeClocks d.Q.levelClock).labels :=
    fun x hx => by rw [hlab']; exact hx
  obtain ⟨hS1, hL1, hS2, hL2, hS3, hL3⟩ :=
    pack_pairs f.i f.j f.ne z.1 z.2 d.Q.levelClock u U V W hUl hVl hWl
  have hK1 := pair_le (Real.sqrt d.Q.scalarRate) hβ (d.D.profile.val.map d.Q.levelClock)
    ((LongTwig.pack z.1 z.2 u U V W).retimeClocks d.Q.levelClock)
    (Sum.inl SKSharp.Long.Exterior.a) (Sum.inl SKSharp.Long.Exterior.b) hO' hd'
    (by decide) (hmem _ (mem_active_inl _ _ _)) (hmem _ (mem_active_inl _ _ _)) hS1
    (d.β ^ 2) (d.K.far * d.v) (sq_nonneg _) hbc _ hL1 hfar1
  have hK2 := pair_le (Real.sqrt d.Q.scalarRate) hβ (d.D.profile.val.map d.Q.levelClock)
    ((LongTwig.pack z.1 z.2 u U V W).retimeClocks d.Q.levelClock)
    (mark f.i false) (mark f.i true) hO' hd'
    (mark_distinct f.i) (hmem _ (mem_active_mark _ _ _ _ (by simp)))
    (hmem _ (mem_active_mark _ _ _ _ (by simp))) hS2
    (d.β ^ 2) (d.K.far * d.v) (sq_nonneg _) hbc _ hL2 hfar2
  have hK3 := pair_le (Real.sqrt d.Q.scalarRate) hβ (d.D.profile.val.map d.Q.levelClock)
    ((LongTwig.pack z.1 z.2 u U V W).retimeClocks d.Q.levelClock)
    (mark f.j false) (mark f.j true) hO' hd'
    (mark_distinct f.j) (hmem _ (mem_active_mark _ _ _ _ (by simp)))
    (hmem _ (mem_active_mark _ _ _ _ (by simp))) hS3
    (d.β ^ 2) (d.K.far * d.v) (sq_nonneg _) hbc _ hL3 hfar2
  have eF : ∀ T : CompactTree (Name (JointName 1)),
      SKSharp.Scalar.scalarSelected (Real.sqrt (SKUpper.scalarSpeed d.D)) (SKUpper.imageProfile d.D)
        (SKSharp.Long.Exterior.mask f) (T.retimeClocks (SKUpper.varianceMap d.D)) =
      SKSharp.Scalar.scalarSelected (Real.sqrt d.Q.scalarRate) (d.D.profile.val.map d.Q.levelClock)
        (SKSharp.Heat.Sites.siteMask SKSharp.Long.Exterior.a SKSharp.Long.Exterior.b true ({f.i, f.j} : Finset ℕ))
        (T.retimeClocks d.Q.levelClock) := by
    intro T
    rw [hQrate, hQlev]
    rfl
  have hmask : SKSharp.Heat.Sites.siteMask SKSharp.Long.Exterior.a SKSharp.Long.Exterior.b true
      ({f.i, f.j} : Finset ℕ) =
      fun z => ((SKSharp.Scalar.keepPair (Sum.inl SKSharp.Long.Exterior.a) (Sum.inl SKSharp.Long.Exterior.b) z ||
        SKSharp.Scalar.keepPair (mark f.i false) (mark f.i true) z) ||
        SKSharp.Scalar.keepPair (mark f.j false) (mark f.j true) z) := by
    funext z
    simp [SKSharp.Heat.Sites.siteMask, SKSharp.Heat.Sites.siteMarkMask_pair, Bool.or_assoc]
  have hab : SKSharp.Long.Exterior.a ≠ SKSharp.Long.Exterior.b := by decide
  rw [eF, SKSharp.Heat.Sites.scalarFactor_two_selected d.Q d.D.profile.val
    SKSharp.Long.Exterior.a SKSharp.Long.Exterior.b hab f.i f.j f.ne _ hfwd hlab, hmask]
  exact three_diff _ _ _ _ _ _ _ hK1 hK2 hK3

private noncomputable def cInt (d : SKSharp.Long.Row) (f : SKSharp.Long.Exterior.Panel) (u : LongTwig.Choice)
    (z : SKUpper.Level × SKUpper.Level) (U V W : CompactTree (Name (JointName 1))) : ℝ :=
  SKSharp.Heat.Sites.scalarFactor d.Q d.D.profile.val
    (SKSharp.Heat.Sites.pair SKSharp.Long.Exterior.a SKSharp.Long.Exterior.b) {f.i, f.j}
    (LongTwig.pack z.1 z.2 u U V W)

private noncomputable def fInt (d : SKSharp.Long.Row) (f : SKSharp.Long.Exterior.Panel) (u : LongTwig.Choice)
    (z : SKUpper.Level × SKUpper.Level) (U V W : CompactTree (Name (JointName 1))) : ℝ :=
  SKSharp.Scalar.scalarSelected (Real.sqrt d.Q.scalarRate) (d.D.profile.val.map d.Q.levelClock)
    (SKSharp.Long.Exterior.mask f) ((LongTwig.pack z.1 z.2 u U V W).retimeClocks d.Q.levelClock)

private noncomputable def expC (d : SKSharp.Long.Row) (f : SKSharp.Long.Exterior.Panel) (u : LongTwig.Choice)
    (z : SKUpper.Level × SKUpper.Level) (U : CompactTree (Name (JointName 1))) : ℝ :=
  (cInt d f u z U (.leaf (SKSharp.Long.Exterior.xMate f u ::ₘ SKSharp.Long.Exterior.hName u ::ₘ 0))
      (.leaf (SKSharp.Long.Exterior.yMate f u ::ₘ SKSharp.Long.Exterior.kName u ::ₘ 0)) -
    ∫ r' in Set.Ioc z.1 1, cInt d f u z U
      (.leaf (SKSharp.Long.Exterior.xMate f u ::ₘ SKSharp.Long.Exterior.hName u ::ₘ 0))
      (CompactTree.branchAt r' (SKSharp.Long.Exterior.yMate f u) (CompactTree.twig (SKSharp.Long.Exterior.kName u)))
      ∂(SKUpper.freeMeasure d.D)) -
  ∫ r in Set.Ioc z.1 1, (cInt d f u z U
      (CompactTree.branchAt r (SKSharp.Long.Exterior.xMate f u) (CompactTree.twig (SKSharp.Long.Exterior.hName u)))
      (.leaf (SKSharp.Long.Exterior.yMate f u ::ₘ SKSharp.Long.Exterior.kName u ::ₘ 0)) -
    ∫ r' in Set.Ioc z.1 1, cInt d f u z U
      (CompactTree.branchAt r (SKSharp.Long.Exterior.xMate f u) (CompactTree.twig (SKSharp.Long.Exterior.hName u)))
      (CompactTree.branchAt r' (SKSharp.Long.Exterior.yMate f u) (CompactTree.twig (SKSharp.Long.Exterior.kName u)))
      ∂(SKUpper.freeMeasure d.D)) ∂(SKUpper.freeMeasure d.D)

private noncomputable def expF (d : SKSharp.Long.Row) (f : SKSharp.Long.Exterior.Panel) (u : LongTwig.Choice)
    (z : SKUpper.Level × SKUpper.Level) (U : CompactTree (Name (JointName 1))) : ℝ :=
  (fInt d f u z U (.leaf (SKSharp.Long.Exterior.xMate f u ::ₘ SKSharp.Long.Exterior.hName u ::ₘ 0))
      (.leaf (SKSharp.Long.Exterior.yMate f u ::ₘ SKSharp.Long.Exterior.kName u ::ₘ 0)) -
    ∫ r' in Set.Ioc z.1 1, fInt d f u z U
      (.leaf (SKSharp.Long.Exterior.xMate f u ::ₘ SKSharp.Long.Exterior.hName u ::ₘ 0))
      (CompactTree.branchAt r' (SKSharp.Long.Exterior.yMate f u) (CompactTree.twig (SKSharp.Long.Exterior.kName u)))
      ∂(SKUpper.freeMeasure d.D)) -
  ∫ r in Set.Ioc z.1 1, (fInt d f u z U
      (CompactTree.branchAt r (SKSharp.Long.Exterior.xMate f u) (CompactTree.twig (SKSharp.Long.Exterior.hName u)))
      (.leaf (SKSharp.Long.Exterior.yMate f u ::ₘ SKSharp.Long.Exterior.kName u ::ₘ 0)) -
    ∫ r' in Set.Ioc z.1 1, fInt d f u z U
      (CompactTree.branchAt r (SKSharp.Long.Exterior.xMate f u) (CompactTree.twig (SKSharp.Long.Exterior.hName u)))
      (CompactTree.branchAt r' (SKSharp.Long.Exterior.yMate f u) (CompactTree.twig (SKSharp.Long.Exterior.kName u)))
      ∂(SKUpper.freeMeasure d.D)) ∂(SKUpper.freeMeasure d.D)

public theorem ExteriorTwigDisconnected : SKSharp.Long.Exterior.TwigDisconnectedStatement := by
  unfold SKSharp.Long.Exterior.TwigDisconnectedStatement SKSharp.Long.Exterior.DisconnectedBound
  intro d t hD f u z hG U hL

  have hQlev : d.Q.levelClock = SKUpper.varianceMap d.D :=
    SKSharp.Heat.CompactRow.ofTrial_levelClock d.D d.hm d.ht d.hc
  have hQrate : d.Q.scalarRate = SKUpper.scalarSpeed d.D :=
    SKSharp.Heat.CompactRow.ofTrial_scalarRate d.D d.hm d.size d.ht d.hc
  have eF : ∀ T : CompactTree (Name (JointName 1)),
      SKSharp.Scalar.scalarSelected (Real.sqrt (SKUpper.scalarSpeed d.D)) (SKUpper.imageProfile d.D)
        (SKSharp.Long.Exterior.mask f) (T.retimeClocks (SKUpper.varianceMap d.D)) =
      SKSharp.Scalar.scalarSelected (Real.sqrt d.Q.scalarRate) (d.D.profile.val.map d.Q.levelClock)
        (SKSharp.Long.Exterior.mask f) (T.retimeClocks d.Q.levelClock) := by
    intro T
    rw [hQrate, hQlev]
    rfl

  have hΨc := SKSharp.Heat.Sites.scalar_admissible d.Q d.D.profile.val
    (SKSharp.Heat.Sites.pair SKSharp.Long.Exterior.a SKSharp.Long.Exterior.b)
    (fun w => by simp [SKSharp.Heat.Sites.pair, Paper.abs_spinSign]) {f.i, f.j}
  have hΨf := admissible_retime_selected (Real.sqrt d.Q.scalarRate) (d.D.profile.val.map d.Q.levelClock)
    (SKSharp.Long.Exterior.mask f) d.Q.levelClock d.Q.levelClock_continuous.measurable
  obtain ⟨Cc, hCc0, hCc⟩ := hΨc.bdd
  obtain ⟨Cf, hCf0, hCf⟩ := hΨf.bdd
  have hCc' : ∀ V W, ‖cInt d f u z U V W‖ ≤ Cc := fun V W => hCc (LongTwig.pack z.1 z.2 u U V W)
  have hCf' : ∀ V W, ‖fInt d f u z U V W‖ ≤ Cf := fun V W => hCf (LongTwig.pack z.1 z.2 u U V W)

  have : IsFiniteMeasure (SKUpper.freeMeasure d.D) := by unfold SKUpper.freeMeasure; infer_instance
  have hu : (SKUpper.freeMeasure d.D).real Set.univ ≤ 1 := by
    rw [measureReal_def]
    unfold SKUpper.freeMeasure
    rw [QuantitativeFollowup.parisiFreeMeasure_univ,
      ENNReal.toReal_ofReal (by linarith [d.D.floorRange.2])]
    linarith [d.D.floorRange.1]
  have hm : (SKUpper.freeMeasure d.D).real (Set.Ioc z.1 1) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans hu

  have hpt : ∀ V W : CompactTree (Name (JointName 1)),
      SKSharp.Long.Exterior.Arm z.1 (SKSharp.Long.Exterior.hName u) (SKSharp.Long.Exterior.xMate f u) V →
      SKSharp.Long.Exterior.Arm z.1 (SKSharp.Long.Exterior.kName u) (SKSharp.Long.Exterior.yMate f u) W →
      |cInt d f u z U V W - fInt d f u z U V W| ≤ 5 * (d.β ^ 2 * (d.K.far * d.v)) := by
    intro V W hV hW
    have := pointwise_bound d t hD f u z hG U hL V W hV hW
    rw [eF] at this
    exact this

  have hconn : SKSharp.Long.Exterior.connected d f u z U = expC d f u z U :=
    run_two (CompactWeights.ofFree d.D.s (SKUpper.freeMeasure d.D)) z.1 _ _ _ _
      (fun V W => cInt d f u z U V W)
  have hfull : SKSharp.Long.Exterior.full d f u z U = expF d f u z U := by
    unfold SKSharp.Long.Exterior.full SKSharp.Long.Exterior.innerRun
    simp only [eF]
    exact run_two (CompactWeights.ofFree d.D.s (SKUpper.freeMeasure d.D)) z.1 _ _ _ _
      (fun V W => fInt d f u z U V W)
  rw [hconn, hfull]

  have hc01 := meas_leaf_branch (fun T => SKSharp.Heat.Sites.scalarFactor d.Q d.D.profile.val
    (SKSharp.Heat.Sites.pair SKSharp.Long.Exterior.a SKSharp.Long.Exterior.b) {f.i, f.j} T)
    hΨc z.1 z.2 u (CompactShape.shapeOf U).1 (CompactShape.shapeOf U).2
    (SKSharp.Long.Exterior.xMate f u) (SKSharp.Long.Exterior.hName u)
    (SKSharp.Long.Exterior.yMate f u) (SKSharp.Long.Exterior.kName u)
  rw [CompactShape.realize_shapeOf] at hc01
  have hd01 := meas_leaf_branch (fun T => SKSharp.Scalar.scalarSelected (Real.sqrt d.Q.scalarRate)
    (d.D.profile.val.map d.Q.levelClock) (SKSharp.Long.Exterior.mask f) (T.retimeClocks d.Q.levelClock))
    hΨf z.1 z.2 u (CompactShape.shapeOf U).1 (CompactShape.shapeOf U).2
    (SKSharp.Long.Exterior.xMate f u) (SKSharp.Long.Exterior.hName u)
    (SKSharp.Long.Exterior.yMate f u) (SKSharp.Long.Exterior.kName u)
  rw [CompactShape.realize_shapeOf] at hd01
  have hc10 := meas_branch_leaf (fun T => SKSharp.Heat.Sites.scalarFactor d.Q d.D.profile.val
    (SKSharp.Heat.Sites.pair SKSharp.Long.Exterior.a SKSharp.Long.Exterior.b) {f.i, f.j} T)
    hΨc z.1 z.2 u (CompactShape.shapeOf U).1 (CompactShape.shapeOf U).2
    (SKSharp.Long.Exterior.xMate f u) (SKSharp.Long.Exterior.hName u)
    (SKSharp.Long.Exterior.yMate f u) (SKSharp.Long.Exterior.kName u)
  rw [CompactShape.realize_shapeOf] at hc10
  have hd10 := meas_branch_leaf (fun T => SKSharp.Scalar.scalarSelected (Real.sqrt d.Q.scalarRate)
    (d.D.profile.val.map d.Q.levelClock) (SKSharp.Long.Exterior.mask f) (T.retimeClocks d.Q.levelClock))
    hΨf z.1 z.2 u (CompactShape.shapeOf U).1 (CompactShape.shapeOf U).2
    (SKSharp.Long.Exterior.xMate f u) (SKSharp.Long.Exterior.hName u)
    (SKSharp.Long.Exterior.yMate f u) (SKSharp.Long.Exterior.kName u)
  rw [CompactShape.realize_shapeOf] at hd10
  have hc11 := meas_branch_branch (fun T => SKSharp.Heat.Sites.scalarFactor d.Q d.D.profile.val
    (SKSharp.Heat.Sites.pair SKSharp.Long.Exterior.a SKSharp.Long.Exterior.b) {f.i, f.j} T)
    hΨc z.1 z.2 u (CompactShape.shapeOf U).1 (CompactShape.shapeOf U).2
    (SKSharp.Long.Exterior.xMate f u) (SKSharp.Long.Exterior.hName u)
    (SKSharp.Long.Exterior.yMate f u) (SKSharp.Long.Exterior.kName u)
  rw [CompactShape.realize_shapeOf] at hc11
  have hd11 := meas_branch_branch (fun T => SKSharp.Scalar.scalarSelected (Real.sqrt d.Q.scalarRate)
    (d.D.profile.val.map d.Q.levelClock) (SKSharp.Long.Exterior.mask f) (T.retimeClocks d.Q.levelClock))
    hΨf z.1 z.2 u (CompactShape.shapeOf U).1 (CompactShape.shapeOf U).2
    (SKSharp.Long.Exterior.xMate f u) (SKSharp.Long.Exterior.hName u)
    (SKSharp.Long.Exterior.yMate f u) (SKSharp.Long.Exterior.kName u)
  rw [CompactShape.realize_shapeOf] at hd11

  have key := expand_bound (SKUpper.freeMeasure d.D) (Set.Ioc z.1 1) measurableSet_Ioc hm
    (cInt d f u z U (.leaf (SKSharp.Long.Exterior.xMate f u ::ₘ SKSharp.Long.Exterior.hName u ::ₘ 0))
      (.leaf (SKSharp.Long.Exterior.yMate f u ::ₘ SKSharp.Long.Exterior.kName u ::ₘ 0)))
    (fInt d f u z U (.leaf (SKSharp.Long.Exterior.xMate f u ::ₘ SKSharp.Long.Exterior.hName u ::ₘ 0))
      (.leaf (SKSharp.Long.Exterior.yMate f u ::ₘ SKSharp.Long.Exterior.kName u ::ₘ 0)))
    (5 * (d.β ^ 2 * (d.K.far * d.v))) (Cc + Cf + 1)
    (fun r' => cInt d f u z U (.leaf (SKSharp.Long.Exterior.xMate f u ::ₘ SKSharp.Long.Exterior.hName u ::ₘ 0))
      (CompactTree.branchAt r' (SKSharp.Long.Exterior.yMate f u) (CompactTree.twig (SKSharp.Long.Exterior.kName u))))
    (fun r' => fInt d f u z U (.leaf (SKSharp.Long.Exterior.xMate f u ::ₘ SKSharp.Long.Exterior.hName u ::ₘ 0))
      (CompactTree.branchAt r' (SKSharp.Long.Exterior.yMate f u) (CompactTree.twig (SKSharp.Long.Exterior.kName u))))
    (fun r => cInt d f u z U (CompactTree.branchAt r (SKSharp.Long.Exterior.xMate f u)
      (CompactTree.twig (SKSharp.Long.Exterior.hName u)))
      (.leaf (SKSharp.Long.Exterior.yMate f u ::ₘ SKSharp.Long.Exterior.kName u ::ₘ 0)))
    (fun r => fInt d f u z U (CompactTree.branchAt r (SKSharp.Long.Exterior.xMate f u)
      (CompactTree.twig (SKSharp.Long.Exterior.hName u)))
      (.leaf (SKSharp.Long.Exterior.yMate f u ::ₘ SKSharp.Long.Exterior.kName u ::ₘ 0)))
    (fun r r' => cInt d f u z U (CompactTree.branchAt r (SKSharp.Long.Exterior.xMate f u)
      (CompactTree.twig (SKSharp.Long.Exterior.hName u)))
      (CompactTree.branchAt r' (SKSharp.Long.Exterior.yMate f u) (CompactTree.twig (SKSharp.Long.Exterior.kName u))))
    (fun r r' => fInt d f u z U (CompactTree.branchAt r (SKSharp.Long.Exterior.xMate f u)
      (CompactTree.twig (SKSharp.Long.Exterior.hName u)))
      (CompactTree.branchAt r' (SKSharp.Long.Exterior.yMate f u) (CompactTree.twig (SKSharp.Long.Exterior.kName u))))
    hc01 hd01 hc10 hd10 hc11 hd11
    (fun x => (hCc' _ _).trans (by linarith))
    (fun x => (hCf' _ _).trans (by linarith))
    (fun x => (hCc' _ _).trans (by linarith))
    (fun x => (hCf' _ _).trans (by linarith))
    (fun x y => (hCc' _ _).trans (by linarith))
    (fun x y => (hCf' _ _).trans (by linarith))
    (hpt _ _ (Or.inl rfl) (Or.inl rfl))
    (fun x hx => hpt _ _ (Or.inl rfl) (Or.inr ⟨x, hx.1, rfl⟩))
    (fun x hx => hpt _ _ (Or.inr ⟨x, hx.1, rfl⟩) (Or.inl rfl))
    (fun x hx y hy => hpt _ _ (Or.inr ⟨x, hx.1, rfl⟩) (Or.inr ⟨y, hy.1, rfl⟩))
  have hB : (20 : ℝ) * d.β ^ 2 * d.K.far * d.v = 4 * (5 * (d.β ^ 2 * (d.K.far * d.v))) := by ring
  rw [hB]
  exact key

end SKSharp.Long.Proofs
