module
public import KSitesLinearTests
public import KCompactSupportTrim
public import KCompactSplitMeas

@[expose] public section

open MeasureTheory Set Multiset Paper FRSB SKSharp.Heat CompactTree
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

mutual
  theorem CompactTree.sharedLevel_eq_one_of_share (x y : X) (T : CompactTree X)
      (hd : T.labels.Nodup) (h : T.shareLeaf x y) : T.sharedLevel x y=1 := by
    cases T with
    | leaf A => rfl
    | fork q cs => exact CompactForest.sharedLevel_eq_one_of_share x y q cs hd h
  termination_by structural T

  theorem CompactForest.sharedLevel_eq_one_of_share (x y : X) (q : ClockLevel) (cs : CompactForest X)
      (hd : (forestLabels cs).Nodup) (h : shareLeafForest x y cs) :
      sharedLevelForest x y q cs=1 := by
    cases cs with
    | nil => exact False.elim h
    | cons T ts =>
      change (T.labels+forestLabels ts).Nodup at hd
      obtain ⟨hT,hTs,hdis⟩ := nodup_add.mp hd
      change T.shareLeaf x y ∨ shareLeafForest x y ts at h
      rcases h with h|h
      · have hs := SKSharp.Scalar.shareLeaf_mem_labels x y T h
        rw [sharedLevelForest,ite_eq_left hs]
        exact T.sharedLevel_eq_one_of_share x y hT h
      · have hs := SKSharp.Scalar.shareLeafForest_mem_labels x y ts h
        rw [sharedLevelForest,ite_eq_right (fun h => disjoint_left.mp hdis h.1 hs.1)]
        exact ts.sharedLevel_eq_one_of_share x y q hTs h
  termination_by structural cs
end

theorem CompactTree.run_static_add (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m A B : ℝ} (hw : w.Bounded b m) (hA : 0≤A)
    (hL : Measurable w.left) (hR : Measurable w.right) (a : ClockLevel) (xs : List X) (T : CompactTree X)
    (f g : CompactTree X → ℝ) (hf : TreeTestMeasurable (fun _ : Unit => f))
    (hg : TreeTestMeasurable (fun _ : Unit => g)) (hfB : ∀ U, ‖f U‖≤A) (hgB : ∀ U, ‖g U‖≤B) :
    T.run w a xs (fun U => f U+g U)=T.run w a xs f+T.run w a xs g := by
  have hN : TreeTestMeasurable (fun _ : Unit => fun U => -g U) := fun S => (hg S).neg
  have h := T.run_static_sub w (B := B) hw hA hL hR a xs f (fun U => -g U) hf hN hfB
    (fun U => by simpa only [norm_neg] using hgB U)
  have hgn : T.run w a xs (fun U => -g U)= -T.run w a xs g := by
    simpa only [neg_one_mul] using (CompactTree.run_mulConst w a xs T g (-1))
  simpa only [sub_neg_eq_add,hgn] using h

end
end SKSharp.Heat

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

mutual
  theorem selectTreeMarks_all (T : CompactTree X) : selectTreeMarks (fun _ => true) T=T := by
    cases T with
    | leaf A => simp [selectTreeMarks]
    | fork q cs => simp only [selectTreeMarks,selectForestMarks_all]
  termination_by structural T

  theorem selectForestMarks_all (cs : CompactForest X) : selectForestMarks (fun _ => true) cs=cs := by
    cases cs with
    | nil => rfl
    | cons T ts => simp only [selectForestMarks,selectTreeMarks_all,selectForestMarks_all]
  termination_by structural cs
end

theorem scalarSelected_four_eq_root (β : ℝ) (μ : Paper.ParisiMeasure) (o p x y : X)
    (T : CompactTree X) (hl : T.labels=y ::ₘ x ::ₘ o ::ₘ p ::ₘ 0) :
    scalarSelected β μ (fun z => keepPair o p z || keepPair x y z) T=scalarRootValue β μ T := by
  unfold scalarSelected maskedScalarTree scalarRootValue
  rw [selectTreeMarks_congr _ (fun _ => true) T,selectTreeMarks_all]
  intro z hz
  rw [hl] at hz
  simp only [mem_cons,notMem_zero,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl <;> simp [keepPair]

theorem scalarCovariance_four_eq_root_sub (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (o p x y : X) (hop : o≠p) (hxy : x≠y) (T : CompactTree X) (hT : T.orderedForks)
    (hd : T.labels.Nodup) (hl : T.labels=y ::ₘ x ::ₘ o ::ₘ p ::ₘ 0)
    (hsA : ¬T.shareLeaf o p) (hsB : ¬T.shareLeaf x y) :
    scalarCovariance β μ (keepPair o p) (keepPair x y) T =
      scalarRootValue β μ T-Gamma β μ (T.sharedLevel o p)*Gamma β μ (T.sharedLevel x y) := by
  have ho : o∈T.labels := by simp only [hl,mem_cons,notMem_zero,or_false]; exact Or.inr (.inr (.inl trivial))
  have hp : p∈T.labels := by simp only [hl,mem_cons,notMem_zero,or_false]; exact Or.inr (.inr (.inr trivial))
  have hx : x∈T.labels := by simp only [hl,mem_cons,notMem_zero,or_false]; exact Or.inr (.inl trivial)
  have hy : y∈T.labels := by rw [hl]; exact mem_cons_self _ _
  unfold scalarCovariance
  rw [scalarSelected_four_eq_root β μ o p x y T hl]
  unfold scalarSelected
  rw [maskedScalarTree_pair_gamma β hβ μ T hT hd hop ho hp hsA,
    maskedScalarTree_pair_gamma β hβ μ T hT hd hxy hx hy hsB]

theorem scalarPairTree_trimKeep_original (q : ClockLevel) (o p : X) :
    (scalarPairTree o p q).trimKeep (fun z => z=o ∨ z=p)=some (scalarPairTree o p q) := by
  simp [scalarPairTree,CompactTree.twig,CompactTree.trimKeep,CompactForest.trimKeep]

end
end SKSharp.Scalar
