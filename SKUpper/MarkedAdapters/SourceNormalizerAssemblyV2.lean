module
public import SKUpper.Statements.III.CompensatedSourceIndependentNormalizerV2
public import SKUpper.MarkedAdapters.SourceJetAssemblyV2
public import SKUpper.Marked.DyadicRowLimit

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace SKUpper.Marked
open FourPapersCommon QuantitativePaper QuantitativeFollowup

private theorem graftValue_eq_inserted {D : Trial} {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) :
    graftValue D ζ color (addressedGraft B) P =
      originalTestValue D ζ B.after.original (insertedTest B P (sourcePairTest D color (sourceDefect D))) := by
  unfold graftValue originalTestValue
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    unfold insertedTest sourcePairTest sourceDefect
      sourceRestOverlap sourceProbeFeature probeSite addressedGraft
    exact mul_assoc _ _ _

private def withinFamily {D : Trial} {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H)
    (f : AddressedAppend H → ℝ) : RankedSourceTests H.vertices k where
  oldPair := fun i j => if h : i ≠ j then f (A.oldPair i j h) else 0
  oldFresh := fun i b => f (A.oldFresh i b)
  separate := fun b c => f (A.separate b c)
  same := fun b => f (A.same b)
  branch := fun b w => f (A.branch b w)
  independent := fun _ => 0

private theorem sourceAxis_at_base (ζ : SourceParameters) (color : Fin 2) :
    sourceAxis ζ color (ζ color : ℝ) = ζ := by
  unfold sourceAxis sourceParameter
  rw [projIcc_of_mem _ (ζ color).property, Function.update_eq_self]

private theorem raw_eval_split {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) :
    rankedSourceEvaluation D H.skeleton (rankedSourceTests D A ζ color P) =
      rankedSourceEvaluation D H.skeleton
        (withinFamily A (fun B => graftValue D ζ color (addressedGraft B) P)) +
      (originalTestValue D ζ H.original P) *
        (D.s * ∫ w, graftValue D ζ color (pairGraft (A.independent w).original) (fun _ => 1)
          ∂freeRanks D.s) := by
  unfold rankedSourceEvaluation rankedSourceTests withinFamily
  simp only [integral_zero, mul_zero, add_zero]
  rw [integral_const_mul]
  ring

private theorem normalized_raw_response {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (ζ : SourceParameters) (color : Fin 2)
    (hraw : ∀ P : SourceTest D k,
      RankedSourceIntegrable D H.skeleton (rankedSourceTests D A ζ color P) ∧
      HasDerivWithinAt (fun x => originalTestValue D (sourceAxis ζ color x) H.original P)
        (incidentVariance D / 2 *
          rankedSourceEvaluation D H.skeleton (rankedSourceTests D A ζ color P))
        (Icc 0 1) (ζ color : ℝ))
    (hnorm : ∀ x ∈ Icc (0 : ℝ) 1,
      originalTestValue D (sourceAxis ζ color x) H.original (fun _ => 1) = 1)
    (P : SourceTest D k) :
    let F := fun Q : SourceTest D k =>
      withinFamily A (fun B => graftValue D ζ color (addressedGraft B) Q)
    RankedSourceIntegrable D H.skeleton (F P) ∧
    HasDerivWithinAt (fun x => originalTestValue D (sourceAxis ζ color x) H.original P)
      (incidentVariance D / 2 * (rankedSourceEvaluation D H.skeleton (F P) -
        originalTestValue D ζ H.original P *
          rankedSourceEvaluation D H.skeleton (F (fun _ => 1)))) (Icc 0 1) (ζ color : ℝ) := by
  dsimp only
  obtain ⟨hi, hd⟩ := hraw P
  obtain ⟨_, h1⟩ := hraw (fun _ => 1)
  refine ⟨⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, integrable_zero _ _ _⟩, ?_⟩
  have hx := (ζ color).property
  have hconst : HasDerivWithinAt
      (fun x => originalTestValue D (sourceAxis ζ color x) H.original (fun _ => 1))
      0 (Icc 0 1) (ζ color : ℝ) :=
    (hasDerivWithinAt_const _ _ (1 : ℝ)).congr_of_mem hnorm hx
  have hz := (h1.derivWithin (uniqueDiffOn_Icc_zero_one _ hx)).symm.trans
    (hconst.derivWithin (uniqueDiffOn_Icc_zero_one _ hx))
  have hbase := hnorm _ hx
  rw [sourceAxis_at_base] at hbase
  rw [raw_eval_split, hbase, one_mul] at hz
  rw [raw_eval_split] at hd
  refine hd.congr_deriv ?_
  let α := incidentVariance D / 2
  let M := originalTestValue D ζ H.original P
  let L := fun Q : SourceTest D k => rankedSourceEvaluation D H.skeleton
    (withinFamily A (fun B => graftValue D ζ color (addressedGraft B) Q))
  let c := D.s * ∫ w, graftValue D ζ color (pairGraft (A.independent w).original) (fun _ => 1)
    ∂freeRanks D.s
  change α * (L (fun _ => 1) + c) = 0 at hz
  change α * (L P + M * c) = α * (L P - M * L (fun _ => 1))
  calc
    _ = α * (L P - M * L (fun _ => 1)) + M * (α * (L (fun _ => 1) + c)) := by ring
    _ = _ := by rw [hz, mul_zero, add_zero]

private instance sourceFreeRanks_finite (s : ℝ) : IsFiniteMeasure (freeRanks s) where
  measure_univ_lt_top := by rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo]; finiteness

private instance sourceAddressRankMeasure_finite {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) :
    IsFiniteMeasure (addressRankMeasure D T) where
  measure_univ_lt_top := by
    unfold addressRankMeasure
    rw [Measure.finsetSum_apply]
    apply ENNReal.sum_lt_top.mpr
    intro i _
    rw [Measure.add_apply]
    apply ENNReal.add_lt_top.mpr
    refine ⟨?_, measure_lt_top _ _⟩
    rw [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.ofReal_lt_top

private def withinDomain {D : Trial} {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H) :
    Submodule ℝ (AddressedAppend H → ℝ) where
  carrier := {f | RankedSourceIntegrable D H.skeleton (withinFamily A f)}
  zero_mem' := by
    simp [RankedSourceIntegrable, withinFamily]
    exact integrable_zero _ _ _
  add_mem' := by
    intro f g hf hg
    obtain ⟨hf₁, hf₂, hf₃, hf₄, _⟩ := hf
    obtain ⟨hg₁, hg₂, hg₃, hg₄, _⟩ := hg
    refine ⟨fun i => (hf₁ i).add (hg₁ i), hf₂.add hg₂, ?_, ?_, integrable_zero _ _ _⟩
    · simpa only [withinFamily, Pi.add_apply, mul_add] using hf₃.fun_add hg₃
    · convert hf₄.add hg₄ using 1
      funext z
      simp only [withinFamily, Pi.add_apply]
      split <;> simp
  smul_mem' := by
    intro r f hf
    obtain ⟨hf₁, hf₂, hf₃, hf₄, _⟩ := hf
    refine ⟨fun i => (hf₁ i).const_mul r, hf₂.const_mul r, ?_, ?_, integrable_zero _ _ _⟩
    · simpa only [withinFamily, Pi.smul_apply, smul_eq_mul, mul_left_comm] using hf₃.const_mul r
    · convert hf₄.const_mul r using 1
      funext z
      simp only [withinFamily, Pi.smul_apply, smul_eq_mul]
      split <;> simp

private def withinEvaluationJoint {D : Trial} {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H)
    (f : AddressedAppend H → ℝ) : ℝ :=
  let ω := addressRankMeasure D H.skeleton
  let addr := choiceAddress D H.skeleton
  (∑ i : Fin k, ∑ j : Fin k, if h : i ≠ j then f (A.oldPair i j h) else 0) -
  2 * (∑ i : Fin k, ∫ a, f (A.oldFresh i a) ∂ω) +
  (∫ z, f (A.separate z.1 z.2) ∂(ω.prod ω)) +
  (∫ a, cdf D (addr a).2 * f (A.same a) ∂ω) +
  (∫ z, if (addr z.1).2 < freeQuantile D z.2 then f (A.branch z.1 z.2) else 0
    ∂(ω.prod (freeRanks D.s)))

private theorem withinEvaluation_eq_joint {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (f : withinDomain A) :
    rankedSourceEvaluation D H.skeleton (withinFamily A f) = withinEvaluationJoint A f := by
  obtain ⟨_, hsep, _, hbr, _⟩ := f.property
  change Integrable (fun z : AddressChoice H.vertices × AddressChoice H.vertices =>
    f.val (A.separate z.1 z.2)) _ at hsep
  change Integrable (fun z : AddressChoice H.vertices × ℝ =>
    if (choiceAddress D H.skeleton z.1).2 < freeQuantile D z.2 then
      f.val (A.branch z.1 z.2) else 0) _ at hbr
  rw [withinEvaluationJoint, integral_prod _ hsep, integral_prod _ hbr]
  unfold rankedSourceEvaluation withinFamily
  have hPair (i j : Fin k) :
      (if i = j then 0 else if h : i ≠ j then f.val (A.oldPair i j h) else 0) =
      (if h : i ≠ j then f.val (A.oldPair i j h) else 0) := by
    by_cases h : i = j <;> simp [h]
  simp only [integral_zero, mul_zero, add_zero, hPair]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun a => by
    let s := {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
    have hm : MeasurableSet s :=
      measurableSet_lt (measurable_const : Measurable fun _ : ℝ =>
        (choiceAddress D H.skeleton a).2) (parisiFreeQuantile_measurable D.profile.val D.s)
    change (∫ w in s, f.val (A.branch a w) ∂freeRanks D.s) =
      ∫ w, (if w ∈ s then f.val (A.branch a w) else 0) ∂freeRanks D.s
    rw [← integral_indicator hm]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by simp [Set.indicator]

private def withinEvaluation {D : Trial} {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H) :
    withinDomain A →ₗ[ℝ] ℝ where
  toFun f := withinEvaluationJoint A f
  map_add' f g := by
    obtain ⟨hf₁, hf₂, hf₃, hf₄, _⟩ := f.property
    obtain ⟨hg₁, hg₂, hg₃, hg₄, _⟩ := g.property
    have hPair (i j : Fin k) :
        (if h : i ≠ j then f.val (A.oldPair i j h) + g.val (A.oldPair i j h) else 0) =
        (if h : i ≠ j then f.val (A.oldPair i j h) else 0) +
          (if h : i ≠ j then g.val (A.oldPair i j h) else 0) := by
      by_cases h : i ≠ j <;> simp [h]
    have hBr (z : AddressChoice H.vertices × ℝ) :
        (if (choiceAddress D H.skeleton z.1).2 < freeQuantile D z.2 then
          f.val (A.branch z.1 z.2) + g.val (A.branch z.1 z.2) else 0) =
        (if (choiceAddress D H.skeleton z.1).2 < freeQuantile D z.2 then
          f.val (A.branch z.1 z.2) else 0) +
        (if (choiceAddress D H.skeleton z.1).2 < freeQuantile D z.2 then
          g.val (A.branch z.1 z.2) else 0) := by
      by_cases h : (choiceAddress D H.skeleton z.1).2 < freeQuantile D z.2 <;> simp [h]
    have hFresh (i : Fin k) := integral_add (hf₁ i) (hg₁ i)
    have hSep := integral_add hf₂ hg₂
    have hSame := integral_add hf₃ hg₃
    have hBranch := integral_add hf₄ hg₄
    dsimp only [withinFamily, Function.uncurry] at hFresh hSep hSame hBranch
    simp only [withinEvaluationJoint, Submodule.coe_add, Pi.add_apply, hPair,
      Finset.sum_add_distrib, hFresh, hSep, mul_add, hSame, hBr, hBranch]
    ring
  map_smul' r f := by
    have hPair (i j : Fin k) :
        (if h : i ≠ j then r * f.val (A.oldPair i j h) else 0) =
        r * (if h : i ≠ j then f.val (A.oldPair i j h) else 0) := by
      by_cases h : i ≠ j <;> simp [h]
    have hBr (z : AddressChoice H.vertices × ℝ) :
        (if (choiceAddress D H.skeleton z.1).2 < freeQuantile D z.2 then
          r * f.val (A.branch z.1 z.2) else 0) =
        r * (if (choiceAddress D H.skeleton z.1).2 < freeQuantile D z.2 then
          f.val (A.branch z.1 z.2) else 0) := by
      by_cases h : (choiceAddress D H.skeleton z.1).2 < freeQuantile D z.2 <;> simp [h]
    simp only [withinEvaluationJoint, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      hPair, ← Finset.mul_sum, hBr, mul_left_comm (cdf D _) r, integral_const_mul]
    ring

private def connectedPartitions (j : ℕ) : Finset (Finset (Finset (Fin j))) := by
  classical
  exact (Finset.univ : Finset (Fin j)).powerset.powerset.filter fun π =>
    ∅ ∉ π ∧ (∀ a ∈ π, ∀ b ∈ π, a ≠ b → Disjoint a b) ∧
      ∀ i : Fin j, ∃ a ∈ π, i ∈ a

private def partitionWeight {ι : Type} (π : Finset ι) : ℝ :=
  (-1 : ℝ) ^ (π.card - 1) * ((π.card - 1).factorial : ℝ)

private def connectedVariation {j : ℕ} (M : Finset (Fin j) → ℝ)
    (S : Finset (Fin j) → ℝ) : ℝ := by
  classical
  exact ∑ π ∈ connectedPartitions j, partitionWeight π *
    ∑ u ∈ π, (∏ v ∈ π.erase u, M v) * (S u - M u * S ∅)

private theorem normalized_connected_response {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (ζ : SourceParameters) (color : Fin 2)
    (hraw : ∀ P : SourceTest D k,
      RankedSourceIntegrable D H.skeleton (rankedSourceTests D A ζ color P) ∧
      HasDerivWithinAt (fun x => originalTestValue D (sourceAxis ζ color x) H.original P)
        (incidentVariance D / 2 *
          rankedSourceEvaluation D H.skeleton (rankedSourceTests D A ζ color P))
        (Icc 0 1) (ζ color : ℝ))
    (hnorm : ∀ x ∈ Icc (0 : ℝ) 1,
      originalTestValue D (sourceAxis ζ color x) H.original (fun _ => 1) = 1)
    {j : ℕ} (P : Fin j → SourceTest D k) :
    let test := fun (u : Finset (Fin j)) (σ : Fin k → SourceSpin D) => ∏ i ∈ u, P i σ
    let M := fun u => originalTestValue D ζ H.original (test u)
    let f := fun B : AddressedAppend H =>
      connectedVariation M (fun u => graftValue D ζ color (addressedGraft B) (test u))
    let F := withinFamily A f
    RankedSourceIntegrable D H.skeleton F ∧
    HasDerivWithinAt (fun x => sourceConnectedValue H (sourceAxis ζ color x) P)
      (incidentVariance D / 2 * rankedSourceEvaluation D H.skeleton F)
      (Icc 0 1) (ζ color : ℝ) := by
  classical
  intro test M f F
  let α := incidentVariance D / 2
  let x₀ : ℝ := ζ color
  let m := fun u x => originalTestValue D (sourceAxis ζ color x) H.original (test u)
  let Q : Finset (Fin j) → withinDomain A := fun u =>
    ⟨fun B => graftValue D ζ color (addressedGraft B) (test u),
      (normalized_raw_response A ζ color hraw hnorm (test u)).1⟩
  let L := withinEvaluation A
  let V : withinDomain A := ∑ π ∈ connectedPartitions j, partitionWeight π •
    ∑ u ∈ π, (∏ v ∈ π.erase u, M v) • (Q u - M u • Q ∅)
  have hV : V.val = f := by
    funext B
    simp [V, f, Q, connectedVariation, Finset.sum_apply]
  have hEval (u : withinDomain A) :
      rankedSourceEvaluation D H.skeleton (withinFamily A u.val) = L u :=
    withinEvaluation_eq_joint A u
  have hnormMom (u : Finset (Fin j)) :
      HasDerivWithinAt (m u) (α * (L (Q u) - M u * L (Q ∅))) (Icc 0 1) x₀ := by
    have hd := (normalized_raw_response A ζ color hraw hnorm (test u)).2
    change HasDerivWithinAt (m u) (α *
      (rankedSourceEvaluation D H.skeleton (withinFamily A (Q u).val) -
        M u * rankedSourceEvaluation D H.skeleton (withinFamily A (Q ∅).val))) _ _ at hd
    rwa [hEval, hEval] at hd
  have hM (u : Finset (Fin j)) : m u x₀ = M u := by
    dsimp only [m, x₀, M]
    rw [sourceAxis_at_base]
  have hd := HasDerivWithinAt.sum (u := connectedPartitions j) (fun π _ =>
    (HasDerivWithinAt.fun_finsetProd (u := π) (fun u _ => hnormMom u)).const_mul (partitionWeight π))
  have hdeval :
      (∑ π ∈ connectedPartitions j, partitionWeight π *
        ∑ u ∈ π, (∏ v ∈ π.erase u, m v x₀) • (α * (L (Q u) - M u * L (Q ∅)))) = α * L V := by
    simp only [hM, V, map_sum, map_smul, map_sub, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    apply Finset.sum_congr rfl
    intro u _
    ring
  have hdi : HasDerivWithinAt (fun x => sourceConnectedValue H (sourceAxis ζ color x) P)
      (α * L V) (Icc 0 1) x₀ := by
    rw [← hdeval]
    refine hd.congr_of_mem (fun x _ => ?_) (ζ color).property
    rw [Finset.sum_apply]
    rfl
  rw [← hEval V, hV] at hdi
  refine ⟨?_, hdi⟩
  change RankedSourceIntegrable D H.skeleton (withinFamily A f)
  rw [← hV]
  exact V.property

private def attachPartition {ι : Type} [DecidableEq ι] {s : Finset ι} {e : ι}
    (he : e ∉ s) (P : Finpartition s)
    (b : {b // b ∈ insert (∅ : Finset ι) P.parts}) : Finpartition (insert e s) := by
  let Q := insert (insert e b.val) (P.parts.erase b.val)
  have hb : b.val = ∅ ∨ b.val ∈ P.parts := Finset.mem_insert.mp b.property
  have hbs : b.val ⊆ s := hb.elim (fun h => by rw [h]; exact Finset.empty_subset _) P.subset
  have hbmem (x : ι) (hx : x ∈ b.val) : b.val ∈ P.parts :=
    hb.resolve_left (fun h => by simp [h] at hx)
  have hm (u : Finset ι) : u ∈ Q ↔ u = insert e b.val ∨ u ≠ b.val ∧ u ∈ P.parts := by
    simp [Q]
  refine Finpartition.ofExistsUnique Q ?_ ?_ ?_
  · intro u hu x hx
    rcases (hm _).mp hu with rfl | ⟨_, hu⟩
    · exact Finset.insert_subset_insert e hbs hx
    · exact Finset.mem_insert_of_mem (P.subset hu hx)
  · intro x hx
    rcases Finset.mem_insert.mp hx with h | hx
    · subst x
      refine ⟨insert e b.val, ⟨(hm _).2 (Or.inl rfl), Finset.mem_insert_self _ _⟩, ?_⟩
      rintro u ⟨hu, hu'⟩
      exact ((hm _).mp hu).elim id fun h => (he (P.subset h.2 hu')).elim
    · obtain ⟨u, hu, huniq⟩ := P.existsUnique_mem hx
      by_cases hub : u = b.val
      · subst u
        refine ⟨insert e b.val, ⟨(hm _).2 (Or.inl rfl), Finset.mem_insert_of_mem hu.2⟩, ?_⟩
        rintro v ⟨hv, hv'⟩
        exact ((hm _).mp hv).elim id fun h => (h.1 (huniq v ⟨h.2, hv'⟩)).elim
      · refine ⟨u, ⟨(hm _).2 (Or.inr ⟨hub, hu.1⟩), hu.2⟩, ?_⟩
        rintro v ⟨hv, hv'⟩
        rcases (hm _).mp hv with rfl | ⟨_, hv⟩
        · have hx' := (Finset.mem_insert.mp hv').resolve_left (fun h => he (h ▸ hx))
          exact (hub (huniq b.val ⟨hbmem _ hx', hx'⟩).symm).elim
        · exact huniq _ ⟨hv, hv'⟩
  · rintro h
    rcases (hm _).mp h with heq | ⟨_, hp⟩
    · exact Finset.notMem_empty e (heq ▸ Finset.mem_insert_self _ _)
    · exact P.empty_notMem_parts hp

private theorem attachPartition_parts {ι : Type} [DecidableEq ι] {s : Finset ι} {e : ι}
    (he : e ∉ s) (P : Finpartition s) (b : {b // b ∈ insert (∅ : Finset ι) P.parts}) :
    (attachPartition he P b).parts = insert (insert e b.val) (P.parts.erase b.val) := rfl

private theorem attachPartition_part {ι : Type} [DecidableEq ι] {s : Finset ι} {e : ι}
    (he : e ∉ s) (P : Finpartition s) (b : {b // b ∈ insert (∅ : Finset ι) P.parts}) :
    (attachPartition he P b).part e = insert e b.val := by
  apply Finpartition.part_eq_of_mem
  · simp [attachPartition_parts]
  · simp

private theorem restrictPartition_mem {ι : Type} [DecidableEq ι] {s t : Finset ι}
    (hst : s ⊆ t) (Q : Finpartition t) (u : Finset ι) :
    u ∈ (Q.restrict hst).parts ↔ u ≠ ∅ ∧ ∃ v ∈ Q.parts, v ∩ s = u := by
  simp only [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image]
  rfl

private theorem attachPartition_restrict {ι : Type} [DecidableEq ι] {s : Finset ι} {e : ι}
    (he : e ∉ s) (P : Finpartition s) (b : {b // b ∈ insert (∅ : Finset ι) P.parts}) :
    (attachPartition he P b).restrict (Finset.subset_insert _ _) = P := by
  have hb : b.val = ∅ ∨ b.val ∈ P.parts := Finset.mem_insert.mp b.property
  have hbs : b.val ⊆ s := hb.elim (fun h => by rw [h]; exact Finset.empty_subset _) P.subset
  have hbinter : insert e b.val ∩ s = b.val := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hs⟩
      · exact (he hs).elim
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, hbs hx⟩
  ext u
  rw [restrictPartition_mem, attachPartition_parts]
  constructor
  · rintro ⟨hu, v, hv, rfl⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rw [hbinter] at hu ⊢
      exact hb.resolve_left hu
    · have hv' := Finset.mem_of_mem_erase hv
      rwa [Finset.inter_eq_left.mpr (P.subset hv')]
  · intro hu
    refine ⟨P.ne_empty hu, ?_⟩
    by_cases h : u = b.val
    · exact ⟨insert e b.val, Finset.mem_insert_self _ _, hbinter.trans h.symm⟩
    · exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hu⟩),
        Finset.inter_eq_left.mpr (P.subset hu)⟩

private theorem attachPartition_surjective {ι : Type} [DecidableEq ι] {s : Finset ι} {e : ι}
    (he : e ∉ s) : Function.Surjective
    (fun p : Σ P : Finpartition s, {b // b ∈ insert (∅ : Finset ι) P.parts} =>
      attachPartition he p.1 p.2) := by
  intro Q
  let P := Q.restrict (Finset.subset_insert e s)
  let u := Q.part e
  let b := u ∩ s
  have hu : u ∈ Q.parts := Q.part_mem.mpr (Finset.mem_insert_self _ _)
  have heu : e ∈ u := Q.mem_part (Finset.mem_insert_self _ _)
  have hP (v : Finset ι) := restrictPartition_mem (Finset.subset_insert e s) Q v
  have hb : b ∈ insert (∅ : Finset ι) P.parts := by
    by_cases h : b = ∅
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert_of_mem ((hP _).mpr ⟨h, u, hu, rfl⟩)
  refine ⟨⟨P, ⟨b, hb⟩⟩, ?_⟩
  have hu_eq : insert e b = u := by
    ext x
    simp only [b, Finset.mem_insert, Finset.mem_inter]
    constructor
    · rintro (rfl | h)
      · exact heu
      · exact h.1
    · intro hx
      exact ((Finset.mem_insert.mp (Q.subset hu hx))).imp_right fun h => ⟨hx, h⟩
  have hOld (v : Finset ι) (hv : v ∈ Q.parts) (hne : v ≠ u) : v ⊆ s := by
    intro x hx
    exact (Finset.mem_insert.mp (Q.subset hv hx)).resolve_left
      (fun h => hne (Q.part_eq_of_mem hv (h ▸ hx)).symm)
  have hbne (v : Finset ι) (hv : v ∈ Q.parts) (hne : v ≠ u) : v ≠ b := by
    rintro rfl
    obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hv
    exact hne (Q.eq_of_mem_parts hv hu hx (Finset.mem_inter.mp hx).1)
  ext v
  rw [attachPartition_parts, hu_eq]
  constructor
  · intro hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hu
    · obtain ⟨hvb, hvP⟩ := Finset.mem_erase.mp hv
      obtain ⟨_, w, hw, hwv⟩ := (hP _).mp hvP
      have hwu : w ≠ u := fun h => hvb (hwv.symm.trans (congrArg (· ∩ s) h))
      rw [Finset.inter_eq_left.mpr (hOld _ hw hwu)] at hwv
      exact hwv ▸ hw
  · intro hv
    by_cases h : v = u
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hbne _ hv h, (hP _).mpr ⟨Q.ne_empty hv, v, hv, Finset.inter_eq_left.mpr (hOld _ hv h)⟩⟩)

private theorem attachPartition_bijective {ι : Type} [DecidableEq ι] {s : Finset ι} {e : ι}
    (he : e ∉ s) : Function.Bijective
    (fun p : Σ P : Finpartition s, {b // b ∈ insert (∅ : Finset ι) P.parts} =>
      attachPartition he p.1 p.2) := by
  refine ⟨?_, attachPartition_surjective he⟩
  rintro ⟨P,b⟩ ⟨Q,c⟩ h
  change attachPartition he P b = attachPartition he Q c at h
  have hPQ := congrArg (Finpartition.restrict · (Finset.subset_insert e s)) h
  simp only [attachPartition_restrict] at hPQ
  subst Q
  congr 1
  apply Subtype.ext
  have hbc := congrArg (Finpartition.part · e) h
  simp only [attachPartition_part] at hbc
  have hsubset (u : {b // b ∈ insert (∅ : Finset ι) P.parts}) : u.val ⊆ s :=
    (Finset.mem_insert.mp u.property).elim (fun h => by rw [h]; exact Finset.empty_subset _) P.subset
  have hh := congrArg (· ∩ s) hbc
  simpa only [Finset.insert_inter_of_notMem he, Finset.inter_eq_left.mpr (hsubset b),
    Finset.inter_eq_left.mpr (hsubset c)] using hh

private theorem partitionWeight_step {ι : Type} [DecidableEq ι] {P : Finset ι} {b : ι}
    (hP : P.Nonempty) (hb : b ∉ P) :
    partitionWeight (insert b P) = -(P.card : ℝ) * partitionWeight P := by
  have h : P.card = (P.card - 1) + 1 := by have := Finset.card_pos.mpr hP; omega
  unfold partitionWeight
  rw [Finset.card_insert_of_notMem hb, Nat.add_sub_cancel, h, pow_succ, Nat.factorial_succ]
  push_cast
  ring

private theorem partition_extension_sum {ι : Type} [DecidableEq ι] {s : Finset ι} {e : ι}
    (hs : s.Nonempty) (he : e ∉ s) (M S J : Finset ι → ℝ)
    (hOld : ∀ u ⊆ s, J u = M u) (hNew : ∀ u ⊆ s, J (insert e u) = S u) :
    (∑ Q : Finpartition (insert e s), partitionWeight Q.parts * ∏ u ∈ Q.parts, J u) =
      ∑ P : Finpartition s, partitionWeight P.parts *
        ∑ b ∈ P.parts, (∏ u ∈ P.parts.erase b, M u) * (S b - M b * S ∅) := by
  classical
  let T := fun P : Finpartition s => insert (∅ : Finset ι) P.parts
  let E := fun x : Σ P : Finpartition s, (T P : Type) => attachPartition he x.1 x.2
  let v := fun Q : Finpartition (insert e s) => partitionWeight Q.parts * ∏ u ∈ Q.parts, J u
  have hE := Fintype.sum_bijective E (attachPartition_bijective he) (fun x => v (E x)) v
    (fun _ => rfl)
  change (∑ Q, v Q) = _
  rw [← hE, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro P _
  let G := fun b : Finset ι =>
    partitionWeight (insert (insert e b) (P.parts.erase b)) *
      ∏ u ∈ insert (insert e b) (P.parts.erase b), J u
  change (∑ b : T P, G b.val) = _
  rw [Finset.sum_coe_sort, Finset.sum_insert P.empty_notMem_parts]
  have he' (b : Finset ι) : insert e b ∉ P.parts.erase b :=
    fun h => he (P.subset (Finset.mem_of_mem_erase h) (Finset.mem_insert_self _ _))
  have hJ (b : Finset ι) (hb : b ⊆ s) :
      (∏ u ∈ insert (insert e b) (P.parts.erase b), J u) =
        S b * ∏ u ∈ P.parts.erase b, M u := by
    rw [Finset.prod_insert (he' b), hNew b hb]
    congr 1
    exact Finset.prod_congr rfl fun u hu => hOld u (P.subset (Finset.mem_of_mem_erase hu))
  have hG (b : Finset ι) (hb : b ∈ P.parts) :
      G b = partitionWeight P.parts * ((∏ u ∈ P.parts.erase b, M u) * S b) := by
    dsimp only [G]
    rw [hJ b (P.subset hb)]
    unfold partitionWeight
    rw [Finset.card_insert_of_notMem (he' _), Finset.card_erase_add_one hb]
    ring
  have hzero : G ∅ = -(P.parts.card : ℝ) * partitionWeight P.parts *
      (S ∅ * ∏ u ∈ P.parts, M u) := by
    dsimp only [G]
    rw [hJ ∅ (Finset.empty_subset _), Finset.erase_eq_of_notMem P.empty_notMem_parts]
    apply congrArg (· * _)
    refine partitionWeight_step (P.parts_nonempty hs.ne_empty) ?_
    exact fun h => he (P.subset h (Finset.mem_insert_self _ _))
  rw [hzero, Finset.sum_congr rfl hG, ← Finset.mul_sum]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hprod (b : Finset ι) (hb : b ∈ P.parts) :
      (∏ u ∈ P.parts.erase b, M u) * (M b * S ∅) = (∏ u ∈ P.parts, M u) * S ∅ := by
    rw [← mul_assoc, Finset.prod_erase_mul _ _ hb]
  rw [Finset.sum_congr rfl hprod, Finset.sum_const, nsmul_eq_mul]
  ring

private def mapPartition {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {s : Finset ι}
    (e : ι ↪ κ) (P : Finpartition s) : Finpartition (s.map e) := by
  let f : Finset ι ↪ Finset κ := ⟨Finset.map e, Finset.map_injective e⟩
  refine Finpartition.ofExistsUnique (P.parts.map f) ?_ ?_ ?_
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu
    exact Finset.map_subset_map.mpr (P.subset hv)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨u, ⟨hu, hyu⟩, hunique⟩ := P.existsUnique_mem hy
    refine ⟨u.map e, ⟨Finset.mem_map.mpr ⟨u, hu, rfl⟩, Finset.mem_map_of_mem e hyu⟩, ?_⟩
    rintro v ⟨hv, hyv⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    exact congrArg f (hunique w ⟨hw, Finset.mem_map.mp hyv |>.elim fun z hz =>
      (e.injective hz.2) ▸ hz.1⟩)
  · intro h
    obtain ⟨v, hv, hv'⟩ := Finset.mem_map.mp h
    exact P.ne_empty hv (Finset.map_eq_empty.mp hv')

private theorem mapPartition_parts {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {s : Finset ι}
    (e : ι ↪ κ) (P : Finpartition s) :
    (mapPartition e P).parts = P.parts.map ⟨Finset.map e, Finset.map_injective e⟩ := rfl

private theorem mapPartition_bijective {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {s : Finset ι}
    (e : ι ↪ κ) : Function.Bijective (mapPartition (s := s) e) := by
  classical
  refine ⟨?_, ?_⟩
  · intro P Q h
    have hh := congrArg Finpartition.parts h
    simp only [mapPartition_parts] at hh
    exact Finpartition.ext ((Finset.map_injective _) hh)
  · intro Q
    let pull := fun u : Finset κ => u.preimage e e.injective.injOn
    have hmap (u : Finset κ) (hu : u ∈ Q.parts) : (pull u).map e = u := by
      obtain ⟨v, _, rfl⟩ := Finset.subset_map_iff.mp (Q.subset hu)
      simp only [pull, Finset.preimage_map]
    let P : Finpartition s := Finpartition.ofExistsUnique (Q.parts.image pull)
      (by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
        exact Finset.preimage_subset (Q.subset hv))
      (by
        intro x hx
        obtain ⟨u, ⟨hu, hxu⟩, hunique⟩ := Q.existsUnique_mem (Finset.mem_map_of_mem e hx)
        refine ⟨pull u, ⟨Finset.mem_image_of_mem _ hu, Finset.mem_preimage.mpr hxu⟩, ?_⟩
        rintro v ⟨hv, hxv⟩
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
        exact congrArg pull (hunique w ⟨hw, Finset.mem_preimage.mp hxv⟩))
      (by
        intro h
        obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h
        apply Q.ne_empty hu
        rw [← hmap u hu, he, Finset.map_empty])
    refine ⟨P, ?_⟩
    ext u
    rw [mapPartition_parts]
    change u ∈ (Q.parts.image pull).map ⟨Finset.map e, Finset.map_injective e⟩ ↔ u ∈ Q.parts
    constructor
    · intro h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp h
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      simpa only [Function.Embedding.coeFn_mk, hmap w hw] using hw
    · intro h
      exact Finset.mem_map.mpr ⟨pull u, Finset.mem_image_of_mem _ h, hmap u h⟩

private theorem sum_connectedPartitions {j : ℕ} (F : Finset (Finset (Fin j)) → ℝ) :
    (∑ p ∈ connectedPartitions j, F p) =
      ∑ P : Finpartition (Finset.univ : Finset (Fin j)), F P.parts := by
  classical
  have hm (p : Finset (Finset (Fin j))) :
      p ∈ connectedPartitions j ↔
        ∅ ∉ p ∧ (∀ a ∈ p, ∀ b ∈ p, a ≠ b → Disjoint a b) ∧
          ∀ i : Fin j, ∃ a ∈ p, i ∈ a := by
    simp [connectedPartitions, Finset.powerset_univ]
  symm
  apply Finset.sum_bij (fun P _ => P.parts)
  · intro P _
    exact (hm _).mpr ⟨P.empty_notMem_parts, fun a ha b hb h =>
      P.disjoint ha hb h, fun i => P.exists_mem (Finset.mem_univ i)⟩
  · intro P _ Q _ h
    exact Finpartition.ext h
  · intro p hp
    obtain ⟨h₁, h₂, h₃⟩ := (hm _).mp hp
    let P : Finpartition (Finset.univ : Finset (Fin j)) :=
      ⟨p, Finset.supIndep_iff_pairwiseDisjoint.mpr fun a ha b hb hab => h₂ a ha b hb hab,
        by
          ext i
          simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true]
          exact h₃ i,
        h₁⟩
    exact ⟨P, Finset.mem_univ _, rfl⟩
  · intro P _
    rfl

private theorem connectedVariation_insert {j : ℕ} (hj : 0 < j)
    (M S : Finset (Fin j) → ℝ) (J : Finset (Fin (j+1)) → ℝ)
    (hJ₀ : ∀ b, J (b.map Fin.castSuccEmb) = M b)
    (hJ₁ : ∀ b, J (insert (Fin.last j) (b.map Fin.castSuccEmb)) = S b) :
    connectedVariation M S =
      ∑ p ∈ connectedPartitions (j+1), partitionWeight p * ∏ b ∈ p, J b := by
  classical
  let e : Fin j ↪ Fin (j+1) := Fin.castSuccEmb
  let t := (Finset.univ : Finset (Fin j)).map e
  let z := Fin.last j
  have hz : z ∉ t := by
    intro hz
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hz
    exact Fin.castSucc_ne_last i hi
  have ht : t.Nonempty := ⟨e ⟨0, hj⟩, Finset.mem_map_of_mem e (Finset.mem_univ _)⟩
  have hu : insert z t = Finset.univ := by
    ext i
    simp only [Finset.mem_univ, iff_true]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨a, rfl⟩ | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem e (Finset.mem_univ a))
    · exact Finset.mem_insert_self _ _
  let pull := fun u : Finset (Fin (j+1)) => u.preimage e e.injective.injOn
  let M' := M ∘ pull
  let S' := S ∘ pull
  have h₀ (u : Finset (Fin (j+1))) (h : u ⊆ t) : J u = M' u := by
    obtain ⟨b, _, rfl⟩ := Finset.subset_map_iff.mp h
    simpa only [M', Function.comp_apply, pull, Finset.preimage_map] using hJ₀ b
  have h₁ (u : Finset (Fin (j+1))) (h : u ⊆ t) : J (insert z u) = S' u := by
    obtain ⟨b, _, rfl⟩ := Finset.subset_map_iff.mp h
    simpa only [S', Function.comp_apply, pull, Finset.preimage_map] using hJ₁ b
  unfold connectedVariation
  rw [sum_connectedPartitions, sum_connectedPartitions]
  symm
  rw [← hu, partition_extension_sum ht hz M' S' J h₀ h₁]
  symm
  apply Fintype.sum_bijective (mapPartition (s := (Finset.univ : Finset (Fin j))) e)
    (mapPartition_bijective e)
  intro P
  let emb : Finset (Fin j) ↪ Finset (Fin (j+1)) := ⟨Finset.map e, Finset.map_injective e⟩
  have hparts : (mapPartition e P).parts = P.parts.map emb := mapPartition_parts e P
  have hpull (u : Finset (Fin j)) : pull (emb u) = u := Finset.preimage_map e u
  have hempty : pull ∅ = ∅ := Finset.preimage_empty
  rw [hparts]
  simp only [partitionWeight, Finset.card_map, Finset.sum_map, ← Finset.map_erase, Finset.prod_map,
    M', S', Function.comp_apply, hpull, hempty]

private theorem connected_insert_eq_variation {D : Trial} {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (ζ : SourceParameters) (color : Fin 2)
    (hmarginal : ∀ Q : SourceTest D k,
      originalTestValue D ζ B.after.original (fun σ => Q (σ ∘ B.keep.spin)) =
        originalTestValue D ζ H.original Q)
    {j : ℕ} (hj : 0 < j) (P : Fin j → SourceTest D k) :
    let test := fun (u : Finset (Fin j)) (σ : Fin k → SourceSpin D) => ∏ i ∈ u, P i σ
    sourceConnectedValue B.after ζ
      (Fin.lastCases (insertedTest B (fun _ => 1) (sourcePairTest D color (sourceDefect D)))
        (fun i σ => P i (σ ∘ B.keep.spin))) =
      connectedVariation (fun u => originalTestValue D ζ H.original (test u))
        (fun u => graftValue D ζ color (addressedGraft B) (test u)) := by
  classical
  intro test
  symm
  unfold sourceConnectedValue
  apply connectedVariation_insert hj
  · intro b
    simp only [Finset.prod_map, Fin.coe_castSuccEmb, Fin.lastCases_castSucc]
    exact hmarginal (test b)
  · intro b
    have hn : Fin.last j ∉ b.map Fin.castSuccEmb := by
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
      exact Fin.castSucc_ne_last i hi
    simp only [Finset.prod_insert hn, Finset.prod_map, Fin.coe_castSuccEmb,
      Fin.lastCases_last, Fin.lastCases_castSucc]
    rw [graftValue_eq_inserted]
    apply congrArg (originalTestValue D ζ B.after.original)
    funext σ
    simp only [insertedTest, one_mul, test]
    exact mul_comm _ _

private theorem connected_response_from_raw_and_marginals {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (ζ : SourceParameters) (color : Fin 2)
    (hraw : ∀ P : SourceTest D k,
      RankedSourceIntegrable D H.skeleton (rankedSourceTests D A ζ color P) ∧
      HasDerivWithinAt (fun x => originalTestValue D (sourceAxis ζ color x) H.original P)
        (incidentVariance D / 2 *
          rankedSourceEvaluation D H.skeleton (rankedSourceTests D A ζ color P))
        (Icc 0 1) (ζ color : ℝ))
    (hnorm : ∀ x ∈ Icc (0 : ℝ) 1,
      originalTestValue D (sourceAxis ζ color x) H.original (fun _ => 1) = 1)
    (hmarginal : ∀ (B : AddressedAppend H) (Q : SourceTest D k),
      originalTestValue D ζ B.after.original (fun σ => Q (σ ∘ B.keep.spin)) =
        originalTestValue D ζ H.original Q)
    (j : ℕ) (P : Fin j → SourceTest D k) (hj : 0 < j) :
    let insert := fun B : AddressedAppend H =>
      let X : RawTreeTest D := ⟨k, H, fun _ => 1⟩
      let G := X.insert B (sourcePairTest D color (sourceDefect D))
      sourceConnectedValue B.after ζ (Fin.lastCases G.test (fun i σ => P i (σ ∘ B.keep.spin)))
    let F : RankedSourceTests H.vertices k := {
      oldPair := fun i j => if h : i ≠ j then insert (A.oldPair i j h) else 0
      oldFresh := fun i b => insert (A.oldFresh i b)
      separate := fun b c => insert (A.separate b c)
      same := fun b => insert (A.same b)
      branch := fun b w => insert (A.branch b w)
      independent := fun _ => 0 }
    RankedSourceIntegrable D H.skeleton F ∧
    HasDerivWithinAt (fun x => sourceConnectedValue H (sourceAxis ζ color x) P)
      (incidentVariance D / 2 * rankedSourceEvaluation D H.skeleton F) (Icc 0 1) (ζ color : ℝ) := by
  let f := fun B : AddressedAppend H =>
    sourceConnectedValue B.after ζ
      (Fin.lastCases (insertedTest B (fun _ => 1) (sourcePairTest D color (sourceDefect D)))
        (fun i σ => P i (σ ∘ B.keep.spin)))
  change RankedSourceIntegrable D H.skeleton (withinFamily A f) ∧
    HasDerivWithinAt (fun x => sourceConnectedValue H (sourceAxis ζ color x) P)
      (incidentVariance D / 2 * rankedSourceEvaluation D H.skeleton (withinFamily A f))
      (Icc 0 1) (ζ color : ℝ)
  have hf := funext fun B => connected_insert_eq_variation B ζ color (hmarginal B) hj P
  change f = _ at hf
  rw [hf]
  exact normalized_connected_response A ζ color hraw hnorm P

private theorem addressed_original_marginal
    (hmeets : SameOriginalTerminalStatement) (hprune : OriginalMarginalStatement)
    {D : Trial} {k : ℕ} {H : HistoryTree k} (hk : 0 < k) (B : AddressedAppend H)
    (ζ : SourceParameters) (hrow : AdmissibleRow (twoProbeRow D ζ))
    (Q : SourceTest D k) :
    originalTestValue D ζ B.after.original (fun σ => Q (σ ∘ B.keep.spin)) =
      originalTestValue D ζ H.original Q := by
  have ht (i : Fin k) : legalAddress H.skeleton (H.skeleton.terminal i, 1) :=
    Or.inl (H.skeleton.ends i).symm
  have hkeep (i : Fin k) :
      B.keep.point (H.skeleton.terminal i, 1) =
        (B.after.skeleton.terminal (B.keep.spin i), 1) := by
    calc
      _ = B.keep.point (H.skeleton.terminal i, H.skeleton.level (H.skeleton.terminal i)) := by
        rw [H.skeleton.ends i]
      _ = (B.keep.vertex (H.skeleton.terminal i),
          B.after.skeleton.level (B.keep.vertex (H.skeleton.terminal i))) :=
        B.keep.keep_vertex _
      _ = _ := by rw [B.keep.terminals i, B.after.skeleton.ends]
  have hbefore := hmeets H.vertices k H.skeleton H.original ⟨H.contraction⟩
  have hafter := hmeets B.after.vertices B.arity B.after.skeleton B.after.original ⟨B.after.contraction⟩
  have hmatch (i j : Fin k) :
      meetLevel H.original.level (H.original.labels i) (H.original.labels j) =
        meetLevel (addressedGraft B).level ((addressedGraft B).original i)
          ((addressedGraft B).original j) := by
    change _ = meetLevel B.after.original.level (B.after.original.labels (B.keep.spin i))
      (B.after.original.labels (B.keep.spin j))
    rw [hbefore i j, hafter (B.keep.spin i) (B.keep.spin j)]
    have he := B.keep.ancestry _ _ (ht i) (ht j)
    rw [hkeep i, hkeep j] at he
    exact he.symm
  have hmap := hprune _ k (twoProbeRow D ζ) hrow H.original (addressedGraft B) hk hmatch
  let readOld := fun y : RowRecord ((D.N-1)+2) k H =>
    fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (H.original.labels i) y.2
  let readNew := fun y : RowRecord ((D.N-1)+2) B.arity B.after =>
    fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2))
      (B.after.original.labels (B.keep.spin i)) y.2
  have hmOld : Measurable readOld := by
    apply Measurable.of_eval
    intro i
    exact (measurable_observationLeafSpin (E := VectorBrownianSample ((D.N-1)+2))
      (S := SourceSpin D) H.original.tree (H.original.labels i)).comp measurable_snd
  have hmNew : Measurable readNew := by
    apply Measurable.of_eval
    intro i
    exact (measurable_observationLeafSpin (E := VectorBrownianSample ((D.N-1)+2))
      (S := SourceSpin D) B.after.original.tree (B.after.original.labels (B.keep.spin i))).comp
      measurable_snd
  have hmQ : Measurable Q := measurable_of_finite Q
  change (∫ y, Q (readNew y) ∂rawLaw (twoProbeRow D ζ) B.after.original.level B.after.original.tree) =
      ∫ y, Q (readOld y) ∂rawLaw (twoProbeRow D ζ) H.original.level H.original.tree
  rw [← integral_map hmNew.aemeasurable hmQ.aestronglyMeasurable,
    ← integral_map hmOld.aemeasurable hmQ.aestronglyMeasurable]
  exact congrArg (fun μ => ∫ σ, Q σ ∂μ) hmap.symm

@[expose] public def SourceRootNormalizerHeatV2 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (choices : SourceChoices D), RealizedSourceChoices D choices →
    ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∀ (ζ : SourceParameters) (color : Fin 2),
      let Z := fun x => rootNormalizer (twoProbeRow D (sourceAxis ζ color x))
      let pair := fun w => graftValue D ζ color
        (pairGraft ((choices k H).independent w).original) (fun _ => 1)
      let charge := D.s * ∫ w, pair w ∂freeRanks D.s
      HasDerivWithinAt Z (-(Z (ζ color : ℝ)) * (incidentVariance D / 2 * charge))
        (Icc 0 1) (ζ color : ℝ)

@[expose] public def SourceUnnormalizedMomentHeatV2 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (choices : SourceChoices D), RealizedSourceChoices D choices →
    ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∀ (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k),
      let Z := fun x => rootNormalizer (twoProbeRow D (sourceAxis ζ color x))
      let F := { rankedSourceTests D (choices k H) ζ color P with independent := fun _ => 0 }
      HasDerivWithinAt (fun x => Z x * originalTestValue D (sourceAxis ζ color x) H.original P)
        (Z (ζ color : ℝ) * (incidentVariance D / 2 * rankedSourceEvaluation D H.skeleton F))
        (Icc 0 1) (ζ color : ℝ)

public theorem rawDerivativeV2_of_unnormalizedHeat (normalization : RawNormalizationStatement)
    (denominator : SourceRootNormalizerHeatV2) (numerator : SourceUnnormalizedMomentHeatV2) :
    SourceAxisRawDerivativeV2 := by
  intro D K tag domain choices realized k H hk ζ color P
  let x₀ : ℝ := ζ color
  let A := choices k H
  let Z := fun x => rootNormalizer (twoProbeRow D (sourceAxis ζ color x))
  let M := fun x => originalTestValue D (sourceAxis ζ color x) H.original P
  let W := withinFamily A (fun B => graftValue D ζ color (addressedGraft B) P)
  let α := incidentVariance D / 2
  let pair := fun w => graftValue D ζ color (pairGraft (A.independent w).original) (fun _ => 1)
  let c := D.s * ∫ w, pair w ∂freeRanks D.s
  have hz : HasDerivWithinAt Z (-(Z x₀) * (α*c)) (Icc 0 1) x₀ :=
    denominator D K tag domain choices realized k H hk ζ color
  have hd : HasDerivWithinAt (fun x => Z x * M x)
      (Z x₀ * (α * rankedSourceEvaluation D H.skeleton W)) (Icc 0 1) x₀ :=
    numerator D K tag domain choices realized k H hk ζ color P
  have hpos (x : ℝ) : Z x ≠ 0 :=
    (normalization D K tag domain.2.1 domain.2.2 (sourceAxis ζ color x)).1.ne'
  have hquot := hd.div hz (hpos x₀)
  have hvalue (x : ℝ) : Z x * M x / Z x = M x := mul_div_cancel_left₀ _ (hpos x)
  have hdM := hquot.congr_of_mem (f₁ := M) (fun x _ => (hvalue x).symm) (ζ color).property
  have hbase : M x₀ = originalTestValue D ζ H.original P := by
    dsimp only [M, x₀]
    rw [sourceAxis_at_base]
  refine hdM.congr_deriv ?_
  rw [raw_eval_split, ← hbase]
  change (Z x₀ * (α * rankedSourceEvaluation D H.skeleton W) * Z x₀ -
    Z x₀ * M x₀ * (-(Z x₀) * (α*c))) / (Z x₀)^2 =
    α * (rankedSourceEvaluation D H.skeleton W + M x₀ * c)
  field_simp [hpos x₀]
  ring

public theorem independentNormalizerV2_of_rawDerivative (raw : SourceAxisRawDerivativeV2)
    (normalization : RawNormalizationStatement) (rows : TrialRowsAdmissibleStatement)
    (meets : SameOriginalTerminalStatement) (marginal : OriginalMarginalStatement) :
    CompensatedSourceIndependentNormalizerV2Statement := by
  intro D K tag domain k H hk choices realized
  dsimp only
  intro ζ color
  have hr : ∀ P : SourceTest D k,
      RankedSourceIntegrable D H.skeleton (rankedSourceTests D (choices k H) ζ color P) ∧
      HasDerivWithinAt (fun x => originalTestValue D (sourceAxis ζ color x) H.original P)
        (incidentVariance D / 2 *
          rankedSourceEvaluation D H.skeleton (rankedSourceTests D (choices k H) ζ color P))
        (Icc 0 1) (ζ color : ℝ) :=
    fun P => ⟨(realized k H hk).2 ζ color P, raw D K tag domain choices realized k H hk ζ color P⟩
  refine ⟨hr, ?_⟩
  intro j P hj
  apply connected_response_from_raw_and_marginals (choices k H) ζ color hr _ _ j P hj
  · intro x _
    have hprob := (normalization D K tag domain.2.1 domain.2.2 (sourceAxis ζ color x)).2
      H.original.depth H.original.level H.original.tree H.original.schedule.2.1
      H.original.schedule.1 H.original.schedule.2.2
    simp [originalTestValue]
  · intro B Q
    exact addressed_original_marginal meets marginal hk B ζ ((rows D K tag domain.2.1 domain.2.2).1 ζ) Q

end SKUpper.Marked
