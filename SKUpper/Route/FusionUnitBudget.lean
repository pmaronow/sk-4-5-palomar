module
public import SKUpper.Assemblies.III.PairedExteriorChartsV5
import all SKUpper.Assemblies.III.PairedExteriorChartsV5
import SKUpper.Assemblies.III.PairedProtectedClipCenterV5
import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
import all SKUpper.Marked.ComparisonJetMass
import SKUpper.Marked.SourceBindingV2
import SKUpper.MarkedAdapters.RowLawsV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativeFollowup QuantitativePaper
open scoped BigOperators ENNReal Classical

namespace SKUpper.Route

open private finite_fusionUnitAddressMeasure from SKUpper.Assemblies.III.PairedExteriorChartsV5
open private Marked.comparison_abs_integral_le from SKUpper.Marked.ComparisonJetMass

theorem fusionStructuralAddressCount_le {v k : ℕ} (T : MarkedSkeleton v k) :
    (∑ i : Fin (v + 1), if 2 ≤ outgoingCount T i then (1 : ℝ) else 0) ≤ (k : ℝ) - 1 := by
  have hsum : (∑ i, ((outgoingCount T i : ℝ) - 1)) = (k : ℝ) - 1 := by
    have h := sum_outgoingCount_weight T (fun _ => (1 : ℝ))
    have hroot (i : Fin (v+1)) : (if i = 0 then (0 : ℝ) else 1) =
        1 - (if i = 0 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    simp only [mul_one] at h
    simp_rw [hroot, Finset.sum_sub_distrib] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [Finset.sum_sub_distrib, h]
    simp
  rw [← hsum]
  apply Finset.sum_le_sum
  intro i _
  have hi := outgoingCount_pos T i
  split_ifs with h
  · have h' : (2 : ℝ) ≤ outgoingCount T i := by exact_mod_cast h
    linarith
  · have hi' : (1 : ℝ) ≤ outgoingCount T i := by exact_mod_cast hi
    linarith

theorem fusionUnitAddressMeasure_real_univ_le {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) :
    (fusionUnitAddressMeasure D T).real univ ≤ 2 * (k : ℝ) := by
  let _ := Marked.freeRanks_finite D
  let _ := Marked.finite_addressRankMeasure D T
  let f := fun i : Fin (v+1) => ((freeRanks D.s).restrict
    {w | legalAddress T (i, freeQuantile D w)}).map (fun w => (Sum.inr (i,w) : AddressChoice v))
  let t := fun i : Fin (v+1) =>
    if 2 ≤ outgoingCount T i then Measure.dirac (Sum.inl i : AddressChoice v) else 0
  let _ (i : Fin (v+1)) : IsFiniteMeasure (f i) := by dsimp [f]; infer_instance
  let _ (i : Fin (v+1)) : IsFiniteMeasure (t i) := by unfold t; split_ifs <;> infer_instance
  have hstruct : (∑ i, t i).real univ ≤ (k : ℝ) - 1 := by
    rw [measureReal_def, Measure.finsetSum_apply,
      ENNReal.toReal_sum (fun i _ => measure_ne_top (t i) univ)]
    refine (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)).trans (fusionStructuralAddressCount_le T)
    by_cases hi : 2 ≤ outgoingCount T i <;> simp [t, hi]
  have hk : 0 < k := by
    have hreal : (0 : ℝ) < (k : ℝ) := by linarith [measureReal_nonneg (μ := ∑ i, t i) (s := univ)]
    exact_mod_cast hreal
  have hfree : (∑ i, f i) ≤ addressRankMeasure D T := by
    unfold addressRankMeasure
    apply Finset.sum_le_sum
    intro i _ s
    rw [Measure.add_apply]
    exact le_add_of_nonneg_left zero_le
  have hfree' : (∑ i, f i).real univ ≤ (k : ℝ) := by
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (hfree univ)).trans
      (Marked.addressRankMeasure_real_univ_le D T hk)
  change (∑ i, (t i + f i)).real univ ≤ _
  rw [Finset.sum_add_distrib, measureReal_add_apply]
  linarith

theorem abs_fusionUnitMoveIntegral_le {D : Trial} {k : ℕ} (H : HistoryTree k)
    (F : WithinMove H.vertices k → ℝ) {M : ℝ} (hM : 0 ≤ M) (hF : ∀ u, |F u| ≤ M) :
    |fusionUnitMoveIntegral (D := D) H F| ≤ (7 * (k : ℝ)^2 + 4 * (k : ℝ)) * M := by
  let ω := fusionUnitAddressMeasure D H.skeleton
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ω := finite_fusionUnitAddressMeasure H.skeleton
  let _ : IsFiniteMeasure ν := Marked.freeRanks_finite D
  have hω : ω.real univ ≤ 2 * (k : ℝ) := fusionUnitAddressMeasure_real_univ_le D H.skeleton
  have hν : ν.real univ ≤ 1 := Marked.freeRanks_real_univ_le D
  have sumBound {f : Fin k → ℝ} {B : ℝ} (hf : ∀ i, |f i| ≤ B) :
      |∑ i, f i| ≤ (k : ℝ) * B :=
    (Finset.abs_sum_le_sum_abs ..).trans (by simpa [nsmul_eq_mul] using
      (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hf i))
  have oldPair :
      |∑ i : Fin k, ∑ j : Fin k, if h : i ≠ j then F (.oldPair i j h) else 0| ≤
        (k : ℝ) * ((k : ℝ) * M) :=
    sumBound fun i => sumBound fun j => by
      split_ifs with h
      · exact hF (.oldPair i j h)
      · simpa using hM
  have oldFresh : |∑ i : Fin k, ∫ a, F (.oldFresh i a) ∂ω| ≤
      (k : ℝ) * (M * (2 * (k : ℝ))) :=
    sumBound fun i => Marked.comparison_abs_integral_le hM hω (fun a => hF (.oldFresh i a))
  have separate : |∫ a, ∫ b, F (.separate a b) ∂ω ∂ω| ≤
      (M * (2 * (k : ℝ))) * (2 * (k : ℝ)) :=
    Marked.comparison_abs_integral_le (by positivity) hω fun a =>
      Marked.comparison_abs_integral_le hM hω fun b => hF (.separate a b)
  have same : |∫ a, F (.same a) ∂ω| ≤ M * (2 * (k : ℝ)) :=
    Marked.comparison_abs_integral_le hM hω fun a => hF (.same a)
  have branch :
      |∫ a, ∫ w in {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w},
        F (.branch a w) ∂ν ∂ω| ≤ M * (2 * (k : ℝ)) := by
    apply Marked.comparison_abs_integral_le hM hω
    intro a
    have hν' : (ν.restrict {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}).real univ ≤ 1 := by
      rw [measureReal_restrict_apply_univ]
      exact (measureReal_mono (subset_univ _)).trans hν
    simpa only [mul_one] using Marked.comparison_abs_integral_le hM hν' (fun w => hF (.branch a w))
  have triangle (a b c d e : ℝ) : |a+b+c+d+e| ≤ |a|+|b|+|c|+|d|+|e| := by
    linarith [abs_add_le a b, abs_add_le (a+b) c, abs_add_le (a+b+c) d, abs_add_le (a+b+c+d) e]
  unfold fusionUnitMoveIntegral
  dsimp only
  exact (triangle ..).trans ((add_le_add (add_le_add (add_le_add
    (add_le_add oldPair oldFresh) separate) same) branch).trans_eq (by ring))

private theorem abs_protectedValue_le_two {D : Trial} {H : HistoryTree 4} (q : Level)
    (X : ConnectedSummand H) (σ : Fin X.arity → Configuration D.N) :
    |protectedValue q X σ| ≤ 2 := by
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have hwidth : endpointWidth D.N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
  have hwidth0 : 0 ≤ endpointWidth D.N := by unfold endpointWidth; positivity
  have hclip (x : ℝ) : |clip (endpointWidth D.N) x| ≤ 1 := by
    have h : |clip (endpointWidth D.N) x| ≤ endpointWidth D.N :=
      abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hwidth0) (min_le_left _ _)⟩
    exact h.trans hwidth
  let _ : IsProbabilityMeasure (replicaLaw D q) :=
    vectorConditionalReplicaLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  let _ : IsProbabilityMeasure ((replicaLaw D q).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hcenter : |clipMean D q| ≤ 1 := by
    rw [clipMean_eq_replicaLawV5]
    exact (Marked.comparison_abs_integral_le (M := 1) (V := 1) (by norm_num) (by simp)
      (fun _ => hclip _)).trans_eq (by norm_num)
  unfold protectedValue centeredPairClip
  exact (abs_sub _ _).trans (by linarith only [hclip (overlap D.N (σ (X.original 2))
    (σ (X.original 3)) - expectedSelfOverlap D q), hcenter])

private theorem abs_physicalRawPair_le_two {k : ℕ} (D : Trial) (G : OriginalTree k)
    (ab : Fin k × Fin k) (σ : Fin k → Configuration D.N) :
    |physicalRawPair D G ab σ| ≤ 2 := by
  have hmean : 0 ≤ expectedSelfOverlap D (pairMeet G ab) ∧
      expectedSelfOverlap D (pairMeet G ab) ≤ 1 :=
    vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) _
  have hspin : |overlap D.N (σ ab.1) (σ ab.2)| ≤ 1 :=
    abs_vectorOverlap_le_one D.positiveSize _ _
  unfold physicalRawPair
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hmean.1]; linarith only [hspin, hmean.2])

theorem abs_fusionRawTripleProduct_le_eight {D : Trial} {H : HistoryTree 4} (q : Level)
    (X : ConnectedSummand H) (σ : Fin X.arity → Configuration D.N) :
    |protectedValue q X σ * physicalRawPair D X.history.original X.first σ *
      physicalRawPair D X.history.original X.second σ| ≤ 8 := by
  simp only [abs_mul]
  exact (mul_le_mul (mul_le_mul (abs_protectedValue_le_two q X σ)
    (abs_physicalRawPair_le_two D X.history.original X.first σ) (abs_nonneg _) (by norm_num))
    (abs_physicalRawPair_le_two D X.history.original X.second σ) (abs_nonneg _) (by norm_num)).trans_eq
    (by norm_num)

theorem abs_fusionRawTripleNorm_le_eight (D : Trial) (q : Level) (A : ConnectedAppends D 4)
    (u : A.FirstChoice) (v : A.SecondChoice u) :
    |fusionRawTripleNorm D q A u v| ≤ 8 := by
  let X := A.summand u v
  let G := X.history.original
  let _ : IsProbabilityMeasure (physicalSummandLaw D X 2 3) :=
    Marked.observedTreeLaw_probability _ _ _ _
      ((Marked.normalizedRowLawsV3.1 D.N (physicalRow D) (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
        G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2)
  change |∫ z, |protectedValue q X z.2.1 * physicalRawPair D G X.first z.2.1 *
    physicalRawPair D G X.second z.2.1| ∂physicalSummandLaw D X 2 3| ≤ 8
  refine (Marked.comparison_abs_integral_le (M := 8) (V := 1) (by norm_num) (by simp) ?_).trans_eq
    (by norm_num)
  intro z
  simpa only [abs_abs] using abs_fusionRawTripleProduct_le_eight q X z.2.1

theorem abs_pairedFusionCubePayoffV5_le_eight {D : Trial} {p q : Level}
    (choice : ProtectedReuseChoiceV2 D p q)
    (u : choice.tied.val.FirstChoice) (v : choice.tied.val.SecondChoice u) :
    |pairedFusionCubePayoffV5 choice u v| ≤ 8 := by
  unfold pairedFusionCubePayoffV5
  dsimp only
  split_ifs
  · exact abs_fusionRawTripleNorm_le_eight D q choice.tied.val u v
  · norm_num

theorem pairedFusionUnitSections_boundV5 {D : Trial} {p q : Level}
    (choice : ProtectedReuseChoiceV2 D p q) :
    let A := choice.tied.val
    let F := pairedFusionCubePayoffV5 choice
    (∀ u v, |F u v| ≤ 2208) ∧ ∀ u,
      |fusionUnitMoveIntegral (D := D) (u.apply A.first).after (F u)| ≤ 2208 := by
  dsimp only
  refine ⟨fun u v => (abs_pairedFusionCubePayoffV5_le_eight choice u v).trans (by norm_num), ?_⟩
  intro u
  let B := u.apply choice.tied.val.first
  have h := abs_fusionUnitMoveIntegral_le (D := D) B.after (pairedFusionCubePayoffV5 choice u)
    (M := 8) (by norm_num) (abs_pairedFusionCubePayoffV5_le_eight choice u)
  have hk : (B.arity : ℝ) ≤ 6 := by
    exact_mod_cast (Marked.addressedAppend_arity_bounds B).2
  have hk0 : 0 ≤ (B.arity : ℝ) := Nat.cast_nonneg _
  have hsq := pow_le_pow_left₀ hk0 hk 2
  exact h.trans (by linarith only [hk, hsq])

theorem PairedFusionUnitSectionsV5_of_measurable {D : Trial} {p q : Level}
    (choice : ProtectedReuseChoiceV2 D p q)
    (second : ∀ u, FusionUnitMoveMeasurableV5 (D := D) (u.apply choice.tied.val.first).after
      (pairedFusionCubePayoffV5 choice u))
    (first : FusionUnitMoveMeasurableV5 (D := D) choice.tied.val.base (fun u =>
      fusionUnitMoveIntegral (D := D) (u.apply choice.tied.val.first).after
        (pairedFusionCubePayoffV5 choice u))) :
    PairedFusionUnitSectionsV5 choice := by
  obtain ⟨raw, integrated⟩ := pairedFusionUnitSections_boundV5 choice
  exact ⟨second, first, 2208, by norm_num, raw, integrated⟩

end SKUpper.Route
