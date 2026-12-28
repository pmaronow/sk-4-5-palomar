module
public import UActualJet
public import USourceRealization
public import SKUpper.MarkedAdapters.PrescribedSourceAttachmentsV2
public import SKUpper.W.K_III_2_3_single_physical_63c65d40fea8.Main
import all SKUpper.W.K_III_2_3_single_physical_63c65d40fea8.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory SKUpper FourPapersCommon QuantitativePaper
open scoped Topology ENNReal NNReal Classical BigOperators

namespace SKSharp
noncomputable section

open private singleFork singleFork_meet singleFork_value face_pure face_mixed sourceAxis_face_zero
  siteProduct replica_site_mean SourceRecord draws measurable_draws
  CenteredAtMixedFace centered_jet RowTreeRecord splitRecord split_raw inactive_isolated treeDraws
  measurable_treeDraws split_record_spin from SKUpper.W.K_III_2_3_single_physical_63c65d40fea8.Main

private theorem actualEndpointPairIntegral {D : Trial} (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) {k : ℕ} (G : OriginalTree k) {i j : Fin k} (hij : i ≠ j)
    (color : Fin 2) (F : Configuration D.N × Configuration D.N → ℝ) :
    originalTestValue D (sourceAxis (fun _ => 0) color 1) G
        (fun s => F (sourcePhysicalSpin D color (s i), sourcePhysicalSpin D color (s j))) =
      ∫ z, F z.2 ∂replicaLaw D (meetLevel G.level (G.labels i) (G.labels j)) := by
  let read : SourceRecord D G → Fin k → Configuration D.N :=
    fun z a => sourcePhysicalSpin D color (draws D G z a)
  let pair : (Fin k → Configuration D.N) → Configuration D.N × Configuration D.N :=
    fun s => (s i, s j)
  have hread : Measurable read :=
    Measurable.of_eval fun a => (measurable_of_finite (sourcePhysicalSpin D color)).comp
      ((measurable_pi_apply a).comp (measurable_draws D G))
  have hpair : Measurable pair := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hF := measurable_of_finite F
  have hmap : (sourcePhysicalSpinsLaw D G color).map pair =
      (replicaLaw D (meetLevel G.level (G.labels i) (G.labels j))).map Prod.snd :=
    (actualPhysicalSourceEndpoint D hN clock.1.1 clock k G color).2.2 i j hij
  calc
    _ = ∫ z, F (pair z) ∂sourcePhysicalSpinsLaw D G color :=
      (integral_map hread.aemeasurable (hF.comp hpair).aestronglyMeasurable).symm
    _ = ∫ z, F z ∂(sourcePhysicalSpinsLaw D G color).map pair :=
      (integral_map hpair.aemeasurable hF.aestronglyMeasurable).symm
    _ = _ := by rw [hmap, integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable]

theorem actualSinglePurePhysical {D : Trial} (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D)
    (p : Level) :
    activePureRow D .oneOriginal p p 1 = expectedSelfOverlap D p := by
  let a : Fin D.N := ⟨D.N-1, Nat.sub_lt D.positiveSize (by decide)⟩
  change activeRowValue D .oneOriginal p p 1 0 = _
  rw [singleFork_value, face_pure]
  have h := actualEndpointPairIntegral hN clock (singleFork p)
    (i := 0) (j := 1) (by decide) 0 (siteProduct a)
  rw [singleFork_meet] at h
  have heq (σ : SourceSpin D) :
      sourcePhysicalSpin D 0 σ a = σ (probeSite D 0) := by
    simp [sourcePhysicalSpin, a]
  simp only [siteProduct, heq] at h
  exact h.trans (replica_site_mean D clock.1.1 p a)

private theorem actualEndpointRestDefectZero {D : Trial} (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) {k : ℕ} (G : OriginalTree k) {i j : Fin k} (hij : i ≠ j)
    (hcenter : extendedMean D (meetLevel G.level (G.labels i) (G.labels j)) =
      expectedSelfOverlap D (meetLevel G.level (G.labels i) (G.labels j))) :
    originalTestValue D (sourceFace 0 1) G
      (fun s => sourceDefect D (meetLevel G.level (G.labels i) (G.labels j)) (s i) (s j)) = 0 := by
  let q := meetLevel G.level (G.labels i) (G.labels j)
  change extendedMean D q = expectedSelfOverlap D q at hcenter
  let a (i : Fin (D.N - 1)) : Fin D.N := ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩
  have hN0 : ((D.N-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show D.N-1 ≠ 0 by omega)
  let F (z : Configuration D.N × Configuration D.N) :=
    (1 / ((D.N - 1 : ℕ) : ℝ)) * ∑ u, siteProduct (a u) z
  have hread (σ τ : SourceSpin D) :
      F (sourcePhysicalSpin D 1 σ, sourcePhysicalSpin D 1 τ) = sourceRestOverlap D σ τ := by
    unfold F sourceRestOverlap overlap
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    simp [siteProduct, sourcePhysicalSpin, a, u.isLt]
  have h := actualEndpointPairIntegral hN clock G hij 1 (fun z => F z - extendedMean D q)
  simp only [hread, ← face_mixed] at h
  change originalTestValue D (sourceFace 0 1) G (fun s => sourceDefect D q (s i) (s j)) = 0
  unfold sourceDefect
  rw [h]
  have : IsProbabilityMeasure (replicaLaw D q) :=
    vectorConditionalReplicaLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have integrableSite (u : Fin (D.N - 1)) :
      Integrable (fun z : ForkSample D => siteProduct (a u) z.2) (replicaLaw D q) :=
    Integrable.of_bound ((measurable_of_finite (siteProduct (a u))).comp
      measurable_snd).aestronglyMeasurable 1 (.of_forall fun z => by
        simp [siteProduct, Real.norm_eq_abs, Paper.abs_spinSign])
  have integrableRest : Integrable (fun z : ForkSample D => F z.2) (replicaLaw D q) :=
    (integrable_finsetSum _ (fun u _ => integrableSite u)).const_mul _
  rw [integral_sub integrableRest (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul, F, integral_const_mul]
  rw [integral_finsetSum _ (fun u _ => integrableSite u)]
  simp_rw [replica_site_mean D clock.1.1 q, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [hcenter]
  field_simp
  ring

private theorem actualCenteredMixedFace {D : Trial} (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) :
    CenteredAtMixedFace D := by
  intro k G i j hij q hc W
  let R := twoProbeRow D (sourceFace 0 1)
  let p := probeSite D 0
  let n := (D.N-1)+1
  let E := splitRecord p G.tree
  let read : SourceRecord D G → RowTreeRecord 1 G.tree × RowTreeRecord n G.tree := E ∘ Prod.snd
  let μ := rawLaw R G.level G.tree
  obtain ⟨ν, η, hν, hη, hmap⟩ :=
    split_raw p ((rows_of_clockGeometry D clock).1 (sourceFace 0 1)) (inactive_isolated D) G.level G.tree
  let := hν
  let := hη
  have hread : Measurable read := E.measurable.comp measurable_snd
  have hmap' : μ.map read = ν.prod η := hmap
  let F (s : Fin k → Configuration 1) := W (fun a => s a 0)
  let P (s : Fin k → Configuration n) :=
    overlap (D.N-1) (fun a => s i a.castSucc) (fun a => s j a.castSucc) - extendedMean D q
  let f : RowTreeRecord 1 G.tree → ℝ := F ∘ treeDraws G
  let g : RowTreeRecord n G.tree → ℝ := P ∘ treeDraws G
  have hf : Measurable f := (measurable_of_finite F).comp (measurable_treeDraws G)
  have hg : Measurable g := (measurable_of_finite P).comp (measurable_treeDraws G)
  have hr (a : Fin (D.N-1)) :
      p.succAbove a.castSucc = (⟨a.val, by omega⟩ : Fin ((D.N-1)+2)) := by
    rw [Fin.succAbove_of_castSucc_lt]
    · rfl
    · change a.val < D.N - 1
      exact a.isLt
  have f_eq (z : SourceRecord D G) : f (read z).1 = W (fun a => draws D G z a p) := by
    simp only [f, F, Function.comp_apply]
    congr 1
    funext a
    have h := congrArg (fun t : Configuration 1 × Configuration n => t.1 0)
      (split_record_spin p G.tree (G.labels a) z.2)
    exact h
  have g_eq (z : SourceRecord D G) :
      g (read z).2 = sourceDefect D q (draws D G z i) (draws D G z j) := by
    have h (a : Fin k) (u : Fin (D.N-1)) :
        spinAt (E := VectorBrownianSample n) (G.labels a) (read z).2 u.castSucc =
          draws D G z a ⟨u.val, by omega⟩ := by
      have hu := congrArg (fun t : Configuration 1 × Configuration n => t.2 u.castSucc)
        (split_record_spin p G.tree (G.labels a) z.2)
      change _ = draws D G z a (p.succAbove u.castSucc) at hu
      change spinAt (E := VectorBrownianSample n) (G.labels a) (splitRecord p G.tree z.2).2 u.castSucc =
        draws D G z a ⟨u.val, by omega⟩
      simpa only [hr u] using hu
    simp only [g, P, Function.comp_apply, treeDraws, sourceDefect, sourceRestOverlap, h]
  have : IsProbabilityMeasure μ :=
    (Marked.normalizedRowLawsV3.1 _ _ ((rows_of_clockGeometry D clock).1 _)).2.2.2.2.2.2.2
      G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have : IsProbabilityMeasure (ν.prod η) := by
    rw [← hmap']
    infer_instance
  have nh : ν univ * η univ = 1 := by
    rw [← Measure.prod_prod, univ_prod_univ, measure_univ]
  have hν0 : ν univ ≠ 0 := fun h => by simp [h] at nh
  have hη0 : η univ ≠ 0 := fun h => by simp [h] at nh
  have hνtop : ν univ ≠ ∞ := by
    intro he
    rw [he, ENNReal.top_mul hη0] at nh
    exact ENNReal.top_ne_one nh
  have hνreal : ν.real univ ≠ 0 := by
    exact ne_of_gt (ENNReal.toReal_pos hν0 hνtop)
  have integral_read (J : RowTreeRecord 1 G.tree × RowTreeRecord n G.tree → ℝ)
      (hJ : Measurable J) :
      (∫ z, J z ∂ν.prod η) = ∫ z, J (read z) ∂μ := by
    rw [← hmap']
    exact integral_map hread.aemeasurable hJ.aestronglyMeasurable
  have zg : (∫ v, g v ∂η) = 0 := by
    have he : (∫ z : RowTreeRecord 1 G.tree × RowTreeRecord n G.tree, g z.2 ∂ν.prod η) = 0 := by
      rw [integral_read (fun z => g z.2) (hg.comp measurable_snd)]
      simp only [g_eq, μ, R, draws]
      have hz := actualEndpointRestDefectZero hN clock G hij hc
      unfold originalTestValue at hz
      exact hz
    rw [integral_fun_snd, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hνreal
  calc
    _ = ∫ z : SourceRecord D G, f (read z).1 * g (read z).2 ∂μ := by
      simp only [f_eq, g_eq]
      rfl
    _ = ∫ z : RowTreeRecord 1 G.tree × RowTreeRecord n G.tree, f z.1 * g z.2 ∂ν.prod η := by
      exact (integral_read (fun z => f z.1 * g z.2)
        ((hf.comp measurable_fst).mul (hg.comp measurable_snd))).symm
    _ = 0 := by rw [integral_prod_mul (μ := ν) (ν := η) f g, zg, mul_zero]

private theorem actualJetDerivativeAtFaceZero {D : Trial}
    (hjet : ActualRepeatedSourceJetOn D)
    {A : SourceChoices D} (hA : RealizedSourceChoices D A)
    (factors : List (RawTreeTest D)) (hpos : ∀ X ∈ factors, 0 < X.arity) :
    HasDerivWithinAt (fun x => sourceJet A (sourceFace x 1) [] factors)
      (sourceJet A (sourceFace 0 1) [0] factors) (Icc 0 1) 0 := by
  have hd := (hjet A hA factors hpos [] (sourceFace 0 1) 0 (by decide)).2.2
  have hpoint : ((sourceFace 0 1 0 : Level) : ℝ) = 0 := by
    change (sourceParameter 0 : ℝ) = 0
    exact congrArg Subtype.val (Set.projIcc_of_mem _ (by norm_num))
  simpa only [sourceAxis_face_zero, hpoint, List.nil_append] using hd

private theorem actualMixedAsJet {D : Trial} (clock : VarianceClockGeometry D)
    (hjet : ActualRepeatedSourceJetOn D)
    (p : Level) :
    ∃ (A : SourceChoices D) (H : HistoryTree 2), RealizedSourceChoices D A ∧
      H.original = singleFork p ∧
      activeMixedRow D .oneOriginal p p 1 =
        sourceJet A (sourceFace 0 1) [0] [⟨2, H, activeProbeProduct D 0 1⟩] := by
  obtain ⟨A, hA⟩ := sourceRealization_at_time D clock.1.1
  obtain ⟨H, hH, _⟩ := Marked.prescribedHistoryExistenceV2 2 0 (singleFork p) Fin.elim0 (by decide) (fun i => i.elim0)
  let X : RawTreeTest D := ⟨2, H, activeProbeProduct D 0 1⟩
  refine ⟨A, H, hA, hH, ?_⟩
  have hpos : ∀ Y ∈ [X], 0 < Y.arity := fun Y hY =>
    List.mem_singleton.mp hY ▸ Nat.zero_lt_succ 1
  have heq : (fun x => activeRowValue D .oneOriginal p p x 1) =
      fun x => sourceJet A (sourceFace x 1) [] [X] := by
    funext x
    rw [singleFork_value]
    simp [sourceJet, X, RawTreeTest.value, hH]
  unfold activeMixedRow
  rw [heq]
  exact (actualJetDerivativeAtFaceZero hjet hA [X] hpos).derivWithin
    (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.mpr zero_le_one))

theorem actualSingleMixedPhysical {D : Trial} (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) (hjet : ActualRepeatedSourceJetOn D)
    (htop : (1 : Level) ∉ freeSupport D) (p : Level) (hp : prescribedOriginal D p) :
    activeMixedRow D .oneOriginal p p 1 = 0 := by
  obtain ⟨A,H,hA,hH,heq⟩ := actualMixedAsJet clock hjet p
  rw [heq]
  exact centered_jet hp htop hH hA (actualCenteredMixedFace hN clock)

end
end SKSharp
