module
public import SX.Lower.Statements.Mixed
import ShortMixedJointFork
import ShortMixedAnchorForkRead
import ShortMixedAnchorPriceRead
import ShortMixedForkThermal
import EnergySpineNamedPlacement
import EnergyDrawThermalLaw

open Filter MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology

namespace SKSharp.Lower.Proofs

open SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Sites SKSharp.Heat.CompactTree
  SKSharp.Heat.CompactShape SKSharp.Heat.Placement SKSharp.Scalar SKSharp.Thermal
open SKSharp.Low

noncomputable section

private theorem sep_of_bad {X : Type} (x y : X) :
    (P : CompactForest X) → (∀ W ∈ P.trees, ¬(x ∈ W.labels ∧ y ∈ W.labels)) →
      separatedAtFork x y P
  | .nil, _ => trivial
  | .cons T P, h => ⟨h T List.mem_cons_self,
      sep_of_bad x y P (fun W hW => h W (List.mem_cons_of_mem _ hW))⟩

private def readIndicator {V : Type} (a v : V) : ℝ :=
  if v = a then 1 else 0

private theorem integrate_finite_read {Ω E V : Type} [MeasurableSpace Ω] [MeasurableSpace V]
    [Fintype V] [MeasurableSingletonClass V] (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → E) (read : Ω → V) (hm : Measurable read) (H : E → V → ℝ)
    (hH : ∀ a, Measurable (fun z => H (path z) a)) {K : ℝ} (hK : ∀ z a, ‖H (path z) a‖ ≤ K) :
    (∫ z, H (path z) (read z) ∂μ) =
      ∑ a, ∫ z, H (path z) a * readIndicator a (read z) ∂μ := by
  classical
  let f (a : V) (z : Ω) := H (path z) a * readIndicator a (read z)
  have hi (a : V) : Integrable (f a) μ := by
    refine Integrable.of_bound ((hH a).mul (show Measurable (fun z => readIndicator a (read z)) from
      Measurable.ite (hm (measurableSet_singleton a)) measurable_const measurable_const)).aestronglyMeasurable
      K (.of_forall (fun z => ?_))
    by_cases he : read z = a
    · simpa [f, readIndicator, he] using hK z a
    · simpa [f, readIndicator, he] using (norm_nonneg (H (path z) a)).trans (hK z a)
  have he (z : Ω) : H (path z) (read z) = ∑ a, f a z := by
    rw [Finset.sum_eq_single (read z)]
    · simp [f, readIndicator]
    · intro a _ ha
      simp [f, readIndicator, ha.symm]
    · simp
  simp_rw [he]
  exact integral_finsetSum _ (fun a _ => hi a)

private theorem forest_labels {X : Type} (P : CompactForest X) :
    forestShapeLabels (forestShapeOf P).1 = forestLabels P := by
  rw [← labels_realizeForest _ (forestShapeOf P).2, realize_forestShapeOf]

private theorem anchorPredictor_adapted (D : Trial) (ht : 0 < D.ρ) (q : Level) :
    Measurable[anisotropicBrownianFiltration D.N (q : ℝ).toNNReal] (anchorPredictor D ht q) :=
  (nativePairRead_measurable D ht q _).comp
    (adapted_anisotropicNativeObservation (trialCompleted D ht) D.profile.val q)

private theorem residual_square {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (T : CompactTree (Name O)) (a : Name O) (Sa : Spine (Name O)) (A : Multiset (Name O))
    (hfoc : T.focus a = some ⟨Sa, A⟩) (S : Spine (Name O)) (p : Level) (Q : CompactForest (Name O))
    (hTe : T = S.plug (.fork p Q)) (hfwd : T.forward 0) (hn : T.labels.Nodup)
    (ha : a ∈ forestLabels Q) (x y : Name O) (hx : x ∈ forestLabels Q) (hy : y ∈ forestLabels Q)
    (hsep : separatedAtFork x y Q) :
    (∫ v, (centeredDrawOverlap D p (anchoredSpins D Sa A v x, anchoredSpins D Sa A v y) -
      anchorPredictor D ht p v.1.1)^2 ∂anchoredLaw D ht Sa) = physicalThermalSquare D p := by
  let _ : DecidableEq (Name O) := fun a b => Classical.propDecidable (a = b)
  let M : Finset (Name O) := {x, y}
  have h0 : x ∈ M := by simp [M]
  have h1 : y ∈ M := by simp [M]
  have hn' : (S.plug (.fork p Q)).labels.Nodup := hTe ▸ hn
  have hfwd' : (S.plug (.fork p Q)).forward 0 := hTe ▸ hfwd
  have hQn : (forestLabels Q).Nodup := by
    have h := hn'
    rw [Spine.plug_labels] at h
    exact (Multiset.nodup_add.mp h).2.1
  have hmemT (z : Name O) (hz : z ∈ forestLabels Q) : z ∈ (S.plug (.fork p Q)).labels :=
    S.mem_plug (.fork p Q) hz
  have hcM (z : Name O) (hz : z ∈ M) : (S.plug (.fork p Q)).labels.count z = 1 := by
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Multiset.count_eq_one_of_mem hn' (hmemT _ hx)
    · exact Multiset.count_eq_one_of_mem hn' (hmemT _ hy)
  have hcA (z : Name O) (hz : z ∈ M) : (Sa.plug (.leaf A)).labels.count z = 1 := by
    rw [← (CompactTree.focus_facts a T ⟨Sa, A⟩ hfoc).1, hTe]
    exact hcM z hz
  let H (ω : AnisotropicDisorderBrownianSample D.N) (b : Assignment (Configuration D.N) M) :=
    (centeredDrawOverlap D p (readAssignment b x, readAssignment b y) - anchorPredictor D ht p ω) ^ 2
  have hHf (b : Assignment (Configuration D.N) M) :
      Measurable[anisotropicBrownianFiltration D.N (p : ℝ).toNNReal] (fun ω => H ω b) :=
    (measurable_const.sub (anchorPredictor_adapted D ht p)).pow_const 2
  have hHm (b : Assignment (Configuration D.N) M) : Measurable (fun ω => H ω b) :=
    (hHf b).mono ((anisotropicBrownianFiltration D.N).le _) le_rfl
  have hHb (ω : AnisotropicDisorderBrownianSample D.N) (b : Assignment (Configuration D.N) M) :
      ‖H ω b‖ ≤ 16 := by
    dsimp only [H]
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      ((add_le_add (centeredDrawOverlap_bound D p _) (anchorPredictor_bound D ht p ω)).trans_eq
        (show (2 : ℝ) + 2 = 4 by norm_num))) 2).trans_eq (by norm_num)
  let aRead := fun v : AnchoredOutcome D Sa =>
    readNames M (Sa.sideSpinShape A) (Sa.readSideSpin A v)
  let fRead := fun v : Heat.Spine.ForkSample D.N S Q =>
    readNames M (S.continuationShape (.fork p Q)) (S.readFork p Q v)
  have hmA : Measurable aRead := by
    let _ := outcomeSingleton (S := Configuration D.N) (Sa.sideSpinShape A)
    exact (measurable_of_finite (readNames M (Sa.sideSpinShape A) :
      Outcome (Configuration D.N) _ → _)).comp (Sa.readSideSpin_measurable A)
  have hmF : Measurable fRead := by
    let _ := outcomeSingleton (S := Configuration D.N) (S.continuationShape (.fork p Q))
    exact (measurable_of_finite (readNames M (S.continuationShape (.fork p Q)) :
      Outcome (Configuration D.N) _ → _)).comp (S.readFork_measurable p Q)
  let _ := anchoredLaw_probability D ht Sa
  let _ := S.forkLaw_probability (trialCompleted D ht) D.profile.val D.s p Q

  have eq : (∫ v, H v.1.1 (aRead v) ∂anchoredLaw D ht Sa) =
      ∫ v, H v.1 (fRead v) ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p Q := by
    rw [integrate_finite_read (anchoredLaw D ht Sa) _ _ hmA H
        (fun b => (hHm b).comp measurable_fst.fst) (fun v b => hHb v.1.1 b),
      integrate_finite_read (S.forkLaw (trialCompleted D ht) D.profile.val D.s p Q)
        _ _ hmF H (fun b => (hHm b).comp measurable_fst) (fun v b => hHb v.1 b)]
    apply Finset.sum_congr rfl
    intro b _
    let f := readIndicator b
    change (∫ v, H v.1.1 b * f (aRead v) ∂anchoredLaw D ht Sa) =
      ∫ v, H v.1 b * f (fRead v) ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p Q
    have hL : T.anchoredNamed (trialCompleted D ht) D.profile.val D.s a M f (fun ω => H ω b) =
        ∫ v, H v.1.1 b * f (aRead v) ∂anchoredLaw D ht Sa := by
      rw [CompactTree.anchoredNamed, hfoc, Option.elim_some]
      exact Sa.anchoredNamed_sideLaw (trialCompleted D ht) D.profile.val D.s A M f _ (hHm b)
        (fun ω => hHb ω b) hcA
    rw [← hL, hTe]
    exact CompactTree.anchoredNamed_at_fork (trialCompleted D ht) D.profile.val D.s
      S p Q a ha hfwd' hn' M f hcM _ (hHf b) (fun ω => hHb ω b)

  have hClock := (S.clockOrdered_plug 0 (.fork p Q)).mp hfwd'
  have hside : S.sideOrdered := hClock.2.1
  have hchild : Q.forward p := hClock.2.2.2
  have hcx : (forestShapeLabels (forestShapeOf Q).1).count x = 1 := by
    rw [forest_labels]; exact Multiset.count_eq_one_of_mem hQn hx
  have hcy : (forestShapeLabels (forestShapeOf Q).1).count y = 1 := by
    rw [forest_labels]; exact Multiset.count_eq_one_of_mem hQn hy
  let _ := S.trialSideKernel_markov D
  have hSquare := S.forkResidual_square_path D ht hside p Q hchild x y hsep hcx hcy
    (fun _ => (1 : ℝ))
  have hOne (ω : Path.Point D) : (S.trialSideKernel D ω).real univ = 1 := by
    have : IsProbabilityMeasure (S.trialSideKernel D ω) :=
      (S.trialSideKernel_markov D).isProbabilityMeasure (ω : Sample D)
    exact probReal_univ
  dsimp only at hSquare
  simp only [integral_const, smul_eq_mul, hOne, mul_one, one_mul,
    Energy.drawThermal_integral_eq] at hSquare
  have hra (v : AnchoredOutcome D Sa) (z : Name O) (hz : z ∈ M) :
      readAssignment (aRead v) z = anchoredSpins D Sa A v z := read_mem _ hz
  have hrf (v : Heat.Spine.ForkSample D.N S Q) (z : Name O) (hz : z ∈ M)
      (hzQ : z ∈ forestLabels Q) :
      readAssignment (fRead v) z =
        forestReadName (Configuration D.N) (forestShapeOf Q).1 z v.2.2 := by
    rw [read_mem _ hz]
    exact S.readPhysicalFork_activeName D p Q z (by rwa [forest_labels])
      (Multiset.nodup_iff_count_le_one.mp hn' z)
      (standardSKMarkedCompression (v.1, default), v.2)
  calc
    _ = ∫ v, H v.1.1 (aRead v) ∂anchoredLaw D ht Sa := by
      apply integral_congr_ae
      exact .of_forall fun v => by
        simp only [H, hra v x h0, hra v y h1]
    _ = _ := eq
    _ = _ := by
      rw [← hSquare]
      apply integral_congr_ae
      exact .of_forall fun v => by
        simp only [H, hrf v x h0 hx, hrf v y h1 hy, forkResidual, forkPairTest]

public theorem MixedLater : SKSharp.Low.MixedLaterStatement := by
  intro P c X hCharts hData hRead s B C σ F hLate
  let T : MixTree s := C.tree σ
  let x : MixName s := mark B.i false
  let y : MixName s := mark B.i true
  have hV : C.Valid σ := (hData s B C).2.2.2 σ F.live
  have hTreeLabels : T.labels =
      (↑(C.slots.map Prod.fst) : Multiset (MixName s)) + B.root.labels := by
    change (C.R.tree.retimeClocks σ).labels = _
    rw [CompactTree.retime_labels, Placement.route_names C.mem]
  have hxT : x ∈ T.labels := by
    rw [hTreeLabels, C.fresh]
    exact Multiset.mem_add.mpr (Or.inl (by simp [x, MarkedNames.marks]))
  have hyT : y ∈ T.labels := by
    rw [hTreeLabels, C.fresh]
    exact Multiset.mem_add.mpr (Or.inl (by simp [y, MarkedNames.marks]))
  have hN : T.labels.Nodup := hV.unique
  obtain ⟨S, q, Q, U, V, hDecomp, hU, hVchild, hUV, hxU, hyV, hLevel⟩ :=
    CompactTree.splitPair_fork T hN hxT hyT hV.off
  have hz : B.z T = q := hLevel
  have hQn : (forestLabels Q).Nodup := by
    have h := hN
    rw [hDecomp, Spine.plug_labels] at h
    exact (Multiset.nodup_add.mp h).2.1
  have hxQ : x ∈ forestLabels Q := (CompactForest.label_mem_trees Q x).mpr ⟨U, hU, hxU⟩
  have hyQ : y ∈ forestLabels Q := (CompactForest.label_mem_trees Q y).mpr ⟨V, hVchild, hyV⟩
  have hSep : separatedAtFork x y Q := by
    apply sep_of_bad
    intro W hW hxy
    exact hUV ((CompactForest.unique_label_child hQn hU hW hxU hxy.1).trans
      (CompactForest.unique_label_child hQn hW hVchild hxy.2 hyV))
  have hStrict : StrictAt 0 (S.plug (.fork q Q)) := hDecomp ▸ hV.strict
  have hCutLt : S.cut 0 < q :=
    S.cut_lt_of_strict_plug_fork 0 q Q hStrict.2 (by
      intro hS
      subst hS
      exact hStrict.1 q Q rfl)
  have hSord : S.ordered 0 := S.ordered_of_strict_plug 0 (.fork q Q) hStrict.2 hStrict.1
  have hfocus := CompactTree.focus_facts F.label T ⟨F.stem, F.last⟩ F.focus
  have hAT : F.label ∈ T.labels := by
    rw [hfocus.1, Spine.plug_labels]
    exact Multiset.mem_add.mpr (Or.inr hfocus.2)
  have hAQ : F.label ∈ forestLabels Q := by
    by_contra hNot
    have hN' : (S.plug (.fork q Q)).labels.Nodup := hDecomp ▸ hN
    have hCross := S.sharedLevel_cross_le_cut 0 (.fork q Q) hSord hN' (x := x) (y := F.label)
      hxQ hNot (hDecomp ▸ hAT)
    have hL2 : q ≤ T.sharedLevel F.label x := hz ▸ hLate.2
    rw [CompactTree.sharedLevel_comm, hDecomp] at hL2
    exact absurd (hL2.trans hCross) (not_le.mpr hCutLt)
  have hfwd : T.forward 0 := Sites.forward 0 T (Deletion.from_strict hV.strict.2)
  have hRes := residual_square X.D X.ht.1 T F.label F.stem F.last F.focus S q Q hDecomp hfwd hN
    hAQ x y hxQ hyQ hSep
  have : IsProbabilityMeasure F.μ := anchoredLaw_probability X.D X.ht.1 F.stem
  have hPathPred := anchoredPredictor_eq_path X.D X.ht.1 q F.stem
  have hPredMem : MemLp (fun w : F.Ω => anchorPredictor X.D X.ht.1 q w.1.1) 2 F.μ :=
    MemLp.of_bound ((anchorPredictor_measurable X.D X.ht.1 q).comp
      measurable_fst.fst).aestronglyMeasurable 2
      (.of_forall fun w => anchorPredictor_bound X.D X.ht.1 q w.1.1)
  have hW (w : F.Ω) : F.W w = centeredDrawOverlap X.D q
      (anchoredSpins X.D F.stem F.last w x, anchoredSpins X.D F.stem F.last w y) := by
    simp only [MixFocus.W, markedFluctuation, hV.off, ↓reduceIte]
    rw [← hz]
    rfl
  show MemLp (fun w : F.Ω => centeredSelf X.D (B.z T) (standardSKMarkedCompression w.1)) 2 F.μ ∧
    (∫ w, (F.W w - centeredSelf X.D (B.z T) (standardSKMarkedCompression w.1))^2 ∂F.μ) ≤
      physicalThermalSquare X.D (B.z T)
  rw [hz]
  refine ⟨hPredMem.ae_eq hPathPred, le_of_eq ?_⟩
  rw [← hRes]
  apply integral_congr_ae
  filter_upwards [hPathPred] with w hw
  rw [hW w, ← hw]

end

end SKSharp.Lower.Proofs
