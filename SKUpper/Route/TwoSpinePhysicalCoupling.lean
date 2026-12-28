module
public import SKUpper.Route.ObservedTwoSpines
public import SKUpper.Assemblies.VI.ReservedNativeTriplePrefixV1
public import SKUpper.Definitions.Local.VI.ReservedReceivingV2
import all SKUpper.Assemblies.VI.ReservedNativeTriplePrefixV1
import all SKUpper.Assemblies.VI.ReservedClassSevenOverrunStateV4
import all SKUpper.W.K_5_3c_marginals_bd8a030d69d3.Main
import all SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Topology.UniformSpace.CompactConvergence
import QuantitativePaper.VectorTiltedBrownian

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped NNReal ENNReal Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace SKUpper.Route
open Marked

private abbrev ContinuousSample (D : Trial) :=
  ((Couplings D.N × ℝ) × (Fin D.N → C(ℝ≥0, ℝ))) × Fin (Fintype.card (Configuration D.N))

private def continuousSample (D : Trial) (x : Sample D) : ContinuousSample D :=
  ((x.1.1, fun i => ⟨fun t => Paper.canonicalBrownian t (x.1.2 i),
    Paper.continuous_canonicalBrownian (x.1.2 i)⟩), Fintype.equivFin _ x.2)

private def readContinuousSample (D : Trial) (z : ContinuousSample D) : Sample D :=
  ((z.1.1, fun i t => z.1.2 i t), (Fintype.equivFin _).symm z.2)

private theorem measurable_continuousSample (D : Trial) : Measurable (continuousSample D) := by
  refine (measurable_fst.fst.prodMk (Measurable.of_eval fun i => ?_)).prodMk
    ((measurable_of_finite _).comp measurable_snd)
  rw [ContinuousMap.measurable_iff_eval]
  exact fun t => (Paper.measurable_canonicalBrownian t).comp
    ((measurable_pi_apply i).comp measurable_fst.snd)

private theorem measurable_readContinuousSample (D : Trial) : Measurable (readContinuousSample D) := by
  have hEval (i : Fin D.N) (t : ℝ≥0) :
      Measurable (fun z : ContinuousSample D => z.1.2 i t) :=
    (ContinuousMap.measurable_eval (Y := ℝ) t).comp
      ((measurable_pi_apply i).comp measurable_fst.snd)
  have hSpin : Measurable (fun z : ContinuousSample D =>
      (Fintype.equivFin (Configuration D.N)).symm z.2) :=
    (measurable_of_finite (Fintype.equivFin (Configuration D.N)).symm).comp measurable_snd
  exact (measurable_fst.fst.prodMk (Measurable.of_eval fun i =>
    Measurable.of_eval (hEval i))).prodMk hSpin

private theorem physicalLaw_map_driver (D : Trial) :
    (physicalLaw D).map (fun z => z.1.2) = vectorBrownianMeasure D.N := by
  change (physicalLaw D).map (Prod.snd ∘ Prod.fst) = _
  unfold physicalLaw
  rw [← Measure.map_map measurable_snd measurable_fst,
    (measurePreserving_vectorMeasureSpinPathLaw_fst D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)).map_eq]
  exact (hasLaw_vectorBrownian_samples_tilted D.profile.val D.β (oldTime D)
    D.s (oldTimeBound D)).map_eq

private theorem physicalLaw_ae_driver_eval (D : Trial) (i : Fin D.N) (t : ℝ≥0) :
    ∀ᵐ x ∂physicalLaw D, Paper.canonicalBrownian t (x.1.2 i) = x.1.2 i t := by
  have h : ∀ᵐ w ∂Paper.canonicalBrownianMeasure, Paper.canonicalBrownian t w = w t :=
    (Paper.canonicalBrownian_ae_eq t).trans (brownian_ae_eq_preBrownian t)
  have hEval : Measurable (fun w : VectorBrownianSample D.N => w i) := measurable_pi_apply i
  have hDrv : Measurable (fun x : Sample D => x.1.2) := measurable_fst.snd
  have hm : (physicalLaw D).map (fun x : Sample D => x.1.2 i) = Paper.canonicalBrownianMeasure := by
    rw [show (fun x : Sample D => x.1.2 i) = (fun w : VectorBrownianSample D.N => w i) ∘
      (fun x : Sample D => x.1.2) from rfl, ← Measure.map_map hEval hDrv, physicalLaw_map_driver]
    exact (hasLaw_vectorBrownian_coordinate_sample i).map_eq
  exact ae_of_ae_map (hEval.comp hDrv).aemeasurable (hm.symm ▸ h)

private theorem map_readContinuousSample (D : Trial) :
    ((physicalLaw D).map (continuousSample D)).map (readContinuousSample D) = physicalLaw D := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hC := measurable_continuousSample D
  have hRead := measurable_readContinuousSample D
  rw [Measure.map_map hRead hC]
  let _ : IsProbabilityMeasure ((physicalLaw D).map (readContinuousSample D ∘ continuousSample D)) :=
    (Measure.isProbabilityMeasure_map_iff (hRead.comp hC).aemeasurable).2 inferInstance
  apply Measure.ext_prod₃'
  intro s t u hs ht hu
  rw [Measure.map_apply (hRead.comp hC) ((hs.prod ht).prod hu)]
  let e := MeasurableEquiv.piCurry (fun (_ : Fin D.N) (_ : ℝ≥0) => ℝ)
  have ht' : MeasurableSet (e ⁻¹' t) := ht.preimage e.measurable
  obtain ⟨J, B, hJ, hB⟩ := ht'.eq_preimage_restrict_countable
  have hDriver :
      ∀ᵐ x ∂physicalLaw D, ∀ ij ∈ J,
        Paper.canonicalBrownian ij.2 (x.1.2 ij.1) = x.1.2 ij.1 ij.2 :=
    (ae_ball_iff hJ).2 fun ij _ => physicalLaw_ae_driver_eval D ij.1 ij.2
  apply measure_congr
  filter_upwards [hDriver] with x hx
  have hRestrict :
      J.domRestrict (e.symm (fun i r => Paper.canonicalBrownian r (x.1.2 i))) =
        J.domRestrict (e.symm x.1.2) := by
    funext ij
    exact hx ij.val ij.property
  have hMem : (fun i r => Paper.canonicalBrownian r (x.1.2 i)) ∈ t ↔ x.1.2 ∈ t := by
    rw [← e.apply_symm_apply (fun i r => Paper.canonicalBrownian r (x.1.2 i)),
      ← e.apply_symm_apply x.1.2]
    change e.symm _ ∈ e ⁻¹' t ↔ e.symm _ ∈ e ⁻¹' t
    rw [hB]
    exact Iff.of_eq (congrArg (fun v => v ∈ B) hRestrict)
  simp only [mem_preimage, Function.comp_apply, mem_prod, readContinuousSample,
    continuousSample, ContinuousMap.coe_mk, Equiv.symm_apply_apply]
  exact propext (and_congr (and_congr_right fun _ => hMem) Iff.rfl)

section Completion

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
private def sampleGraph (μ : Measure A) (f : A → B) : Measure (B × A) :=
  μ.map (fun a => (f a, a))

private theorem sampleGraph_fst (μ : Measure A) {f : A → B} (hf : Measurable f) :
    (sampleGraph μ f).fst = μ.map f := by
  unfold sampleGraph Measure.fst
  rw [Measure.map_map measurable_fst (show Measurable (fun a => (f a, a)) from
    hf.prodMk measurable_id)]
  rfl

private theorem sampleGraph_snd (μ : Measure A) {f : A → B} (hf : Measurable f) :
    (sampleGraph μ f).snd = μ := by
  unfold sampleGraph Measure.snd
  rw [Measure.map_map measurable_snd (show Measurable (fun a => (f a, a)) from
    hf.prodMk measurable_id)]
  exact Measure.map_id

variable [StandardBorelSpace A] [Nonempty A]

private theorem condKernel_preimage (μ : Measure A) [IsProbabilityMeasure μ]
    {f : A → B} (hf : Measurable f) (S : Set B) (hS : MeasurableSet S) :
    letI : IsFiniteMeasure (sampleGraph μ f) := Measure.isFiniteMeasure_map _ _
    ∀ᵐ b ∂μ.map f, (sampleGraph μ f).condKernel b (f ⁻¹' S) =
      if b ∈ S then (1 : ℝ≥0∞) else 0 := by
  classical
  let γ := sampleGraph μ f
  let _ : IsFiniteMeasure γ := Measure.isFiniteMeasure_map _ _
  let κ := γ.condKernel
  let P := fun z : B × A => f z.2 ∈ S ↔ z.1 ∈ S
  have hP : MeasurableSet {z | P z} := by
    have h₁ : MeasurableSet ((fun z : B × A => f z.2) ⁻¹' S) :=
      (hf.comp measurable_snd) hS
    have h₂ : MeasurableSet ((Prod.fst : B × A → B) ⁻¹' S) := measurable_fst hS
    convert (h₁.inter h₂).union (h₁.compl.inter h₂.compl) using 1
    ext z
    simp only [P, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, mem_preimage]
    tauto
  have hγ : ∀ᵐ z ∂γ, P z :=
    (ae_map_iff (hf.prodMk measurable_id).aemeasurable hP).2
      (Filter.Eventually.of_forall fun _ => Iff.rfl)
  have hcond : ∀ᵐ b ∂μ.map f, ∀ᵐ a ∂κ b, f a ∈ S ↔ b ∈ S := by
    rw [← sampleGraph_fst μ hf, ← Measure.ae_compProd_iff hP]
    rwa [Measure.disintegrate γ κ]
  filter_upwards [hcond] with b hb
  change κ b (f ⁻¹' S) = _
  by_cases h : b ∈ S
  · rw [ite_eq_left h, ← measure_univ (μ := κ b)]
    apply measure_congr
    filter_upwards [hb] with a ha
    exact propext ⟨fun _ => mem_univ _, fun _ => ha.mpr h⟩
  · rw [ite_eq_right h, ← measure_empty (μ := κ b)]
    apply measure_congr
    filter_upwards [hb] with a ha
    exact propext ⟨fun ha' => (h (ha.mp ha')).elim, False.elim⟩

private theorem lift_measure_preserving_pair (μ : Measure A) [IsProbabilityMeasure μ]
    {f : A → B} (hf : Measurable f) (ν : Measure (B × B)) [IsProbabilityMeasure ν]
    (h₁ : ν.fst = μ.map f) (h₂ : ν.snd = μ.map f) :
    ∃ Q : ProbabilityMeasure (A × A),
      (Q : Measure (A × A)).fst = μ ∧ (Q : Measure (A × A)).snd = μ ∧
      (Q : Measure (A × A)).map (Prod.map f f) = ν := by
  classical
  let γ := sampleGraph μ f
  let _ : IsFiniteMeasure γ := Measure.isFiniteMeasure_map _ _
  let κ := γ.condKernel
  let κ₁ : Kernel (B × B) A := κ.comap Prod.fst measurable_fst
  let κ₂ : Kernel (B × B) A := κ.comap Prod.snd measurable_snd
  let η := κ₁ ×ₖ κ₂
  let Q : Measure (A × A) := η ∘ₘ ν
  let _ : IsProbabilityMeasure Q := by unfold Q η κ₁ κ₂; infer_instance
  have hκ : κ ∘ₘ (μ.map f) = μ := by
    rw [← sampleGraph_fst μ hf, ← Measure.snd_compProd, Measure.disintegrate γ κ,
      sampleGraph_snd μ hf]
  have hBind {g : B × B → B} (hg : Measurable g) (hSource : ν.map g = μ.map f) :
      κ.comap g hg ∘ₘ ν = μ := by
    rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
      Measure.deterministic_comp_eq_map hg, hSource]
    exact hκ
  have hfst : Q.fst = μ := by
    unfold Q Measure.fst
    rw [Measure.map_comp _ _ measurable_fst]
    rw [← Kernel.fst_eq, show η.fst = κ₁ from Kernel.fst_prod κ₁ κ₂]
    exact hBind measurable_fst h₁
  have hsnd : Q.snd = μ := by
    unfold Q Measure.snd
    rw [Measure.map_comp _ _ measurable_snd]
    rw [← Kernel.snd_eq, show η.snd = κ₂ from Kernel.snd_prod κ₁ κ₂]
    exact hBind measurable_snd h₂
  refine ⟨⟨Q, inferInstance⟩, hfst, hsnd, ?_⟩
  change Q.map (Prod.map f f) = ν
  let _ : IsProbabilityMeasure (Q.map (Prod.map f f)) :=
    (Measure.isProbabilityMeasure_map_iff (hf.prodMap hf).aemeasurable).2 inferInstance
  apply Measure.ext_prod
  intro S T hS hT
  have hRect : (Prod.map f f) ⁻¹' (S ×ˢ T) = (f ⁻¹' S) ×ˢ (f ⁻¹' T) := rfl
  rw [Measure.map_apply (hf.prodMap hf) (hS.prod hT), hRect,
    show Q = η ∘ₘ ν from rfl,
    Measure.bind_apply ((hf hS).prod (hf hT)) η.aemeasurable,
    ← lintegral_indicator_one (hS.prod hT)]
  apply lintegral_congr_ae
  have hLeft := ae_of_ae_map (μ := ν) measurable_fst.aemeasurable
    (h₁.symm ▸ condKernel_preimage μ hf S hS)
  have hRight := ae_of_ae_map (μ := ν) measurable_snd.aemeasurable
    (h₂.symm ▸ condKernel_preimage μ hf T hT)
  filter_upwards [hLeft, hRight] with b hb hc
  change κ b.1 (f ⁻¹' S) = _ at hb
  change κ b.2 (f ⁻¹' T) = _ at hc
  rw [show η b = (κ b.1).prod (κ b.2) from Kernel.prod_apply _ _ _,
    Measure.prod_prod, hb, hc]
  by_cases hBS : b.1 ∈ S <;> by_cases hBT : b.2 ∈ T <;>
    simp [Set.indicator, Set.mem_prod, hBS, hBT]

end Completion

theorem exists_completePhysicalCoupling (D : Trial)
    {B : Type} [MeasurableSpace B] {f : Sample D → B} (hf : Measurable f)
    (ν : Measure (B × B)) [IsProbabilityMeasure ν]
    (h₁ : ν.fst = (physicalLaw D).map f) (h₂ : ν.snd = (physicalLaw D).map f) :
    ∃ Q : ProbabilityMeasure (Sample D × Sample D),
      (Q : Measure (Sample D × Sample D)).map Prod.fst = physicalLaw D ∧
      (Q : Measure (Sample D × Sample D)).map Prod.snd = physicalLaw D ∧
      (Q : Measure (Sample D × Sample D)).map (Prod.map f f) = ν := by
  let μ := (physicalLaw D).map (continuousSample D)
  let r := readContinuousSample D
  let hr := measurable_readContinuousSample D
  have hPhysical : μ.map r = physicalLaw D := map_readContinuousSample D
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_continuousSample D).aemeasurable).2 inferInstance
  let _ : StandardBorelSpace (Couplings D.N) := by infer_instance
  let _ : StandardBorelSpace (Fin D.N → C(ℝ≥0, ℝ)) := by infer_instance
  let _ : StandardBorelSpace (ContinuousSample D) := StandardBorelSpace.prod
  let _ : Nonempty (ContinuousSample D) := ⟨continuousSample D 0⟩
  have hMap : μ.map (f ∘ r) = (physicalLaw D).map f := by
    rw [← Measure.map_map hf hr, hPhysical]
  obtain ⟨P, hP₁, hP₂, hP⟩ :=
    lift_measure_preserving_pair μ (hf.comp hr) ν (h₁.trans hMap.symm) (h₂.trans hMap.symm)
  let Q := (P : Measure (ContinuousSample D × ContinuousSample D)).map (Prod.map r r)
  let hR := hr.prodMap hr
  let _ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  refine ⟨⟨Q, inferInstance⟩, ?_, ?_, ?_⟩
  · change Q.map Prod.fst = _
    rw [Measure.map_map measurable_fst hR]
    change (P : Measure (ContinuousSample D × ContinuousSample D)).map (r ∘ Prod.fst) = _
    rw [← Measure.map_map hr measurable_fst, ← Measure.fst, hP₁, hPhysical]
  · change Q.map Prod.snd = _
    rw [Measure.map_map measurable_snd hR]
    change (P : Measure (ContinuousSample D × ContinuousSample D)).map (r ∘ Prod.snd) = _
    rw [← Measure.map_map hr measurable_snd, ← Measure.snd, hP₂, hPhysical]
  · change Q.map (Prod.map f f) = _
    rw [Measure.map_map (hf.prodMap hf) hR]
    exact hP

def physicalObservedPath (D : Trial) (x : Sample D) : ObservedPrefixState D.N :=
  (x.1.1.1, fun t => (physicalLawForkEntrance D t x).2)

theorem measurable_physicalObservedPath (D : Trial) : Measurable (physicalObservedPath D) :=
  measurable_fst.fst.fst.prodMk
    (Measurable.of_eval fun t => (measurable_physicalLawForkEntrance D t).snd)

private def readObservedTimes {m : ℕ} (S : Finset Level) (z : ObservedPrefixState m) :
    Couplings m × (S → Fin m → ℝ) :=
  (z.1, fun t => z.2 t.val)

private theorem measurable_readObservedTimes {m : ℕ} (S : Finset Level) :
    Measurable (readObservedTimes (m := m) S) :=
  measurable_fst.prodMk (Measurable.of_eval fun t =>
    (measurable_pi_apply t.val).comp measurable_snd)

private def readObservedTimesAnd {m : ℕ} (S : Finset Level) (p : Level)
    (z : ObservedPrefixState m) : (Couplings m × (S → Fin m → ℝ)) × (Fin m → ℝ) :=
  (readObservedTimes S z, z.2 p)

private theorem measurable_readObservedTimesAnd {m : ℕ} (S : Finset Level) (p : Level) :
    Measurable (readObservedTimesAnd (m := m) S p) :=
  (measurable_readObservedTimes S).prodMk ((measurable_pi_apply p).comp measurable_snd)

private theorem physicalObservedTime_step {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {a b : Level} (hab : a ≤ b)
    (S : Finset Level) (hS : ∀ t ∈ S, t ≤ a) :
    (physicalLaw D).map (fun x =>
      (readObservedTimesAnd S a (physicalObservedPath D x), (physicalObservedPath D x).2 b)) =
      ((physicalLaw D).map (readObservedTimesAnd S a ∘ physicalObservedPath D)).bind
        (fun z => (edgeEndpoint (physicalRow D) z.1.1 a b z.2).map (Prod.mk z)) := by
  let P := disorderLaw D
  let pField (t : Level) (w : VectorDisorderBrownianSample D.N) : Fin D.N → ℝ :=
    WithLp.ofLp (jointState D t w).2
  let Y := fun w : VectorDisorderBrownianSample D.N =>
    ((fun t : S => pField t.val w), jointState D a w)
  let F : Kernel ((S → Fin D.N → ℝ) × VectorState D.N) (VectorState D.N) :=
    (transition D a b).comap Prod.snd measurable_snd
  let readEarlier : ((S → Fin D.N → ℝ) × VectorState D.N) → _ :=
    fun z => ((z.2.1.1, z.1), WithLp.ofLp z.2.2)
  let readField : VectorState D.N → (Fin D.N → ℝ) := fun z => WithLp.ofLp z.2
  let E : ((Couplings D.N × (S → Fin D.N → ℝ)) × (Fin D.N → ℝ)) → Measure (Fin D.N → ℝ) :=
    fun z => edgeEndpoint (physicalRow D) z.1.1 a b z.2
  have hfield : Measurable readField := (WithLp.measurable_ofLp 2 _).comp measurable_snd
  have hread : Measurable readEarlier :=
    (measurable_snd.fst.fst.prodMk measurable_fst).prodMk (hfield.comp measurable_snd)
  have hY : Measurable[vectorBrownianFiltration D.N (a : ℝ).toNNReal] Y := by
    let _ : MeasurableSpace (VectorDisorderBrownianSample D.N) :=
      vectorBrownianFiltration D.N (a : ℝ).toNNReal
    refine (Measurable.of_eval fun t => ?_).prodMk (adapted_jointState D a)
    exact (((WithLp.measurable_ofLp 2 _).comp (adapted_jointState D t.val).snd).mono
      ((vectorBrownianFiltration D.N).mono (Real.toNNReal_le_toNNReal (hS t.val t.property))) le_rfl)
  have hYm : Measurable Y := hY.mono ((vectorBrownianFiltration D.N).le _) le_rfl
  have hF : IsMarkovKernel F := by
    have : IsMarkovKernel (transition D a b) :=
      isMarkovKernel_independentNoiseKernel _ _ (measurable_advance D a b)
    dsimp only [F]
    infer_instance
  have hE : Measurable E :=
    (Marked.measurable_edgeEndpoint (physicalRow D)
      (fun i => ((physicalSourceRow_admissible D).2.2.2 i).2.1.measurable)).comp
      (measurable_fst.fst.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))
  have hEP (z) : IsProbabilityMeasure (E z) :=
    ((Marked.normalizedRowLawsV3.2.2 _ (physicalRow D) (physicalSourceRow_admissible D)).2
      z.1.1 a b z.2 hab).1
  have hfiber (z) : (F z).map readField = E (readEarlier z) := by
    have ha : Measurable (fun W : VectorWienerPath D.N => advance D a b (z.2, W)) :=
      (measurable_advance D a b).comp measurable_prodMk_left
    change (independentNoiseKernel (vectorWienerMeasure D.N) (advance D a b) z.2).map readField = _
    rw [independentNoiseKernel_apply _ _ (measurable_advance D a b), Measure.map_map hfield ha]
    rw [show readField ∘ (fun W => advance D a b (z.2,W)) =
      physicalNativeEdgeField D z.2.1.1 a b (WithLp.ofLp z.2.2) from
      funext (restart_diagonalV4 D hab z.2)]
    exact (physicalSourceNativeEdgeV3 D K tag domain z.2.1.1 a b (WithLp.ofLp z.2.2) hab).symm
  have hfst : (physicalLaw D).map (Prod.fst : Sample D → _) = P :=
    (measurePreserving_vectorMeasureSpinPathLaw_fst D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)).map_eq
  have hJoint : P.map (fun w => (Y w, jointState D b w)) = (P.map Y) ⊗ₘ F :=
    restart_joint D a b hab Y hY Prod.snd measurable_snd (fun _ => rfl)
  have hQ : (P.map Y).map readEarlier =
      (physicalLaw D).map (readObservedTimesAnd S a ∘ physicalObservedPath D) := by
    rw [Measure.map_map hread hYm, ← hfst, Measure.map_map (hread.comp hYm) measurable_fst]
    rfl
  let _ : IsProbabilityMeasure P :=
    vectorMeasureDisorderTilt_probability _ _ _ _ (oldTimeBound D)
  let _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).mpr inferInstance
  let hb := hYm.prodMk (measurable_jointState D b)
  change (physicalLaw D).map (((Prod.map readEarlier readField) ∘
    (fun w => (Y w, jointState D b w))) ∘ Prod.fst) = _
  rw [← Measure.map_map ((hread.prodMap hfield).comp hb) measurable_fst, hfst,
    ← Measure.map_map (hread.prodMap hfield) hb, hJoint, measure_compProd_eq_bind_record,
    map_bind_record _ F E readEarlier readField hread hfield
      F.measurable hE (fun _ => inferInstance) hEP hfiber, hQ]

private theorem physicalObservedTimes_law {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (S : Finset Level) (p : Level) (hS : ∀ t ∈ S, t ≤ p) :
    (physicalLaw D).map (readObservedTimesAnd S p ∘ physicalObservedPath D) =
      (rowSpineLaw (physicalRow D) p).map (readObservedTimesAnd S p) := by
  let R := physicalRow D
  let hR := physicalSourceRow_admissible D
  induction S using Finset.induction_on_max generalizing p with
  | empty =>
    let addEmpty : (Couplings D.N × (Fin D.N → ℝ)) →
        (Couplings D.N × ((∅ : Finset Level) → Fin D.N → ℝ)) × (Fin D.N → ℝ) :=
      fun z => ((z.1, fun t => (Finset.notMem_empty t.val t.property).elim), z.2)
    have hAdd : Measurable addEmpty :=
      (measurable_fst.prodMk (Measurable.of_eval fun t =>
        (Finset.notMem_empty t.val t.property).elim)).prodMk measurable_snd
    have hPhys : readObservedTimesAnd (m := D.N) ∅ p ∘ physicalObservedPath D =
        addEmpty ∘ physicalLawForkEntrance D p := by
      funext z
      refine Prod.ext (Prod.ext rfl ?_) rfl
      funext t
      exact (Finset.notMem_empty t.val t.property).elim
    have hRow : readObservedTimesAnd (m := D.N) ∅ p =
        addEmpty ∘ (fun z : ObservedPrefixState D.N => (z.1,z.2 p)) := by
      funext z
      refine Prod.ext (Prod.ext rfl ?_) rfl
      funext t
      exact (Finset.notMem_empty t.val t.property).elim
    rw [hPhys, hRow, ← Measure.map_map hAdd (measurable_physicalLawForkEntrance D p),
      ← Measure.map_map hAdd (measurable_fst.prodMk ((measurable_pi_apply p).comp measurable_snd)),
      physicalNativeForkState_eq_physicalLaw_map, rowSpineLaw_map_entrance D p,
      physicalSourceForkState_eq_native_of_edge physicalSourceNativeEdgeV3 D K tag domain p]
  | insert a S hlt ih =>
    have hap : a ≤ p := hS a (Finset.mem_insert_self _ _)
    let record := readObservedTimesAnd (m := D.N) S a
    let decode : ((Couplings D.N × (S → Fin D.N → ℝ)) × (Fin D.N → ℝ)) →
        Couplings D.N × (Fin D.N → ℝ) :=
      fun z => (z.1.1, z.2)
    have hPreserve (z : ObservedPrefixState D.N) (w : VectorBrownianSample D.N) :
        record (sampleObservedPrefix R a p z w) = record z := by
      refine Prod.ext (Prod.ext rfl ?_) (preserve_observedField R le_rfl z w)
      funext t
      exact preserve_observedField R (hlt t.val t.property).le z w
    have hRow := rowSpineLaw_map_step R hR hap decode
      (measurable_fst.fst.prodMk measurable_snd) record (measurable_readObservedTimesAnd S a)
      (fun _ => rfl) hPreserve
    have hPhys := physicalObservedTime_step domain hap S (fun t ht => (hlt t ht).le)
    have hStep :
        (physicalLaw D).map (fun x =>
          (record (physicalObservedPath D x), (physicalObservedPath D x).2 p)) =
          (rowSpineLaw R p).map (fun z => (record z, z.2 p)) := by
      rw [hPhys, hRow, ih a (fun t ht => (hlt t ht).le)]
    let insertTime :
        (((Couplings D.N × (S → Fin D.N → ℝ)) × (Fin D.N → ℝ)) × (Fin D.N → ℝ)) →
          (Couplings D.N × (↥(insert a S : Finset Level) → Fin D.N → ℝ)) × (Fin D.N → ℝ) :=
      fun z => ((z.1.1.1, fun t =>
        if h : t.val = a then z.1.2 else z.1.1.2 ⟨t.val,
          Finset.mem_of_mem_insert_of_ne t.property h⟩), z.2)
    have hInsert : Measurable insertTime := by
      apply Measurable.prodMk _ measurable_snd
      apply Measurable.prodMk measurable_fst.fst.fst
      apply Measurable.of_eval
      intro t
      by_cases h : t.val = a
      · simpa only [h, dite_true, insertTime] using measurable_fst.snd
      · simp only [h, dite_false]
        exact Measurable.eval (a := (⟨t.val, Finset.mem_of_mem_insert_of_ne t.property h⟩ : S))
          measurable_fst.fst.snd
    have hRec : Measurable (fun z : ObservedPrefixState D.N => (record z, z.2 p)) :=
      (measurable_readObservedTimesAnd S a).prodMk ((measurable_pi_apply p).comp measurable_snd)
    have hAt (z : ObservedPrefixState D.N) :
        insertTime (record z, z.2 p) = readObservedTimesAnd (insert a S) p z := by
      refine Prod.ext (Prod.ext rfl ?_) rfl
      funext t
      change (if h : t.val = a then z.2 a else z.2 t.val) = z.2 t.val
      split
      · rename_i h
        rw [h]
      · rfl
    have hComp : Measurable (fun x : Sample D =>
        (record (physicalObservedPath D x), (physicalObservedPath D x).2 p)) :=
      hRec.comp (measurable_physicalObservedPath D)
    have hh := congrArg (fun μ => μ.map insertTime) hStep
    rw [Measure.map_map hInsert hComp, Measure.map_map hInsert hRec] at hh
    rw [show insertTime ∘ (fun x : Sample D =>
      (record (physicalObservedPath D x), (physicalObservedPath D x).2 p)) =
        readObservedTimesAnd (insert a S) p ∘ physicalObservedPath D from
      funext (fun x => hAt (physicalObservedPath D x)),
      show insertTime ∘ (fun z => (record z, z.2 p)) =
        readObservedTimesAnd (insert a S) p from funext hAt] at hh
    exact hh

theorem physicalLaw_map_observedPath {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) :
    (physicalLaw D).map (physicalObservedPath D) =
      (rowRoot (physicalRow D)).bind (fun g => rowObservedPrefixKernel (physicalRow D) 0 1 (g,0)) := by
  let f := physicalObservedPath D
  let hF := measurable_physicalObservedPath D
  let μ := (physicalLaw D).map f
  let ν := rowSpineLaw (physicalRow D) 1
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  change μ = ν
  have hFinite (S : Finset Level) : μ.map (readObservedTimes S) = ν.map (readObservedTimes S) := by
    have hh := congrArg (fun ρ => ρ.map Prod.fst)
      (physicalObservedTimes_law domain S 1 (fun t _ => t.property.2))
    rw [Measure.map_map measurable_fst ((measurable_readObservedTimesAnd S 1).comp hF),
      Measure.map_map measurable_fst (measurable_readObservedTimesAnd S 1)] at hh
    change (physicalLaw D).map (readObservedTimes S ∘ f) = _ at hh
    rw [← Measure.map_map (measurable_readObservedTimes S) hF] at hh
    exact hh
  apply Measure.ext_prod
  intro A B hA hB
  let restrictField (ρ : Measure (ObservedPrefixState D.N)) :=
    (ρ.restrict (Prod.fst ⁻¹' A)).map Prod.snd
  have hRect (ρ : Measure (ObservedPrefixState D.N)) {B : Set (Level → Fin D.N → ℝ)}
      (hB : MeasurableSet B) :
      restrictField ρ B = ρ (A ×ˢ B) := by
    rw [show restrictField ρ B = (ρ.restrict (Prod.fst ⁻¹' A)).map Prod.snd B from rfl,
      Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)]
    congr 1
    ext x
    exact and_comm
  have hCylinder (S : Finset Level) (C : Set (S → Fin D.N → ℝ)) (hC : MeasurableSet C) :
      restrictField μ (cylinder S C) = restrictField ν (cylinder S C) := by
    rw [hRect μ (hC.cylinder S), hRect ν (hC.cylinder S)]
    have hh := congrArg (fun ρ : Measure (Couplings D.N × (S → Fin D.N → ℝ)) => ρ (A ×ˢ C))
      (hFinite S)
    rw [Measure.map_apply (measurable_readObservedTimes S) (hA.prod hC),
      Measure.map_apply (measurable_readObservedTimes S) (hA.prod hC)] at hh
    exact hh
  have hEq : restrictField μ = restrictField ν := by
    let _ : IsFiniteMeasure (restrictField μ) := Measure.isFiniteMeasure_map _ _
    apply ext_of_generate_finite (measurableCylinders (fun _ : Level => Fin D.N → ℝ))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    · intro E hE
      obtain ⟨S, C, hC, rfl⟩ := (mem_measurableCylinders E).mp hE
      exact hCylinder S C hC
    · simpa only [cylinder_univ] using
        hCylinder (∅ : Finset Level) univ MeasurableSet.univ
  rw [← hRect μ hB, ← hRect ν hB, hEq]

def rawTwoPhysicalSpines {d : ℕ} (D : Trial) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (i j : SpinAddress T) (z : RawSample D.N T) :
    ObservedPrefixState D.N × ObservedPrefixState D.N :=
  ((z.1, fieldAlong (physicalRow D) q T i 0 z.2),
   (z.1, fieldAlong (physicalRow D) q T j 0 z.2))

theorem exists_rawTwoSpinePhysicalCoupling {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {d : ℕ}
    (q : ℕ → Level) (h₁ : q 0 = 1) (hq : Antitone q) (h₀ : q d = 0)
    (T : FiniteTerminalGenealogy d) (i j : SpinAddress T) :
    ∃ Q : ProbabilityMeasure (Sample D × Sample D),
      (Q : Measure (Sample D × Sample D)).map Prod.fst = physicalLaw D ∧
      (Q : Measure (Sample D × Sample D)).map Prod.snd = physicalLaw D ∧
      (Q : Measure (Sample D × Sample D)).map (Prod.map (physicalObservedPath D)
        (physicalObservedPath D)) =
          (rawLaw (physicalRow D) q T).map (rawTwoPhysicalSpines D q T i j) := by
  let R := physicalRow D
  let hR := physicalSourceRow_admissible D
  let read := rawTwoPhysicalSpines D q T i j
  let μ := rawLaw R q T
  let ν := μ.map read
  have hOne (k : SpinAddress T) :
      Measurable (fun z : RawSample D.N T => (z.1, fieldAlong R q T k 0 z.2)) :=
    measurable_fst.prodMk (Measurable.of_eval fun t =>
      (measurable_fieldAlong R q T k t).comp (measurable_const.prodMk measurable_snd))
  have hRead : Measurable read := (hOne i).prodMk (hOne j)
  let _ : IsProbabilityMeasure μ :=
    (normalizedRowLawsV3.1 D.N R hR).2.2.2.2.2.2.2 d q T h₁ hq h₀
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hRead.aemeasurable).2 inferInstance
  have hν₁ : ν.fst = (physicalLaw D).map (physicalObservedPath D) := by
    unfold ν Measure.fst
    rw [Measure.map_map measurable_fst hRead, physicalLaw_map_observedPath domain]
    exact rawLaw_map_observedSpine R hR q h₁ hq h₀ T i
  have hν₂ : ν.snd = (physicalLaw D).map (physicalObservedPath D) := by
    unfold ν Measure.snd
    rw [Measure.map_map measurable_snd hRead, physicalLaw_map_observedPath domain]
    exact rawLaw_map_observedSpine R hR q h₁ hq h₀ T j
  exact exists_completePhysicalCoupling D (measurable_physicalObservedPath D) ν hν₁ hν₂

theorem exists_reservedMovingTests_from_twoSpines {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {d : ℕ}
    (q : ℕ → Level) (h₁ : q 0 = 1) (hq : Antitone q) (h₀ : q d = 0)
    (T : FiniteTerminalGenealogy d) (i j : SpinAddress T) (a : ℝ)
    {I : Type} [MeasurableSpace I] (original : I → Level × Level)
    (o : I → Level) (ho : Measurable o) :
    ∃ (Q : ProbabilityMeasure (Sample D × Sample D))
      (tests : ReservedMovingTestsV2 D a (Q : Measure (Sample D × Sample D)) original
        (fun y x => reservedCenteredExterior D a (original y).2 (o y) x.1)
        (fun w x => centeredSelf D (freeQuantile D w) x.2)),
      (Q : Measure (Sample D × Sample D)).map
        (fun x => (physicalObservedPath D (tests.originalSample x),
          physicalObservedPath D (tests.freshSample x))) =
        ((rowRoot (physicalRow D)).bind (fun g =>
          rowObservedPrefixKernel (physicalRow D) 0 1 (g,0))) ⊗ₘ
          rowObservedPrefixKernel (physicalRow D) (q (observationCommonLevel T i j)) 1 := by
  obtain ⟨Q, hQ₁, hQ₂, hQ⟩ := exists_rawTwoSpinePhysicalCoupling domain q h₁ hq h₀ T i j
  refine ⟨Q, ⟨o, Prod.fst, Prod.snd, ho, ⟨measurable_fst, hQ₁⟩,
    ⟨measurable_snd, hQ₂⟩, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  change (Q : Measure (Sample D × Sample D)).map (Prod.map (physicalObservedPath D)
    (physicalObservedPath D)) = _
  rw [hQ]
  exact rawLaw_map_twoObservedSpines (physicalRow D) (physicalSourceRow_admissible D) q h₁ hq h₀ T i j

end SKUpper.Route
