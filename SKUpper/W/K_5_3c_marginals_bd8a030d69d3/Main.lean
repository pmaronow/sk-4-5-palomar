module
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Native.Interpolation
public import SKUpper.Statements.II.TwoChildResidual

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped ENNReal NNReal

noncomputable section
namespace SKUpper

private abbrev disorderLaw (D : Trial) :=
  vectorMeasureDisorderTilt (n := D.N) D.profile.val D.β (oldTime D) D.s

private instance (D : Trial) : IsProbabilityMeasure (disorderLaw D) :=
  vectorMeasureDisorderTilt_probability _ _ _ _ (oldTimeBound D)

private instance (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability _ _ _ _ (oldTimeBound D)

private abbrev jointState (D : Trial) (q : Level) :=
  vectorMeasureJointState (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
    (q : ℝ).toNNReal

private theorem measurable_jointState (D : Trial) (q : Level) : Measurable (jointState D q) :=
  measurable_vectorMeasureJointState _ _ _ _ _

private theorem adapted_jointState (D : Trial) (q : Level) :
    Measurable[vectorBrownianFiltration D.N (q : ℝ).toNNReal] (jointState D q) :=
  adapted_vectorMeasureJointState _ _ _ _ _

private def advance (D : Trial) (q r : Level)
    (z : VectorState D.N × VectorWienerPath D.N) : VectorState D.N :=
  (z.1.1, vectorNoiseRestartStatePath
    (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) q z ((r : ℝ) - q))

private theorem measurable_advance (D : Trial) (q r : Level) :
    Measurable (advance D q r) :=
  measurable_fst.fst.prodMk
    ((measurable_uncurry_vectorNoiseRestartStatePath _ _ q).comp
      (measurable_const.prodMk measurable_id))

private abbrev transition (D : Trial) (q r : Level) : Kernel (VectorState D.N) (VectorState D.N) :=
  independentNoiseKernel (vectorWienerMeasure D.N) (advance D q r)

private instance (D : Trial) (q r : Level) : IsMarkovKernel (transition D q r) :=
  isMarkovKernel_independentNoiseKernel _ _ (measurable_advance D q r)

private theorem advance_future (D : Trial) (q r : Level) (hqr : q ≤ r)
    (w : VectorDisorderBrownianSample D.N) :
    advance D q r (jointState D q w, vectorFutureBrownianPath (q : ℝ).toNNReal w) =
      jointState D r w := by
  let dt : ℝ≥0 := ((r : ℝ) - q).toNNReal
  have hdt : (dt : ℝ) = (r : ℝ) - q :=
    Real.coe_toNNReal _ (sub_nonneg.mpr (show (q : ℝ) ≤ (r : ℝ) from hqr))
  have hbound : dt ≤ vectorRestartHorizon q := by
    apply NNReal.coe_le_coe.mp
    rw [hdt, vectorRestartHorizon, Real.coe_toNNReal _ (sub_nonneg.mpr q.property.2)]
    exact sub_le_sub_right r.property.2 _
  have htime : (q : ℝ).toNNReal + dt = (r : ℝ).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, Real.coe_toNNReal _ q.property.1, hdt,
      Real.coe_toNNReal _ r.property.1]
    ring
  have h := vectorAdditiveState_restart
    (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) 0 q w dt hbound
  rw [htime, hdt] at h
  exact congrArg (Prod.mk w.1) h.symm

private theorem past_future_law (D : Trial) (q : Level) {A : Type*} [MeasurableSpace A]
    (Y : VectorDisorderBrownianSample D.N → A)
    (hY : Measurable[vectorBrownianFiltration D.N (q : ℝ).toNNReal] Y)
    (f : A → VectorState D.N) (hf : Measurable f)
    (hstate : ∀ w, f (Y w) = jointState D q w) :
    (disorderLaw D).map (fun w => (Y w, vectorFutureBrownianPath (q : ℝ).toNNReal w)) =
      ((disorderLaw D).map Y).prod (vectorWienerMeasure D.N) := by
  let P := vectorDisorderBrownianMeasure D.N
  let W := vectorFutureBrownianPath (n := D.N) (q : ℝ).toNNReal
  let weight : A → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (vectorMeasureOuterWeight D.profile.val D.β (oldTime D) D.s (f y).1)
  have hw : Measurable weight :=
    ((measurable_vectorMeasureOuterWeight _ _ _ _ (oldTimeBound D)).comp hf.fst).ennreal_ofReal
  have hm := hY.mono ((vectorBrownianFiltration D.N).le _) le_rfl
  have hW : Measurable W := measurable_vectorFutureBrownianPath _
  have htilt : disorderLaw D = P.withDensity (fun w => weight (Y w)) := by
    unfold disorderLaw vectorMeasureDisorderTilt
    congr 1
    funext w
    dsimp only [weight]
    rw [hstate w]
    rfl
  have hbase : P.map (fun w => (Y w, W w)) = (P.map Y).prod (vectorWienerMeasure D.N) := by
    rw [(indep_vectorFutureBrownianPath_known _ Y hY).symm.map_prod_eq_prod_map_map
      hm.aemeasurable hW.aemeasurable, (hasLaw_vectorFutureBrownianPath (n := D.N) _).map_eq]
  change (disorderLaw D).map (fun w => (Y w, W w)) = _
  rw [htilt, map_withDensity_pullback P Y hm weight hw, prod_withDensity_left hw]
  rw [map_withDensity_pullback P (fun w => (Y w, W w)) (hm.prodMk hW)
    (fun z => weight z.1) (hw.comp measurable_fst), hbase]

private theorem restart_joint (D : Trial) (q r : Level) (hqr : q ≤ r)
    {A : Type*} [MeasurableSpace A] (Y : VectorDisorderBrownianSample D.N → A)
    (hY : Measurable[vectorBrownianFiltration D.N (q : ℝ).toNNReal] Y)
    (f : A → VectorState D.N) (hf : Measurable f)
    (hstate : ∀ w, f (Y w) = jointState D q w) :
    (disorderLaw D).map (fun w => (Y w, jointState D r w)) =
      ((disorderLaw D).map Y) ⊗ₘ (transition D q r).comap f hf := by
  let advanceFrom : A × VectorWienerPath D.N → VectorState D.N :=
    fun z => advance D q r (f z.1, z.2)
  have hAdvance : Measurable advanceFrom :=
    (measurable_advance D q r).comp ((hf.comp measurable_fst).prodMk measurable_snd)
  have hm := hY.mono ((vectorBrownianFiltration D.N).le _) le_rfl
  have : IsProbabilityMeasure ((disorderLaw D).map Y) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hk : independentNoiseKernel (vectorWienerMeasure D.N) advanceFrom =
      (transition D q r).comap f hf := by
    ext y S hS
    rw [Kernel.comap_apply, independentNoiseKernel_apply _ _ hAdvance,
      independentNoiseKernel_apply _ _ (measurable_advance D q r)]
  rw [← hk, ← independentNoiseKernel_joint_law _ _ _ hAdvance,
    ← past_future_law D q Y hY f hf hstate,
    Measure.map_map (measurable_fst.prodMk hAdvance)
      (hm.prodMk (measurable_vectorFutureBrownianPath _))]
  congr 1
  funext w
  change (Y w, jointState D r w) =
    (Y w, advance D q r (f (Y w), vectorFutureBrownianPath (q : ℝ).toNNReal w))
  rw [hstate w, advance_future D q r hqr]

private abbrev terminalGibbs (D : Trial) : Kernel (VectorState D.N) (Configuration D.N) :=
  terminalSpinKernel (fun z => vectorTerminalExponent D.N D.β (oldTime D) z.1 z.2)
    (measurable_vectorTerminalExponent_state D.N D.β (oldTime D))

private abbrev endpoint (D : Trial) (q : Level) : Kernel (VectorState D.N) (Configuration D.N) :=
  cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q

private theorem endpoint_eq (D : Trial) (q : Level) :
    endpoint D q = terminalGibbs D ∘ₖ transition D q 1 := rfl

private theorem map_drop_middle {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (P : Measure A) [SFinite P] (K : Kernel A B) [IsSFiniteKernel K]
    (L : Kernel B C) [IsSFiniteKernel L] :
    (P ⊗ₘ K ⊗ₘ L.prodMkLeft A).map (fun z => (z.1.1, z.2)) = P ⊗ₘ (L ∘ₖ K) := by
  let assoc : (A × B) × C ≃ᵐ A × (B × C) := MeasurableEquiv.prodAssoc
  have hm : Measurable (Prod.map (id : A → A) (Prod.snd : B × C → C)) :=
    measurable_id.prodMap measurable_snd
  change (P ⊗ₘ K ⊗ₘ L.prodMkLeft A).map (Prod.map id Prod.snd ∘ assoc) = _
  rw [← Measure.map_map hm assoc.measurable, Measure.compProd_assoc',
    ← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, Kernel.snd_compProd_prodMkLeft]

private theorem marked_joint (D : Trial) (r : Level)
    {A : Type*} [MeasurableSpace A] (Y : VectorDisorderBrownianSample D.N → A)
    (hY : Measurable[vectorBrownianFiltration D.N (r : ℝ).toNNReal] Y)
    (f : A → VectorState D.N) (hf : Measurable f)
    (hstate : ∀ w, f (Y w) = jointState D r w) :
    (physicalLaw D).map (fun z => (Y z.1, z.2)) =
      ((disorderLaw D).map Y) ⊗ₘ (endpoint D r).comap f hf := by
  let history := fun w => (Y w, jointState D 1 w)
  have hm := hY.mono ((vectorBrownianFiltration D.N).le _) le_rfl
  have hhistory : Measurable history := hm.prodMk (measurable_jointState D 1)
  have hmarked : Measurable (fun z : Sample D => (history z.1, z.2)) :=
    (hhistory.comp measurable_fst).prodMk measurable_snd
  have htransport : (physicalLaw D).map (fun z => (history z.1, z.2)) =
      ((disorderLaw D).map history) ⊗ₘ (terminalGibbs D).prodMkLeft A := by
    have h := compProd_comap_map_history (disorderLaw D) history hhistory
      ((terminalGibbs D).prodMkLeft A)
    have hone : ((1 : Level) : ℝ).toNNReal = 1 := Real.toNNReal_one
    have hk : ((terminalGibbs D).prodMkLeft A).comap history hhistory =
        (terminalGibbs D).comap (vectorMeasureJointState D.profile.val D.β
          (oldTime D) (oldTimeBound D) 1) (measurable_vectorMeasureJointState _ _ _ _ _) := by
      ext1 w
      simp only [Kernel.comap_apply, Kernel.prodMkLeft_apply, history, jointState, hone]
    rw [hk] at h
    exact h
  let forgetState : (A × VectorState D.N) × Configuration D.N → A × Configuration D.N :=
    fun z => (z.1.1, z.2)
  have hforget : Measurable forgetState := measurable_fst.fst.prodMk measurable_snd
  have h := congrArg (Measure.map forgetState) htransport
  have hrestart : (disorderLaw D).map history =
      ((disorderLaw D).map Y) ⊗ₘ (transition D r 1).comap f hf :=
    restart_joint D r 1 r.property.2 Y hY f hf hstate
  rw [Measure.map_map hforget hmarked, hrestart, map_drop_middle] at h
  rw [endpoint_eq, ← Kernel.comp_deterministic_eq_comap, Kernel.comp_assoc,
    Kernel.comp_deterministic_eq_comap]
  exact h

private abbrev stateBranch (D : Trial) (q r : Level) :
    Kernel (VectorState D.N) (MomentBranch D) :=
  transition D q r ⊗ₖ (endpoint D r).prodMkLeft (VectorState D.N)

private theorem branch_joint (D : Trial) (q r : Level) (hqr : q ≤ r) :
    (physicalLaw D).map (fun z => (jointState D q z.1, (jointState D r z.1, z.2))) =
      ((disorderLaw D).map (jointState D q)) ⊗ₘ stateBranch D q r := by
  let Y := fun w => (jointState D q w, jointState D r w)
  have hY : Measurable[vectorBrownianFiltration D.N (r : ℝ).toNNReal] Y :=
    ((adapted_jointState D q).mono
      ((vectorBrownianFiltration D.N).mono (Real.toNNReal_le_toNNReal hqr)) le_rfl).prodMk
      (adapted_jointState D r)
  have hm : Measurable Y := (measurable_jointState D q).prodMk (measurable_jointState D r)
  have hmarked : Measurable (fun z : Sample D => (Y z.1, z.2)) :=
    (hm.comp measurable_fst).prodMk measurable_snd
  have h := marked_joint D r Y hY Prod.snd measurable_snd (fun _ => rfl)
  have hstates : (disorderLaw D).map Y =
      ((disorderLaw D).map (jointState D q)) ⊗ₘ transition D q r := by
    simpa only [Kernel.comap_id] using
      restart_joint D q r hqr (jointState D q) (adapted_jointState D q)
        id measurable_id (fun _ => rfl)
  rw [hstates] at h
  let assoc : (VectorState D.N × VectorState D.N) × Configuration D.N ≃ᵐ
      VectorState D.N × (VectorState D.N × Configuration D.N) := MeasurableEquiv.prodAssoc
  have h' := congrArg (Measure.map assoc) h
  rw [Measure.map_map assoc.measurable hmarked, Measure.compProd_assoc'] at h'
  exact h'

private abbrev entrance (D : Trial) (q : Level) (z : Sample D) : VectorState D.N :=
  jointState D q z.1

private theorem measurable_entrance (D : Trial) (q : Level) : Measurable (entrance D q) :=
  (measurable_jointState D q).comp measurable_fst

private theorem entrance_preserving (D : Trial) (q : Level) :
    MeasurePreserving (entrance D q) (physicalLaw D) ((disorderLaw D).map (jointState D q)) := by
  refine ⟨measurable_entrance D q, ?_⟩
  change (physicalLaw D).map (jointState D q ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_jointState D q) measurable_fst]
  exact congrArg (Measure.map (jointState D q))
    (measurePreserving_vectorMeasureSpinPathLaw_fst D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)).map_eq

private abbrev observedBranch (D : Trial) (r : Level) (z : Sample D) : MomentBranch D :=
  (entrance D r z, z.2)

private theorem measurable_observedBranch (D : Trial) (r : Level) :
    Measurable (observedBranch D r) :=
  (measurable_entrance D r).prodMk measurable_snd

private theorem branch_kernel_eq (D : Trial) (q r : Level) :
    momentBranchKernel D q r = (stateBranch D q r).comap (entrance D q)
      (measurable_entrance D q) := by
  have hspeed : fieldSpeed D.β D.ρ = (1 - oldTime D) * D.β ^ 2 := by
    unfold fieldSpeed oldTime
    ring
  unfold momentBranchKernel
  dsimp only
  rw [hspeed]
  rfl

private instance (D : Trial) (q r : Level) : IsMarkovKernel (momentBranchKernel D q r) := by
  rw [branch_kernel_eq]
  infer_instance

private theorem branch_marginal (D : Trial) (q r : Level) (hqr : q ≤ r) :
    (physicalLaw D ⊗ₘ momentBranchKernel D q r).snd =
      (physicalLaw D).map (observedBranch D r) := by
  have h : (physicalLaw D ⊗ₘ momentBranchKernel D q r).map
      (fun z => (entrance D q z.1, z.2)) =
      (physicalLaw D).map (fun z => (entrance D q z, observedBranch D r z)) := by
    rw [branch_kernel_eq, compProd_comap_map_history, (entrance_preserving D q).map_eq]
    exact (branch_joint D q r hqr).symm
  have h' := congrArg Measure.snd h
  have hm : Measurable (fun z : Sample D × MomentBranch D => entrance D q z.1) :=
    (measurable_entrance D q).comp measurable_fst
  rw [Measure.snd_map_prodMk hm measurable_snd,
    Measure.snd_map_prodMk (measurable_entrance D q) (measurable_observedBranch D r)] at h'
  exact h'

private theorem branch_spin_ae (D : Trial) (q r : Level) (hqr : q ≤ r) :
    (momentBranchKernel D q r).snd =ᵐ[physicalLaw D] terminalKernel D q := by
  have : IsProbabilityMeasure ((disorderLaw D).map (jointState D q)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_jointState D q).aemeasurable).mpr inferInstance
  have hmarked : Measurable (fun z : Sample D => (entrance D q z, observedBranch D r z)) :=
    (measurable_entrance D q).prodMk (measurable_observedBranch D r)
  have hbranch : (physicalLaw D).map (fun z => (entrance D q z, z.2)) =
      ((disorderLaw D).map (jointState D q)) ⊗ₘ (stateBranch D q r).snd := by
    rw [Kernel.snd_eq, Measure.compProd_map measurable_snd, ← branch_joint D q r hqr,
      Measure.map_map (measurable_id.prodMap measurable_snd) hmarked]
    rfl
  have hterminal : (physicalLaw D).map (fun z => (entrance D q z, z.2)) =
      ((disorderLaw D).map (jointState D q)) ⊗ₘ endpoint D q := by
    simpa only [Kernel.comap_id] using
      marked_joint D q (jointState D q) (adapted_jointState D q) id measurable_id (fun _ => rfl)
  have hspin := Kernel.ae_eq_of_compProd_eq (hbranch.symm.trans hterminal)
  have hconditional := vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  filter_upwards [(entrance_preserving D q).quasiMeasurePreserving.ae hspin, hconditional] with z hz ht
  rw [branch_kernel_eq, Kernel.snd_eq,
    ← Kernel.comap_map_comm _ (measurable_entrance D q) measurable_snd,
    Kernel.comap_apply, ← Kernel.snd_eq]
  exact hz.trans ht.symm

private theorem fork_replicas (D : Trial) (q r : Level) (hqr : q ≤ r) :
    (momentForkLaw D q r).map (fun z => (z.1, z.2.1.2, z.2.2.2)) = replicaLaw D q := by
  have : IsMarkovKernel (terminalKernel D q) :=
    vectorConditionalTerminalSpinKernel_markov D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) q
  change (physicalLaw D ⊗ₘ (momentBranchKernel D q r ×ₖ momentBranchKernel D q r)).map
      (Prod.map id (Prod.map Prod.snd Prod.snd)) =
    physicalLaw D ⊗ₘ (terminalKernel D q ×ₖ terminalKernel D q)
  rw [← Measure.compProd_map (measurable_snd.prodMap measurable_snd),
    ← Kernel.map_prod_map _ _ measurable_snd measurable_snd, ← Kernel.snd_eq]
  apply Measure.compProd_congr
  filter_upwards [branch_spin_ae D q r hqr] with z hz
  simp only [Kernel.prod_apply, hz]

private theorem fork_branch_marginals (D : Trial) (q r : Level) (hqr : q ≤ r) :
    (momentForkLaw D q r).map (fun z => z.2.1) = (physicalLaw D).map (observedBranch D r) ∧
    (momentForkLaw D q r).map (fun z => z.2.2) = (physicalLaw D).map (observedBranch D r) := by
  let K := momentBranchKernel D q r
  constructor
  · change (momentForkLaw D q r).map (Prod.fst ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_fst measurable_snd]
    change (physicalLaw D ⊗ₘ (K ×ₖ K)).snd.map Prod.fst = _
    rw [Measure.snd_compProd, Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq,
      Kernel.fst_prod, ← Measure.snd_compProd, branch_marginal D q r hqr]
  · change (momentForkLaw D q r).map (Prod.snd ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_snd measurable_snd]
    change (physicalLaw D ⊗ₘ (K ×ₖ K)).snd.map Prod.snd = _
    rw [Measure.snd_compProd, Measure.map_comp _ _ measurable_snd, ← Kernel.snd_eq,
      Kernel.snd_prod, ← Measure.snd_compProd, branch_marginal D q r hqr]

end SKUpper

public theorem SKUpper.W.K_5_3c_marginals_bd8a030d69d3.main :
    SKUpper.SpinMomentsBracketsStatement → SKUpper.VectorLawNativeStatement →
      SKUpper.MomentForkMarginalsStatement := by
  intro _ _ D _ _ q r hqr
  refine ⟨?_, SKUpper.fork_replicas D q r hqr, SKUpper.fork_branch_marginals D q r hqr⟩
  unfold SKUpper.momentForkLaw
  infer_instance
