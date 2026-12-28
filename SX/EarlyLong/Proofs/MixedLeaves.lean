module
public import SX.EarlyLong.Statements.MixedCharts
public import HeatFarLeafChart
public import EnergyPhysicalWeak
public import EnergyMixedRead
public import PathRead
public import ScorePath
public import PathPartner
public import HeatThreeTwigNames

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory ProbabilityTheory Filter Set SKUpper QuantitativePaper
open scoped Classical

noncomputable section

variable {X : Type}

private def kP (D : Trial) (q : Level) (x : X) : Kernel (Sample D) (Configuration D.N) :=
  SKSharp.Heat.Spine.trialSlotKernel D q (SKSharp.Heat.CompactTree.twig x)

private def sLeaf (D : Trial) (p t : Level) (a b : X) (ω : Sample D) : ℝ :=
  ∫ τ : Configuration D.N, ∫ σ : Configuration D.N, (overlap D.N τ σ - expectedSelfOverlap D p)
      ∂kP D t b ω ∂kP D p a ω

private def sArm (D : Trial) (z : Level) (y : X) (ω : Sample D) : ℝ :=
  ∫ τ : Configuration D.N, (overlap D.N ω.2 τ - expectedSelfOverlap D z) ∂kP D z y ω

private def toPt (D : Trial) (ω : Sample D) : SKSharp.Path.Point D := ω

private def toSm (D : Trial) (ω : SKSharp.Path.Point D) : Sample D := ω

private theorem trialSlot_pt (D : Trial) (q : Level) (x : X) (ω : Sample D) :
    kP D q x ω = SKSharp.Path.draw D q (toPt D ω) :=
  SKSharp.Heat.Spine.trialSlot_twig D q x ω

private theorem ov_comm (D : Trial) (σ τ : Configuration D.N) :
    overlap D.N σ τ = overlap D.N τ σ := by
  rw [← SKSharp.Path.spin_overlap D σ τ, ← SKSharp.Path.spin_overlap D τ σ]
  exact real_inner_comm _ _

private theorem ov_bound (D : Trial) (q : Level) (σ τ : Configuration D.N) :
    |overlap D.N σ τ - expectedSelfOverlap D q| ≤ 2 := by
  have h1 : |overlap D.N σ τ| ≤ 1 := abs_vectorOverlap_le_one D.positiveSize σ τ
  have h2 := SKSharp.Path.mean01 D q
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private def Fr (D : Trial) (p : Level) (z : SKSharp.Path.Branch D) : ℝ :=
  SKSharp.Path.read D p (fun w => overlap D.N z.2 w.2 - expectedSelfOverlap D p) z.1

private theorem Fr_known (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {p t : Level} (hpt : p ≤ t)
    (σ : Configuration D.N) :
    StronglyMeasurable[SKSharp.Path.past D t] (fun ω : SKSharp.Path.Point D => Fr D p (ω, σ)) := by
  show StronglyMeasurable[SKSharp.Path.past D t]
    (SKSharp.Path.read D p (fun w : SKSharp.Path.Branch D => overlap D.N σ w.2 - expectedSelfOverlap D p))
  apply SKSharp.Path.read_known hN hρ hpt
  intro τ
  let _ : MeasurableSpace (SKSharp.Path.Point D) := SKSharp.Path.past D t
  change Measurable (fun _ : SKSharp.Path.Point D => overlap D.N σ τ - expectedSelfOverlap D p)
  exact measurable_const

private theorem Fr_bound (D : Trial) (p : Level) (σ : Configuration D.N) (ω : SKSharp.Path.Point D) :
    ‖Fr D p (ω, σ)‖ ≤ 2 := by
  show ‖∫ τ, (overlap D.N σ τ - expectedSelfOverlap D p) ∂SKSharp.Path.draw D p ω‖ ≤ 2
  have h := norm_integral_le_of_norm_le_const (μ := SKSharp.Path.draw D p ω) (C := 2)
    (f := fun τ => overlap D.N σ τ - expectedSelfOverlap D p)
    (.of_forall fun τ => by rw [Real.norm_eq_abs]; exact ov_bound D p σ τ)
  simpa only [probReal_univ, mul_one] using h

private theorem Fr_memLp (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {p t : Level} (hpt : p ≤ t)
    (σ : Configuration D.N) :
    MemLp (fun ω : SKSharp.Path.Point D => Fr D p (ω, σ)) ⊤ (SKSharp.Path.law D) := by
  refine MemLp.of_bound
    ((Fr_known D hN hρ hpt σ).mono (SKSharp.Path.pastLe hN hρ t)).aestronglyMeasurable 2
    (.of_forall fun ω => Fr_bound D p σ ω)

private theorem condExp_arm (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {p t : Level} (hpt : p ≤ t) :
    (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
        centeredSelf D p ω + SKSharp.Thermal.longitudinalResidual D p ω | SKSharp.Path.past D t]
      =ᵐ[SKSharp.Path.law D] fun ω => SKSharp.Path.read D t (Fr D p) ω := by
  have h1 : (fun ω : SKSharp.Path.Point D => centeredSelf D p ω + SKSharp.Thermal.longitudinalResidual D p ω)
      =ᵐ[SKSharp.Path.law D] fun ω => Fr D p (ω, ω.2) := by
    filter_upwards [SKSharp.Energy.read_X_eq_B_add_xi D hρ p] with ω hω
    show _ = SKSharp.Path.read D p (SKSharp.Path.X D p) ω
    rw [hω]
    rfl
  have h3 := SKSharp.Path.redraw hN hρ (F := Fr D p)
    (fun σ => Fr_known D hN hρ hpt σ) (fun σ => Fr_memLp D hN hρ hpt σ)
  exact (condExp_congr_ae h1).trans h3.symm

private theorem sArm_eq (D : Trial) (z : Level) (y : X) (ω : Sample D) :
    sArm D z y ω = SKSharp.Path.read D z (SKSharp.Path.X D z) (toPt D ω) := by
  unfold sArm SKSharp.Path.read SKSharp.Path.X
  simp only [trialSlot_pt]
  rfl

private theorem arm_ae (D : Trial) (hρ : 0 < D.ρ) (z : Level) (y : X) :
    (fun ω : SKSharp.Path.Point D => centeredSelf D z ω + SKSharp.Thermal.longitudinalResidual D z ω)
      =ᵐ[SKSharp.Path.law D] fun ω => sArm D z y (toSm D ω) := by
  filter_upwards [SKSharp.Energy.read_X_eq_B_add_xi D hρ z] with ω hω
  show centeredSelf D z ω + SKSharp.Thermal.longitudinalResidual D z ω = sArm D z y (toSm D ω)
  rw [sArm_eq]
  exact hω.symm

private theorem sLeaf_eq (D : Trial) (p t : Level) (a b : X) (ω : Sample D) :
    sLeaf D p t a b ω = SKSharp.Path.read D t (Fr D p) (toPt D ω) := by
  unfold sLeaf SKSharp.Path.read
  simp only [trialSlot_pt]
  rw [integral_integral_swap Integrable.of_finite]
  apply integral_congr_ae (.of_forall fun σ => ?_)
  show ∫ τ : Configuration D.N, (overlap D.N τ σ - expectedSelfOverlap D p)
      ∂SKSharp.Path.draw D p (toPt D ω) =
    ∫ τ : Configuration D.N, (overlap D.N σ τ - expectedSelfOverlap D p)
      ∂SKSharp.Path.draw D p (toPt D ω)
  congr 1
  funext τ
  rw [ov_comm D τ σ]

private theorem sLeaf_meas (D : Trial) (p t : Level) (a b : X) : Measurable (sLeaf D p t a b) := by
  let K : Kernel (Sample D) (Configuration D.N) := kP D p a
  let J : Kernel (Sample D) (Configuration D.N) := kP D t b
  let hK : IsMarkovKernel K := SKSharp.Heat.Spine.trialSlotKernel_markov D p (SKSharp.Heat.CompactTree.twig a)
  let hKF : IsFiniteKernel K :=
    ⟨1, ENNReal.one_lt_top, fun ω => ((hK.isProbabilityMeasure ω).measure_univ).le⟩
  let hKS : IsSFiniteKernel K := @Kernel.IsFiniteKernel.isSFiniteKernel (Sample D) (Configuration D.N) _ _ K hKF
  let _ : IsMarkovKernel J := SKSharp.Heat.Spine.trialSlotKernel_markov D t (SKSharp.Heat.CompactTree.twig b)
  let L : Kernel (Sample D × Configuration D.N) (Configuration D.N) := J.comap Prod.fst measurable_fst
  let hL : IsMarkovKernel L := Kernel.IsMarkovKernel.comap J measurable_fst
  let hLF : IsFiniteKernel L :=
    ⟨1, ENNReal.one_lt_top, fun ω => ((hL.isProbabilityMeasure ω).measure_univ).le⟩
  let hLS : IsSFiniteKernel L :=
    @Kernel.IsFiniteKernel.isSFiniteKernel (Sample D × Configuration D.N) (Configuration D.N) _ _ L hLF
  let g : Configuration D.N × Configuration D.N → ℝ := fun c => overlap D.N c.1 c.2 - expectedSelfOverlap D p
  let f := fun z : (Sample D × Configuration D.N) × Configuration D.N => g (z.1.2, z.2)
  have hf : Measurable f := (measurable_of_finite g).comp (measurable_fst.snd.prodMk measurable_snd)
  let G (z : Sample D × Configuration D.N) := ∫ σ, f (z, σ) ∂L z
  have hG : Measurable G := (@StronglyMeasurable.integral_kernel_prod_right'
    (Sample D × Configuration D.N) (Configuration D.N) _ _ L ℝ _ hLS _ f hf.stronglyMeasurable).measurable
  have he : sLeaf D p t a b = fun ω => ∫ τ, G (ω, τ) ∂K ω := by
    funext ω
    unfold sLeaf
    apply integral_congr_ae (.of_forall fun τ => ?_)
    unfold G L
    rw [Kernel.comap_apply]
  rw [he]
  exact (@StronglyMeasurable.integral_kernel_prod_right' (Sample D) (Configuration D.N) _ _ K ℝ _ hKS _ G
    hG.stronglyMeasurable).measurable

private theorem sArm_meas (D : Trial) (z : Level) (y : X) : Measurable (sArm D z y) := by
  let _ : IsMarkovKernel (kP D z y) := SKSharp.Heat.Spine.trialSlotKernel_markov D z (SKSharp.Heat.CompactTree.twig y)
  let G : Sample D × Configuration D.N → ℝ := fun c => overlap D.N c.1.2 c.2 - expectedSelfOverlap D z
  have hG : Measurable G := (measurable_of_finite (fun c : Configuration D.N × Configuration D.N =>
    overlap D.N c.1 c.2 - expectedSelfOverlap D z)).comp (measurable_fst.snd.prodMk measurable_snd)
  exact (hG.stronglyMeasurable.integral_kernel_prod_right' (κ := kP D z y)).measurable

private theorem rhs_eq (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {p t z : Level} (hpt : p ≤ t)
    (a b y : X) :
    (∫ ω, sLeaf D p t a b ω * sArm D z y ω ∂physicalLaw D) =
      ∫ ω : SKSharp.Path.Point D,
        (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
            centeredSelf D p ω + SKSharp.Thermal.longitudinalResidual D p ω | SKSharp.Path.past D t] ω *
          (centeredSelf D z ω + SKSharp.Thermal.longitudinalResidual D z ω) ∂SKSharp.Path.law D := by
  have hF : Measurable (fun ω : Sample D => sLeaf D p t a b ω * sArm D z y ω) :=
    (sLeaf_meas D p t a b).mul (sArm_meas D z y)
  refine (SKSharp.Energy.integral_measure_completion (physicalLaw D) _ hF).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [condExp_arm D hN hρ hpt, arm_ae D hρ z y] with ω h1 h2
  show sLeaf D p t a b (toSm D ω) * sArm D z y (toSm D ω) = _
  rw [h1, h2, sLeaf_eq]
  rfl

private theorem case1 (D : Trial) (hρ : 0 < D.ρ) {p t z : Level} {a b x y : X}
    (M : Finset X) (ha : a ∈ M) (hb : b ∈ M) (hx : x ∈ M) (hy : y ∈ M) (hzp : z ≤ p) (hpt : p ≤ t)
    (hM : ∀ k ∈ M, ((SKSharp.Heat.Spine.threeTwigs z p t y a b).plug
      (SKSharp.Heat.CompactTree.twig x)).labels.count k = 1) :
    SKSharp.Heat.Spine.namedTrialEndpoint D hρ M
      (fun v => (overlap D.N (SKSharp.Heat.readAssignment v a) (SKSharp.Heat.readAssignment v b) -
          expectedSelfOverlap D p) *
        (overlap D.N (SKSharp.Heat.readAssignment v x) (SKSharp.Heat.readAssignment v y) -
          expectedSelfOverlap D z))
      ((SKSharp.Heat.Spine.threeTwigs z p t y a b).plug (SKSharp.Heat.CompactTree.twig x)) =
      ∫ ω, sLeaf D p t a b ω * sArm D z y ω ∂physicalLaw D := by
  rw [SKSharp.Heat.Spine.threeTwigs_named D hρ hzp hpt y a b x M hy ha hb hx hM
    (fun σ Y A B => (overlap D.N A B - expectedSelfOverlap D p) *
      (overlap D.N σ Y - expectedSelfOverlap D z))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [sLeaf, sArm, trialSlot_pt, integral_mul_const, integral_const_mul]
  rfl

private theorem case2 (D : Trial) (hρ : 0 < D.ρ) {p t z : Level} {a b x y : X}
    (M : Finset X) (ha : a ∈ M) (hb : b ∈ M) (hx : x ∈ M) (hy : y ∈ M) (hpz : p ≤ z) (hzt : z ≤ t)
    (hM : ∀ k ∈ M, ((SKSharp.Heat.Spine.threeTwigs p z t a y b).plug
      (SKSharp.Heat.CompactTree.twig x)).labels.count k = 1) :
    SKSharp.Heat.Spine.namedTrialEndpoint D hρ M
      (fun v => (overlap D.N (SKSharp.Heat.readAssignment v a) (SKSharp.Heat.readAssignment v b) -
          expectedSelfOverlap D p) *
        (overlap D.N (SKSharp.Heat.readAssignment v x) (SKSharp.Heat.readAssignment v y) -
          expectedSelfOverlap D z))
      ((SKSharp.Heat.Spine.threeTwigs p z t a y b).plug (SKSharp.Heat.CompactTree.twig x)) =
      ∫ ω, sLeaf D p t a b ω * sArm D z y ω ∂physicalLaw D := by
  rw [SKSharp.Heat.Spine.threeTwigs_named D hρ hpz hzt a y b x M ha hy hb hx hM
    (fun σ A B C => (overlap D.N A C - expectedSelfOverlap D p) *
      (overlap D.N σ B - expectedSelfOverlap D z))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [sLeaf, sArm, trialSlot_pt, integral_mul_const, integral_const_mul]
  rfl

private theorem case3 (D : Trial) (hρ : 0 < D.ρ) {p t z : Level} {a b x y : X}
    (M : Finset X) (ha : a ∈ M) (hb : b ∈ M) (hx : x ∈ M) (hy : y ∈ M) (hpt : p ≤ t) (htz : t ≤ z)
    (hM : ∀ k ∈ M, ((SKSharp.Heat.Spine.threeTwigs p t z a b y).plug
      (SKSharp.Heat.CompactTree.twig x)).labels.count k = 1) :
    SKSharp.Heat.Spine.namedTrialEndpoint D hρ M
      (fun v => (overlap D.N (SKSharp.Heat.readAssignment v a) (SKSharp.Heat.readAssignment v b) -
          expectedSelfOverlap D p) *
        (overlap D.N (SKSharp.Heat.readAssignment v x) (SKSharp.Heat.readAssignment v y) -
          expectedSelfOverlap D z))
      ((SKSharp.Heat.Spine.threeTwigs p t z a b y).plug (SKSharp.Heat.CompactTree.twig x)) =
      ∫ ω, sLeaf D p t a b ω * sArm D z y ω ∂physicalLaw D := by
  rw [SKSharp.Heat.Spine.threeTwigs_named D hρ hpt htz a b y x M ha hb hy hx hM
    (fun σ A B C => (overlap D.N A B - expectedSelfOverlap D p) *
      (overlap D.N σ C - expectedSelfOverlap D z))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [sLeaf, sArm, trialSlot_pt, integral_mul_const, integral_const_mul]
  rfl

private theorem threeTwigs_plug_labels (p q u : Level) (a b c x : X) :
    ((SKSharp.Heat.Spine.threeTwigs p q u a b c).plug (SKSharp.Heat.CompactTree.twig x)).labels =
      c ::ₘ b ::ₘ a ::ₘ x ::ₘ 0 := by
  rw [SKSharp.Heat.Spine.plug_labels]
  simp [SKSharp.Heat.Spine.labels, SKSharp.Heat.CompactTree.twig, SKSharp.Heat.CompactTree.labels,
    SKSharp.Heat.CompactTree.forestLabels]

private theorem nodup_four {a b c d : X} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c)
    (h5 : b ≠ d) (h6 : c ≠ d) : (a ::ₘ b ::ₘ c ::ₘ d ::ₘ (0 : Multiset X)).Nodup := by
  simp [Multiset.nodup_cons, h1, h2, h3, h4, h5, h6]

public theorem MixedLeaves : SKSharp.EL.MixedLeavesStatement := by
  intro s f p z t hpt

  let _ : DecidableEq SKSharp.EL.MName := fun a b => Classical.propDecidable (a = b)
  have hN : 2 ≤ s.D.N := by
    have h1 := s.size
    have h2 := s.hm
    omega
  have hρ : 0 < s.D.ρ := s.time.1
  have hd := f.distinct
  have ha : f.a ∈ f.labels := by simp [SKSharp.EL.Four.labels]
  have hb : f.b ∈ f.labels := by simp [SKSharp.EL.Four.labels]
  have hx : f.x ∈ f.labels := by simp [SKSharp.EL.Four.labels]
  have hy : f.y ∈ f.labels := by simp [SKSharp.EL.Four.labels]
  have hk : ∀ k ∈ f.labels, k = f.x ∨ k = f.y ∨ k = f.a ∨ k = f.b := by
    intro k hk
    simpa [SKSharp.EL.Four.labels] using hk
  unfold SKSharp.EL.Four.pay SKSharp.EL.Four.leaves
  by_cases h1 : z ≤ p
  · have e : SKSharp.Heat.Spine.leafPairSlots p t z f.a f.b f.y =
        SKSharp.Heat.Spine.threeTwigs z p t f.y f.a f.b := by
      simp only [SKSharp.Heat.Spine.leafPairSlots, h1, ↓reduceIte]
    have hM : ∀ k ∈ f.labels, ((SKSharp.Heat.Spine.threeTwigs z p t f.y f.a f.b).plug
        (SKSharp.Heat.CompactTree.twig f.x)).labels.count k = 1 := by
      intro k hk'
      rw [threeTwigs_plug_labels]
      exact Multiset.count_eq_one_of_mem
        (nodup_four hd.ab.symm hd.by' hd.bx hd.ay hd.ax hd.xy.symm)
        (by rcases hk k hk' with h | h | h | h <;> simp [h])
    rw [e, case1 s.D hρ f.labels ha hb hx hy h1 hpt hM]
    exact rhs_eq s.D hN hρ hpt f.a f.b f.y
  · by_cases h2 : z ≤ t
    · have e : SKSharp.Heat.Spine.leafPairSlots p t z f.a f.b f.y =
          SKSharp.Heat.Spine.threeTwigs p z t f.a f.y f.b := by
        simp only [SKSharp.Heat.Spine.leafPairSlots, h1, h2, ↓reduceIte]
      have hM : ∀ k ∈ f.labels, ((SKSharp.Heat.Spine.threeTwigs p z t f.a f.y f.b).plug
          (SKSharp.Heat.CompactTree.twig f.x)).labels.count k = 1 := by
        intro k hk'
        rw [threeTwigs_plug_labels]
        exact Multiset.count_eq_one_of_mem
          (nodup_four hd.by' hd.ab.symm hd.bx hd.ay.symm hd.xy.symm hd.ax)
          (by rcases hk k hk' with h | h | h | h <;> simp [h])
      rw [e, case2 s.D hρ f.labels ha hb hx hy (le_of_lt (not_le.mp h1)) h2 hM]
      exact rhs_eq s.D hN hρ hpt f.a f.b f.y
    · have e : SKSharp.Heat.Spine.leafPairSlots p t z f.a f.b f.y =
          SKSharp.Heat.Spine.threeTwigs p t z f.a f.b f.y := by
        simp only [SKSharp.Heat.Spine.leafPairSlots, h1, h2, ↓reduceIte]
      have hM : ∀ k ∈ f.labels, ((SKSharp.Heat.Spine.threeTwigs p t z f.a f.b f.y).plug
          (SKSharp.Heat.CompactTree.twig f.x)).labels.count k = 1 := by
        intro k hk'
        rw [threeTwigs_plug_labels]
        exact Multiset.count_eq_one_of_mem
          (nodup_four hd.by'.symm hd.ay.symm hd.xy.symm hd.ab.symm hd.bx hd.ax)
          (by rcases hk k hk' with h | h | h | h <;> simp [h])
      rw [e, case3 s.D hρ f.labels ha hb hx hy hpt (le_of_lt (not_le.mp h2)) hM]
      exact rhs_eq s.D hN hρ hpt f.a f.b f.y

end
end SKSharp.EarlyLong.Proofs
