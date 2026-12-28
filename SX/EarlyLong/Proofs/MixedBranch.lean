module
public import SX.EarlyLong.Statements.MixedCharts
public import HeatFarPairChart
public import HeatSlotPair
public import ShortMixedForkMean
public import ShortThermalEarlyRead
public import ShortThermalReassembly
public import EnergyMixedRead
public import EnergyPhysicalWeak
public import MovingReadout

namespace SKSharp.EarlyLong.Proofs

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper Multiset
open scoped Classical BigOperators
open SKSharp.Thermal SKSharp.Path SKSharp.Moving SKSharp.Heat SKSharp.Heat.Spine
open SKSharp.Heat.CompactShape

noncomputable section

private def payoff {X : Type} (D : Trial) (G H : PairSpin D → ℝ) (a b x y : X) (M : Finset X)
    (v : Assignment (Configuration D.N) M) : ℝ :=
  G (readAssignment v a, readAssignment v b) * H (readAssignment v x, readAssignment v y)

private def armPair (D : Trial) (H : PairSpin D → ℝ) (σ τ : Configuration D.N) : ℝ :=
  H (σ, τ)

private def twigCfg {X : Type} {n : ℕ} (y : X)
    (τ : Outcome (Configuration n) (shapeOf (CompactTree.twig y)).1) : Configuration n :=
  τ

private theorem readTwigCfg {X : Type} {n : ℕ} (x : X)
    (z : Outcome (Configuration n) (shapeOf (CompactTree.twig x)).1) :
    readName (shapeOf (CompactTree.twig x)).1 z x = twigCfg x z :=
  readTwig x z

private theorem branch_count {X : Type} {a b x y : X} (h : FourDistinct a b x y)
    (M : Finset X) (hMiff : ∀ v, v ∈ M ↔ (v = x ∨ v = y ∨ v = a ∨ v = b)) (p t z : Level) :
    ∀ v ∈ M, ((pairBranchSlots p t z a b y).plug (CompactTree.twig x)).labels.count v = 1 := by
  intro v hv
  have hab := h.ab
  have hba := h.ab.symm
  have hax := h.ax
  have hxa := h.ax.symm
  have hay := h.ay
  have hya := h.ay.symm
  have hbx := h.bx
  have hxb := h.bx.symm
  have hby := h.by'
  have hyb := h.by'.symm
  have hxy := h.xy
  have hyx := h.xy.symm
  rcases (hMiff v).mp hv with rfl | rfl | rfl | rfl <;>
    (unfold pairBranchSlots; split_ifs <;>
      simp [*, plug, CompactForest.append, CompactTree.twig, two, CompactTree.labels,
        CompactTree.forestLabels])

private theorem pairRead_measurable {X : Type} (D : Trial) (t p : Level) (a b : X)
    (G : PairSpin D → ℝ) :
    Measurable (fun ω : Sample D =>
      ∫ τ, pairSlot_eval D p a b G τ ∂trialSlotKernel D t (pairSlot p a b) ω) := by
  let _ := outcomeSingleton (S := Configuration D.N) (shapeOf (pairSlot p a b)).1
  exact (measurable_of_finite (pairSlot_eval D p a b G)).stronglyMeasurable.integral_kernel.measurable

private theorem twigRead_measurable {X : Type} (D : Trial) (z : Level) (y : X)
    (H : PairSpin D → ℝ) :
    Measurable (fun ω : Sample D =>
      ∫ τ, armPair D H ω.2 (twigCfg y τ) ∂trialSlotKernel D z (CompactTree.twig y) ω) := by
  let _ := trialSlotKernel_markov D z (CompactTree.twig y)
  let Φ : Sample D × Configuration D.N → ℝ := fun w => H (w.1.2, w.2)
  have hΦ : Measurable Φ :=
    (measurable_of_finite H).comp (measurable_fst.snd.prodMk measurable_snd)
  exact (hΦ.stronglyMeasurable.integral_kernel_prod_right'
    (κ := trialSlotKernel D z (CompactTree.twig y))).measurable

private theorem first_le {X : Type} (D : Trial) (hρ : 0 < D.ρ) {p t z : Level} (ht : t ≤ p)
    (hzt : z ≤ t) {a b x y : X} (hab : a ≠ b) (M : Finset X)
    (ha : a ∈ M) (hb : b ∈ M) (hx : x ∈ M) (hy : y ∈ M)
    (hM : ∀ v ∈ M, ((pairBranchSlots p t z a b y).plug (CompactTree.twig x)).labels.count v = 1)
    (G H : PairSpin D → ℝ) :
    namedTrialEndpoint D hρ M (payoff D G H a b x y M)
        ((pairBranchSlots p t z a b y).plug (.leaf ({x} : Multiset X))) =
      ∫ ω : Sample D, (∫ τ, pairSlot_eval D p a b G τ ∂trialSlotKernel D t (pairSlot p a b) ω) *
        (∫ τ, armPair D H ω.2 (twigCfg y τ) ∂trialSlotKernel D z (CompactTree.twig y) ω)
          ∂physicalLaw D := by
  have hpair : a ∈ (pairSlot p a b).labels ∧ b ∈ (pairSlot p a b).labels := by
    simp [two, CompactTree.labels, CompactTree.forestLabels, CompactTree.twig]
  have hy' : y ∈ (CompactTree.twig y).labels := by simp [CompactTree.twig, CompactTree.labels]
  have hA : x ∈ ({x} : Multiset X) := mem_singleton_self _
  simp only [pairBranchSlots, ite_eq_left hzt] at hM ⊢
  let S := twoSlots z t (CompactTree.twig y) (pairSlot p a b)
  have hread (ω : Sample D) (w : SideOutcome D.N S) :
      payoff D G H a b x y M (readNames M (S.sideSpinShape ({x} : Multiset X))
          (S.readPhysicalLeaf D ({x} : Multiset X) (ω, w))) =
        pairSlot_eval D p a b G (slotTwoRead D z t (CompactTree.twig y) (pairSlot p a b) w) *
          armPair D H ω.2 (twigCfg y (slotOneRead D z t (CompactTree.twig y) (pairSlot p a b) w)) := by
    unfold payoff
    rw [readSlot_one D z t (CompactTree.twig y) (pairSlot p a b) ({x} : Multiset X) M y hy hy'
        (hM y hy) ω w,
      readTwigCfg,
      readSlot_two D z t (CompactTree.twig y) (pairSlot p a b) ({x} : Multiset X) M a ha hpair.1
        (hM a ha) ω w,
      readPairSlot_left _ hab,
      readSlot_two D z t (CompactTree.twig y) (pairSlot p a b) ({x} : Multiset X) M b hb hpair.2
        (hM b hb) ω w,
      readPairSlot_right _ hab,
      S.readPhysicalLeaf_pivot D ({x} : Multiset X) M x hx hA (hM x hx) (ω, w)]
    rfl
  rw [twoSlots_endpoint D hρ hzt (CompactTree.twig y) (pairSlot p a b) trivial (pairSlot_ordered ht a b)
    ({x} : Multiset X) M (payoff D G H a b x y M) hM
    (fun σ v w => pairSlot_eval D p a b G w * armPair D H σ (twigCfg y v)) hread]
  apply integral_congr_ae (.of_forall fun ω => ?_)
  simp_rw [integral_mul_const]
  rw [integral_const_mul]

private theorem first_lt {X : Type} (D : Trial) (hρ : 0 < D.ρ) {p t z : Level} (ht : t ≤ p)
    (hzt : ¬ z ≤ t) {a b x y : X} (hab : a ≠ b) (M : Finset X)
    (ha : a ∈ M) (hb : b ∈ M) (hx : x ∈ M) (hy : y ∈ M)
    (hM : ∀ v ∈ M, ((pairBranchSlots p t z a b y).plug (CompactTree.twig x)).labels.count v = 1)
    (G H : PairSpin D → ℝ) :
    namedTrialEndpoint D hρ M (payoff D G H a b x y M)
        ((pairBranchSlots p t z a b y).plug (.leaf ({x} : Multiset X))) =
      ∫ ω : Sample D, (∫ τ, pairSlot_eval D p a b G τ ∂trialSlotKernel D t (pairSlot p a b) ω) *
        (∫ τ, armPair D H ω.2 (twigCfg y τ) ∂trialSlotKernel D z (CompactTree.twig y) ω)
          ∂physicalLaw D := by
  have hpair : a ∈ (pairSlot p a b).labels ∧ b ∈ (pairSlot p a b).labels := by
    simp [two, CompactTree.labels, CompactTree.forestLabels, CompactTree.twig]
  have hy' : y ∈ (CompactTree.twig y).labels := by simp [CompactTree.twig, CompactTree.labels]
  have hA : x ∈ ({x} : Multiset X) := mem_singleton_self _
  simp only [pairBranchSlots, ite_eq_right hzt] at hM ⊢
  let S := twoSlots t z (pairSlot p a b) (CompactTree.twig y)
  have hread (ω : Sample D) (w : SideOutcome D.N S) :
      payoff D G H a b x y M (readNames M (S.sideSpinShape ({x} : Multiset X))
          (S.readPhysicalLeaf D ({x} : Multiset X) (ω, w))) =
        pairSlot_eval D p a b G (slotOneRead D t z (pairSlot p a b) (CompactTree.twig y) w) *
          armPair D H ω.2 (twigCfg y (slotTwoRead D t z (pairSlot p a b) (CompactTree.twig y) w)) := by
    unfold payoff
    rw [readSlot_two D t z (pairSlot p a b) (CompactTree.twig y) ({x} : Multiset X) M y hy hy'
        (hM y hy) ω w,
      readTwigCfg,
      readSlot_one D t z (pairSlot p a b) (CompactTree.twig y) ({x} : Multiset X) M a ha hpair.1
        (hM a ha) ω w,
      readPairSlot_left _ hab,
      readSlot_one D t z (pairSlot p a b) (CompactTree.twig y) ({x} : Multiset X) M b hb hpair.2
        (hM b hb) ω w,
      readPairSlot_right _ hab,
      S.readPhysicalLeaf_pivot D ({x} : Multiset X) M x hx hA (hM x hx) (ω, w)]
    rfl
  rw [twoSlots_endpoint D hρ (not_le.mp hzt).le (pairSlot p a b) (CompactTree.twig y)
    (pairSlot_ordered ht a b) trivial ({x} : Multiset X) M (payoff D G H a b x y M) hM
    (fun σ w v => pairSlot_eval D p a b G w * armPair D H σ (twigCfg y v)) hread]
  apply integral_congr_ae (.of_forall fun ω => ?_)
  simp_rw [integral_const_mul]
  rw [integral_mul_const]

private theorem chart_branch {X : Type} (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {p t z : Level} (ht : t ≤ p) {a b x y : X} (hab : a ≠ b) (M : Finset X)
    (ha : a ∈ M) (hb : b ∈ M) (hx : x ∈ M) (hy : y ∈ M)
    (hM : ∀ v ∈ M, ((pairBranchSlots p t z a b y).plug (CompactTree.twig x)).labels.count v = 1)
    (G H : PairSpin D → ℝ) :
    namedTrialEndpoint D hρ M (payoff D G H a b x y M)
        ((pairBranchSlots p t z a b y).plug (CompactTree.twig x)) =
      ∫ ω : Path.Point D, (Path.law D)[pathPairRead D p G | Path.past D t] ω *
        (∫ τ, armPair D H ω.2 (twigCfg y τ) ∂trialSlotKernel D z (CompactTree.twig y) ω)
          ∂Path.law D := by
  have hfirst : namedTrialEndpoint D hρ M (payoff D G H a b x y M)
        ((pairBranchSlots p t z a b y).plug (CompactTree.twig x)) =
      ∫ ω : Sample D, (∫ τ, pairSlot_eval D p a b G τ ∂trialSlotKernel D t (pairSlot p a b) ω) *
        (∫ τ, armPair D H ω.2 (twigCfg y τ) ∂trialSlotKernel D z (CompactTree.twig y) ω)
          ∂physicalLaw D := by
    by_cases hzt : z ≤ t
    · exact first_le D hρ ht hzt hab M ha hb hx hy hM G H
    · exact first_lt D hρ ht hzt hab M ha hb hx hy hM G H
  rw [hfirst]
  refine (Energy.integral_measure_completion (physicalLaw D) _
    ((pairRead_measurable D t p a b G).mul (twigRead_measurable D z y H))).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [trialSlot_pair_projection D hN hρ ht a b G] with ω hω
  exact congrArg (· * _) hω

public theorem MixedBranch : SKSharp.EL.MixedBranchStatement := by
  intro s f p z t ht
  have hN : 2 ≤ s.D.N := by
    have h1 := s.size
    have h2 := s.hm
    omega
  have hρ : 0 < s.D.ρ := s.time.1
  have mA : f.a ∈ f.labels := by simp [SKSharp.EL.Four.labels]
  have mB : f.b ∈ f.labels := by simp [SKSharp.EL.Four.labels]
  have mX : f.x ∈ f.labels := by simp [SKSharp.EL.Four.labels]
  have mY : f.y ∈ f.labels := by simp [SKSharp.EL.Four.labels]
  have hMiff : ∀ v, v ∈ f.labels ↔ (v = f.x ∨ v = f.y ∨ v = f.a ∨ v = f.b) := by
    intro v
    simp [SKSharp.EL.Four.labels]
  have hM := branch_count f.distinct f.labels hMiff p t z
  have hC := chart_branch s.D hN hρ ht f.distinct.ab f.labels mA mB mX mY hM
    (centeredDrawOverlap s.D p) (centeredDrawOverlap s.D z)
  unfold SKSharp.EL.Four.pay SKSharp.EL.Four.branch SKSharp.EL.armProduct
  refine hC.trans ?_

  have hL0 : (Path.law s.D)[fun ω => Thermal.longitudinalResidual s.D p ω | Path.past s.D t]
      =ᵐ[Path.law s.D] 0 := by
    have h1 := Moving.tower (D := s.D) (F := fun ω => Thermal.longitudinalResidual s.D p ω)
      (q := p) (r := t) hN hρ
    rw [min_eq_right ht] at h1
    have h2 : (Path.law s.D)[(Path.law s.D)[fun ω => Thermal.longitudinalResidual s.D p ω
        | Path.past s.D p] | Path.past s.D t] =ᵐ[Path.law s.D]
        (Path.law s.D)[(0 : Path.Point s.D → ℝ) | Path.past s.D t] :=
      condExp_congr_ae (Thermal.longitudinal_projection_zero hN hρ p)
    rw [condExp_zero] at h2
    exact h1.symm.trans h2
  have hI1 : Integrable (fun ω : Path.Point s.D => centeredSelf s.D p ω) (Path.law s.D) :=
    (Thermal.centeredSelf_memLp (D := s.D) p 1).integrable le_rfl
  have hI2 : Integrable (fun ω : Path.Point s.D => Thermal.longitudinalResidual s.D p ω)
      (Path.law s.D) :=
    (Thermal.directionMemLp hN hρ p p 1).integrable le_rfl
  have hA : (Path.law s.D)[(fun ω : Path.Point s.D => centeredSelf s.D p ω) +
        (fun ω : Path.Point s.D => Thermal.longitudinalResidual s.D p ω) | Path.past s.D t]
      =ᵐ[Path.law s.D] (Path.law s.D)[fun ω : Path.Point s.D => centeredSelf s.D p ω | Path.past s.D t] := by
    refine (condExp_add hI1 hI2 (Path.past s.D t)).trans ?_
    filter_upwards [hL0] with ω h0
    simp only [Pi.add_apply, h0, Pi.zero_apply, add_zero]

  have hK : ∀ ω : Path.Point s.D,
      (∫ τ, armPair s.D (centeredDrawOverlap s.D z) ω.2 (twigCfg f.y τ)
        ∂trialSlotKernel s.D z (CompactTree.twig f.y) ω) =
        Path.read s.D z (Path.X s.D z) ω :=
    fun ω => congrArg (fun μ => ∫ τ, armPair s.D (centeredDrawOverlap s.D z) ω.2 (twigCfg f.y τ) ∂μ)
      (trialSlot_twig s.D z f.y ω)
  have hE2 : ∀ᵐ ω ∂(Path.law s.D),
      (∫ τ, armPair s.D (centeredDrawOverlap s.D z) ω.2 (twigCfg f.y τ)
        ∂trialSlotKernel s.D z (CompactTree.twig f.y) ω) =
        centeredSelf s.D z ω + Thermal.longitudinalResidual s.D z ω := by
    filter_upwards [Energy.read_X_eq_B_add_xi s.D hρ z] with ω hω
    rw [hK ω]
    exact hω
  have hE3 : (Path.law s.D)[pathPairRead s.D p (centeredDrawOverlap s.D p) | Path.past s.D t]
      =ᵐ[Path.law s.D]
        (Path.law s.D)[fun ω : Path.Point s.D => centeredSelf s.D p ω | Path.past s.D t] :=
    condExp_congr_ae (pathPairRead_centered s.D hρ p)
  apply integral_congr_ae
  filter_upwards [hE3, hA, hE2] with ω h3 h1 h2
  have e3 : (Path.law s.D)[pathPairRead s.D p (centeredDrawOverlap s.D p) | Path.past s.D t] ω =
      (Path.law s.D)[fun ω : Path.Point s.D => centeredSelf s.D p ω | Path.past s.D t] ω := h3
  have e1 : (Path.law s.D)[(fun ω : Path.Point s.D => centeredSelf s.D p ω) +
      (fun ω : Path.Point s.D => Thermal.longitudinalResidual s.D p ω) | Path.past s.D t] ω =
      (Path.law s.D)[fun ω : Path.Point s.D => centeredSelf s.D p ω | Path.past s.D t] ω := h1
  have e2 : (∫ τ, armPair s.D (centeredDrawOverlap s.D z) ω.2 (twigCfg f.y τ)
        ∂trialSlotKernel s.D z (CompactTree.twig f.y) ω) =
      centeredSelf s.D z ω + Thermal.longitudinalResidual s.D z ω := h2
  show (Path.law s.D)[pathPairRead s.D p (centeredDrawOverlap s.D p) | Path.past s.D t] ω *
      (∫ τ, armPair s.D (centeredDrawOverlap s.D z) ω.2 (twigCfg f.y τ)
        ∂trialSlotKernel s.D z (CompactTree.twig f.y) ω) =
    (Path.law s.D)[(fun ω : Path.Point s.D => centeredSelf s.D p ω) +
        (fun ω : Path.Point s.D => Thermal.longitudinalResidual s.D p ω) | Path.past s.D t] ω *
      (centeredSelf s.D z ω + Thermal.longitudinalResidual s.D z ω)
  rw [e3, e1, e2]

end

end SKSharp.EarlyLong.Proofs
