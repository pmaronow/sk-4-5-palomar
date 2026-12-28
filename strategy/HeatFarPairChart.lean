module
public import HeatSlotNames
public import HeatL6FirstPrice
public import HeatFarReadout

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open CompactShape SKSharp.Thermal SKSharp.Path SKSharp.Moving

variable {X : Type} (D : Trial)

def productPairPayoff (t q : Level) (w : ℝ) (m j : ℕ) (a b x y : X) (M : Finset X)
    (v : Assignment (Configuration D.N) M) : ℝ :=
  localPower D t w m (readAssignment v a,readAssignment v b)*
    localPower D q 1 j (readAssignment v x,readAssignment v y)

abbrev pairBranchSlots (t u q : Level) (a b y : X) : Spine X :=
  if q≤u then twoSlots q u (CompactTree.twig y) (pairSlot t a b)
  else twoSlots u q (pairSlot t a b) (CompactTree.twig y)

def fixedArmPayoff (q : Level) (j : ℕ) (ω : Sample D) (τ : Configuration D.N) : ℝ :=
  localPower D q 1 j (ω.2,τ)

def branchLocalRead (t u : Level) (w : ℝ) (m : ℕ) (a b : X) (ω : Sample D) : ℝ :=
  ∫ τ, pairSlot_eval D t a b (localPower D t w m) τ ∂trialSlotKernel D u (pairSlot t a b) ω

def fixedArmRead (q : Level) (j : ℕ) (y : X) (ω : Sample D) : ℝ :=
  ∫ τ, fixedArmPayoff D q j ω τ ∂trialSlotKernel D q (CompactTree.twig y) ω

theorem branchLocalRead_measurable (t u : Level) (w : ℝ) (m : ℕ) (a b : X) :
    Measurable (branchLocalRead D t u w m a b) := by
  let _ := outcomeSingleton (S := Configuration D.N) (shapeOf (pairSlot t a b)).1
  exact (measurable_of_finite (pairSlot_eval D t a b (localPower D t w m))).stronglyMeasurable.integral_kernel.measurable

theorem fixedArmRead_measurable (q : Level) (j : ℕ) (y : X) : Measurable (fixedArmRead D q j y) := by
  let _ := trialSlotKernel_markov D q (CompactTree.twig y)
  let G : Sample D × Configuration D.N → ℝ := fun z => localPower D q 1 j (z.1.2,z.2)
  have hG : Measurable G := (measurable_of_finite (localPower D q 1 j)).comp (measurable_fst.snd.prodMk measurable_snd)
  exact (hG.stronglyMeasurable.integral_kernel_prod_right' (κ := trialSlotKernel D q (CompactTree.twig y))).measurable

theorem fixedArmRead_eq (q : Level) (j : ℕ) (y : X) (ω : Sample D) : fixedArmRead D q j y ω = fixedPairPower D q j ω := by
  unfold fixedArmRead
  rw [trialSlot_twig]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem branchPair_readout (hN : 2≤D.N) (hρ : 0<D.ρ) {t u : Level} (hu : u≤t) (q : Level)
    (w : ℝ) (m j : ℕ) {a b x y : X} (hab : a≠b) (M : Finset X)
    (ha : a∈M) (hb : b∈M) (hx : x∈M) (hy : y∈M)
    (hM : ∀ z∈M, ((pairBranchSlots t u q a b y).plug (CompactTree.twig x)).labels.count z=1) :
    namedTrialEndpoint D hρ M (productPairPayoff D t q w m j a b x y M)
      ((pairBranchSlots t u q a b y).plug (CompactTree.twig x)) =
      ∫ ω, (law D)[sidePair D t w m | past D u] ω * fixedPairPower D q j ω ∂law D := by
  let F := productPairPayoff D t q w m j a b x y M
  let G := branchLocalRead D t u w m a b
  let K := fixedArmRead D q j y
  let A : Multiset X := {x}
  have hA : x∈A := mem_singleton_self _
  have hpair : a∈(pairSlot t a b).labels ∧ b∈(pairSlot t a b).labels := by simp [two,CompactTree.labels,CompactTree.forestLabels,CompactTree.twig]
  have hy' : y∈(CompactTree.twig y).labels := by simp [CompactTree.twig,CompactTree.labels]
  have hFirst : namedTrialEndpoint D hρ M F ((pairBranchSlots t u q a b y).plug (.leaf A)) =
      ∫ ω, G ω*K ω ∂physicalLaw D := by
    by_cases hqu : q≤u
    · simp only [pairBranchSlots,ite_eq_left hqu] at hM ⊢
      let S := twoSlots q u (CompactTree.twig y) (pairSlot t a b)
      have hread (ω : Sample D) (z : SideOutcome D.N S) :
          F (readNames M (S.sideSpinShape A) (S.readPhysicalLeaf D A (ω,z))) =
            pairSlot_eval D t a b (localPower D t w m) (slotTwoRead D q u _ _ z)*
              fixedArmPayoff D q j ω (slotOneRead D q u _ _ z) := by
        unfold F productPairPayoff
        rw [readSlot_one D q u (CompactTree.twig y) (pairSlot t a b) A M y hy hy' (hM y hy) ω z,readTwig,
          readSlot_two D q u (CompactTree.twig y) (pairSlot t a b) A M a ha hpair.1 (hM a ha) ω z,readPairSlot_left _ hab,
          readSlot_two D q u (CompactTree.twig y) (pairSlot t a b) A M b hb hpair.2 (hM b hb) ω z,readPairSlot_right _ hab,
          S.readPhysicalLeaf_pivot D A M x hx hA (hM x hx) (ω,z)]
        rfl
      rw [twoSlots_endpoint D hρ hqu (CompactTree.twig y) (pairSlot t a b) trivial (pairSlot_ordered hu a b)
        A M F hM (fun σ v z => pairSlot_eval D t a b (localPower D t w m) z*localPower D q 1 j (σ,v)) hread]
      apply integral_congr_ae (.of_forall fun ω => ?_)
      change (∫ τ, ∫ σ, pairSlot_eval D t a b (localPower D t w m) σ*fixedArmPayoff D q j ω τ
        ∂trialSlotKernel D u (pairSlot t a b) ω ∂trialSlotKernel D q (CompactTree.twig y) ω) = G ω*K ω
      simp_rw [integral_mul_const]
      rw [integral_const_mul]
      rfl
    · have huq := (lt_of_not_ge hqu).le
      simp only [pairBranchSlots,ite_eq_right hqu] at hM ⊢
      let S := twoSlots u q (pairSlot t a b) (CompactTree.twig y)
      have hread (ω : Sample D) (z : SideOutcome D.N S) :
          F (readNames M (S.sideSpinShape A) (S.readPhysicalLeaf D A (ω,z))) =
            pairSlot_eval D t a b (localPower D t w m) (slotOneRead D u q _ _ z)*
              fixedArmPayoff D q j ω (slotTwoRead D u q _ _ z) := by
        unfold F productPairPayoff
        rw [readSlot_two D u q (pairSlot t a b) (CompactTree.twig y) A M y hy hy' (hM y hy) ω z,readTwig,
          readSlot_one D u q (pairSlot t a b) (CompactTree.twig y) A M a ha hpair.1 (hM a ha) ω z,readPairSlot_left _ hab,
          readSlot_one D u q (pairSlot t a b) (CompactTree.twig y) A M b hb hpair.2 (hM b hb) ω z,readPairSlot_right _ hab,
          S.readPhysicalLeaf_pivot D A M x hx hA (hM x hx) (ω,z)]
        rfl
      rw [twoSlots_endpoint D hρ huq (pairSlot t a b) (CompactTree.twig y) (pairSlot_ordered hu a b) trivial
        A M F hM (fun σ z v => pairSlot_eval D t a b (localPower D t w m) z*localPower D q 1 j (σ,v)) hread]
      apply integral_congr_ae (.of_forall fun ω => ?_)
      change (∫ σ, ∫ τ, pairSlot_eval D t a b (localPower D t w m) σ*fixedArmPayoff D q j ω τ
        ∂trialSlotKernel D q (CompactTree.twig y) ω ∂trialSlotKernel D u (pairSlot t a b) ω) = G ω*K ω
      simp_rw [integral_const_mul,integral_mul_const]
      rfl
  change namedTrialEndpoint D hρ M F ((pairBranchSlots t u q a b y).plug (.leaf A)) = _
  rw [hFirst]
  change (∫ ω, (G*K) ω ∂physicalLaw D) = _
  rw [← Energy.integral_measure_completion _ (G*K) ((branchLocalRead_measurable D t u w m a b).mul
    (fixedArmRead_measurable D q j y))]
  apply integral_congr_ae
  filter_upwards [trialSlot_pair_projection D hN hρ hu a b (localPower D t w m)] with ω hω
  change G ω * K ω = _
  have hG : G ω = (law D)[pathPairRead D t (localPower D t w m) | past D u] ω := hω
  have hK : K ω = fixedPairPower D q j ω := fixedArmRead_eq D q j y ω
  have he : pathPairRead D t (localPower D t w m) = sidePair D t w m := funext (pathPairRead_power D t w m)
  rw [hG,hK,he]

end
end SKSharp.Heat.Spine
