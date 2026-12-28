module
public import HeatFarPairChart

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open CompactShape SKSharp.Thermal SKSharp.Path

variable {X : Type} (D : Trial)

abbrev pivotPairSlots (t q : Level) (b y : X) : Spine X :=
  if t≤q then twoSlots t q (CompactTree.twig b) (CompactTree.twig y)
  else twoSlots q t (CompactTree.twig y) (CompactTree.twig b)

def localPivotRead (t : Level) (w : ℝ) (m : ℕ) (b : X) (ω : Sample D) : ℝ :=
  ∫ τ, localPower D t w m (ω.2,τ) ∂trialSlotKernel D t (CompactTree.twig b) ω

theorem localPivotRead_measurable (t : Level) (w : ℝ) (m : ℕ) (b : X) : Measurable (localPivotRead D t w m b) := by
  let _ := trialSlotKernel_markov D t (CompactTree.twig b)
  let G : Sample D × Configuration D.N → ℝ := fun z => localPower D t w m (z.1.2,z.2)
  have hG : Measurable G := (measurable_of_finite (localPower D t w m)).comp (measurable_fst.snd.prodMk measurable_snd)
  exact (hG.stronglyMeasurable.integral_kernel_prod_right' (κ := trialSlotKernel D t (CompactTree.twig b))).measurable

theorem localPivotRead_eq (t : Level) (w : ℝ) (m : ℕ) (b : X) (ω : Sample D) :
    localPivotRead D t w m b ω = oneLeaf D t w m ω := by
  unfold localPivotRead
  rw [trialSlot_twig]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem pivotPair_readout (hρ : 0<D.ρ) (t q : Level) (w : ℝ) (m j : ℕ) {a b x y : X}
    (M : Finset X) (ha : a∈M) (hb : b∈M) (hx : x∈M) (hy : y∈M)
    (hM : ∀ z∈M, ((pivotPairSlots t q b y).plug (.leaf (a ::ₘ {x}))).labels.count z=1) :
    namedTrialEndpoint D hρ M (productPairPayoff D t q w m j a b x y M)
      ((pivotPairSlots t q b y).plug (.leaf (a ::ₘ {x}))) =
      ∫ ω, oneLeaf D t w m ω * fixedPairPower D q j ω ∂law D := by
  let F := productPairPayoff D t q w m j a b x y M
  let G := localPivotRead D t w m b
  let K := fixedArmRead D q j y
  let A : Multiset X := a ::ₘ {x}
  have hA : a∈A := mem_cons_self _ _
  have hX : x∈A := mem_cons_of_mem (mem_singleton_self _)
  have hb' : b∈(CompactTree.twig b).labels := by simp [CompactTree.twig,CompactTree.labels]
  have hy' : y∈(CompactTree.twig y).labels := by simp [CompactTree.twig,CompactTree.labels]
  have hFirst : namedTrialEndpoint D hρ M F ((pivotPairSlots t q b y).plug (.leaf A)) = ∫ ω, G ω*K ω ∂physicalLaw D := by
    by_cases htq : t≤q
    · simp only [pivotPairSlots,ite_eq_left htq] at hM ⊢
      let S := twoSlots t q (CompactTree.twig b) (CompactTree.twig y)
      have hread (ω : Sample D) (z : SideOutcome D.N S) :
          F (readNames M (S.sideSpinShape A) (S.readPhysicalLeaf D A (ω,z))) =
            localPower D t w m (ω.2,slotOneRead D t q _ _ z)*fixedArmPayoff D q j ω (slotTwoRead D t q _ _ z) := by
        unfold F productPairPayoff
        rw [S.readPhysicalLeaf_pivot D A M a ha hA (hM a ha) (ω,z),S.readPhysicalLeaf_pivot D A M x hx hX (hM x hx) (ω,z),
          readSlot_one D t q (CompactTree.twig b) (CompactTree.twig y) A M b hb hb' (hM b hb) ω z,readTwig,
          readSlot_two D t q (CompactTree.twig b) (CompactTree.twig y) A M y hy hy' (hM y hy) ω z,readTwig]
        rfl
      rw [twoSlots_endpoint D hρ htq (CompactTree.twig b) (CompactTree.twig y) trivial trivial
        A M F hM (fun σ v z => localPower D t w m (σ,v)*localPower D q 1 j (σ,z)) hread]
      apply integral_congr_ae (.of_forall fun ω => ?_)
      change (∫ τ, ∫ σ, localPower D t w m (ω.2,τ)*fixedArmPayoff D q j ω σ
        ∂trialSlotKernel D q (CompactTree.twig y) ω ∂trialSlotKernel D t (CompactTree.twig b) ω) = G ω*K ω
      simp_rw [integral_const_mul,integral_mul_const]
      rfl
    · have hqt := (lt_of_not_ge htq).le
      simp only [pivotPairSlots,ite_eq_right htq] at hM ⊢
      let S := twoSlots q t (CompactTree.twig y) (CompactTree.twig b)
      have hread (ω : Sample D) (z : SideOutcome D.N S) :
          F (readNames M (S.sideSpinShape A) (S.readPhysicalLeaf D A (ω,z))) =
            localPower D t w m (ω.2,slotTwoRead D q t _ _ z)*fixedArmPayoff D q j ω (slotOneRead D q t _ _ z) := by
        unfold F productPairPayoff
        rw [S.readPhysicalLeaf_pivot D A M a ha hA (hM a ha) (ω,z),S.readPhysicalLeaf_pivot D A M x hx hX (hM x hx) (ω,z),
          readSlot_two D q t (CompactTree.twig y) (CompactTree.twig b) A M b hb hb' (hM b hb) ω z,readTwig,
          readSlot_one D q t (CompactTree.twig y) (CompactTree.twig b) A M y hy hy' (hM y hy) ω z,readTwig]
        rfl
      rw [twoSlots_endpoint D hρ hqt (CompactTree.twig y) (CompactTree.twig b) trivial trivial
        A M F hM (fun σ v z => localPower D t w m (σ,z)*localPower D q 1 j (σ,v)) hread]
      apply integral_congr_ae (.of_forall fun ω => ?_)
      change (∫ τ, ∫ σ, localPower D t w m (ω.2,σ)*fixedArmPayoff D q j ω τ
        ∂trialSlotKernel D t (CompactTree.twig b) ω ∂trialSlotKernel D q (CompactTree.twig y) ω) = G ω*K ω
      simp_rw [integral_mul_const]
      rw [integral_const_mul]
      rfl
  change namedTrialEndpoint D hρ M F ((pivotPairSlots t q b y).plug (.leaf A)) = _
  rw [hFirst]
  change (∫ ω, (G*K) ω ∂physicalLaw D) = _
  rw [← Energy.integral_measure_completion _ (G*K) ((localPivotRead_measurable D t w m b).mul
    (fixedArmRead_measurable D q j y))]
  exact integral_congr_ae (.of_forall fun ω =>
    congrArg₂ (·*·) (localPivotRead_eq D t w m b ω) (fixedArmRead_eq D q j y ω))

end
end SKSharp.Heat.Spine
