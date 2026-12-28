module
public import HeatFarPivotChart
public import HeatThreeTwigNames

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open CompactShape SKSharp.Thermal SKSharp.Path SKSharp.Moving

variable {X : Type} (D : Trial)

abbrev leafPairSlots (t u q : Level) (a b y : X) : Spine X :=
  if q≤t then threeTwigs q t u y a b
  else if q≤u then threeTwigs t q u a y b
  else threeTwigs t u q a b y

def localLeafRead (t u : Level) (w : ℝ) (m : ℕ) (a b : X) (ω : Sample D) : ℝ :=
  ∫ τ, ∫ σ, localPower D t w m (τ,σ) ∂trialSlotKernel D u (CompactTree.twig b) ω
    ∂trialSlotKernel D t (CompactTree.twig a) ω

theorem localLeafRead_measurable (t u : Level) (w : ℝ) (m : ℕ) (a b : X) :
    Measurable (localLeafRead D t u w m a b) := by
  let K : Kernel (Sample D) (Configuration D.N) := trialSlotKernel D t (CompactTree.twig a)
  let J : Kernel (Sample D) (Configuration D.N) := trialSlotKernel D u (CompactTree.twig b)
  let hK : IsMarkovKernel K := trialSlotKernel_markov D t (CompactTree.twig a)
  let hKF : IsFiniteKernel K := ⟨1,ENNReal.one_lt_top,fun ω => ((hK.isProbabilityMeasure ω).measure_univ).le⟩
  let hKS : IsSFiniteKernel K := @Kernel.IsFiniteKernel.isSFiniteKernel (Sample D) (Configuration D.N) _ _ K hKF
  let _ : IsMarkovKernel J := trialSlotKernel_markov D u (CompactTree.twig b)
  let L : Kernel (Sample D × Configuration D.N) (Configuration D.N) := J.comap Prod.fst measurable_fst
  let hL : IsMarkovKernel L := Kernel.IsMarkovKernel.comap J measurable_fst
  let hLF : IsFiniteKernel L := ⟨1,ENNReal.one_lt_top,fun ω => ((hL.isProbabilityMeasure ω).measure_univ).le⟩
  let hLS : IsSFiniteKernel L := @Kernel.IsFiniteKernel.isSFiniteKernel (Sample D × Configuration D.N) (Configuration D.N) _ _ L hLF
  let f := fun z : (Sample D × Configuration D.N) × Configuration D.N => localPower D t w m (z.1.2,z.2)
  have hf : Measurable f := (measurable_of_finite (localPower D t w m)).comp (measurable_fst.snd.prodMk measurable_snd)
  let g (z : Sample D × Configuration D.N) := ∫ σ, f (z,σ) ∂L z
  have hg : Measurable g := (@StronglyMeasurable.integral_kernel_prod_right'
    (Sample D × Configuration D.N) (Configuration D.N) _ _ L ℝ _ hLS _ f hf.stronglyMeasurable).measurable
  have he : localLeafRead D t u w m a b = fun ω => ∫ τ, g (ω,τ)∂K ω := by
    funext ω
    unfold localLeafRead
    apply integral_congr_ae (.of_forall fun τ => ?_)
    unfold g L
    rw [Kernel.comap_apply]
    rfl
  rw [he]
  exact (@StronglyMeasurable.integral_kernel_prod_right'
    (Sample D) (Configuration D.N) _ _ K ℝ _ hKS _ g hg.stronglyMeasurable).measurable

theorem localPower_swap (t : Level) (w : ℝ) (m : ℕ) (x y : Configuration D.N) :
    localPower D t w m (x,y)=localPower D t w m (y,x) := by
  unfold localPower overlap
  dsimp only
  simp_rw [mul_comm (Paper.spinSign (x _)) (Paper.spinSign (y _))]

set_option backward.isDefEq.respectTransparency false in
theorem localLeafRead_eq (t u : Level) (w : ℝ) (m : ℕ) (a b : X) (ω : Sample D) :
    localLeafRead D t u w m a b ω=localRedraw D t u w m ω := by
  unfold localLeafRead
  simp_rw [trialSlot_twig]
  change (∫ τ : Configuration D.N, ∫ σ : Configuration D.N, localPower D t w m (τ,σ) ∂draw D u ω ∂draw D t ω) = _
  rw [integral_integral_swap (f := fun τ σ => localPower D t w m (τ,σ)) Integrable.of_finite]
  unfold localRedraw Path.read
  apply integral_congr_ae (.of_forall fun σ => ?_)
  unfold oneLeaf Path.read
  apply integral_congr_ae (.of_forall fun τ => ?_)
  exact localPower_swap D t w m τ σ

set_option backward.isDefEq.respectTransparency false in
theorem leafPair_readout (hρ : 0<D.ρ) {t u : Level} (htu : t≤u) (q : Level)
    (w : ℝ) (m j : ℕ) {a b x y : X} (M : Finset X)
    (ha : a∈M) (hb : b∈M) (hx : x∈M) (hy : y∈M)
    (hM : ∀ z∈M, ((leafPairSlots t u q a b y).plug (CompactTree.twig x)).labels.count z=1) :
    namedTrialEndpoint D hρ M (productPairPayoff D t q w m j a b x y M)
      ((leafPairSlots t u q a b y).plug (CompactTree.twig x)) =
      ∫ ω, localRedraw D t u w m ω * fixedPairPower D q j ω ∂law D := by
  let F := productPairPayoff D t q w m j a b x y M
  let G := localLeafRead D t u w m a b
  let K := fixedArmRead D q j y
  have hFirst : namedTrialEndpoint D hρ M F ((leafPairSlots t u q a b y).plug (CompactTree.twig x)) =
      ∫ ω, G ω*K ω ∂physicalLaw D := by
    by_cases hqt : q≤t
    · simp only [leafPairSlots,ite_eq_left hqt] at hM ⊢
      unfold F productPairPayoff
      rw [threeTwigs_named D hρ hqt htu y a b x M hy ha hb hx hM
        (fun σ Y A B => localPower D t w m (A,B)*localPower D q 1 j (σ,Y))]
      apply integral_congr_ae (.of_forall fun ω => ?_)
      unfold G K localLeafRead fixedArmRead fixedArmPayoff
      simp_rw [trialSlot_twig,integral_mul_const]
      rw [integral_const_mul]
      rfl
    · by_cases hqu : q≤u
      · simp only [leafPairSlots,ite_eq_right hqt,ite_eq_left hqu] at hM ⊢
        unfold F productPairPayoff
        rw [threeTwigs_named D hρ (lt_of_not_ge hqt).le hqu a y b x M ha hy hb hx hM
          (fun σ A Y B => localPower D t w m (A,B)*localPower D q 1 j (σ,Y))]
        apply integral_congr_ae (.of_forall fun ω => ?_)
        unfold G K localLeafRead fixedArmRead fixedArmPayoff
        simp_rw [trialSlot_twig,integral_mul_const,integral_const_mul]
        rw [integral_mul_const]
        rfl
      · simp only [leafPairSlots,ite_eq_right hqt,ite_eq_right hqu] at hM ⊢
        unfold F productPairPayoff
        rw [threeTwigs_named D hρ htu (lt_of_not_ge hqu).le a b y x M ha hb hy hx hM
          (fun σ A B Y => localPower D t w m (A,B)*localPower D q 1 j (σ,Y))]
        apply integral_congr_ae (.of_forall fun ω => ?_)
        unfold G K localLeafRead fixedArmRead fixedArmPayoff
        simp_rw [trialSlot_twig,integral_const_mul,integral_mul_const]
        rfl
  rw [hFirst]
  change (∫ ω, (G*K) ω ∂physicalLaw D) = _
  rw [← Energy.integral_measure_completion _ (G*K) ((localLeafRead_measurable D t u w m a b).mul
    (fixedArmRead_measurable D q j y))]
  exact integral_congr_ae (.of_forall fun ω =>
    congrArg₂ (·*·) (localLeafRead_eq D t u w m a b ω) (fixedArmRead_eq D q j y ω))

end
end SKSharp.Heat.Spine
