module
public import SX.Short.Statements.ShiftWindows

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter Multiset SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.UpperFlank SKSharp.Scalar SKSharp.Moving SKSharp.Heat.Cubic
open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.CompactTree SKSharp.Heat.Spine
open SKSharp.Heat.Placement SKSharp.Heat.Sites SKSharp.Heat.MarkedNames
open SKSharp.Thermal SKSharp.Cavity SKSharp.Path
open scoped Classical

noncomputable section

set_option maxHeartbeats 1000000

private theorem frame_order_weak {X : Type} {k : ℕ} (S : Spine X) (p : ClockLevel)
    (B : Fin k → CompactTree X)
    (ho : Deletion.Ordered 0 (S.plug (.fork p (indexedForest B)))) :
    S.ordered 0 ∧ S.cut 0 ≤ p ∧ ∀ i, clockOrdered p (shapeOf (B i)).1 (shapeOf (B i)).2 := by
  have h := S.ordered_plug_split 0 (.fork p (indexedForest B)) ho
  exact ⟨(scalarSpineOrdered_iff S 0).mp h.1, h.2.1,
    fun i => SKSharp.Heat.Sites.forward p (B i) (weakIndexed_child B p h.2.2 i)⟩

private theorem frame_child_weak {X : Type} {k : ℕ} (S : Spine X) (p : ClockLevel)
    (B : Fin k → CompactTree X)
    (ho : Deletion.Ordered 0 (S.plug (.fork p (indexedForest B)))) (i : Fin k) :
    Deletion.Ordered p (B i) :=
  weakIndexed_child B p (S.ordered_plug_split 0 (.fork p (indexedForest B)) ho).2.2 i

private theorem productMoment_active_weak {O : Type} (D : Trial) {k : ℕ}
    {S : Spine (Name O)} {p p' : Level} {T : Fin k → CompactTree (Name O)} {i j : ℕ}
    {r s : Fin k} (ht : 0 < D.ρ) (hpp : p ≤ p')
    (ho : Deletion.Ordered 0 (physicalFork S p T)) (ho' : Deletion.Ordered 0 (physicalFork S p' T))
    (hn : (physicalFork S p T).labels.Nodup)
    (G : (O → Configuration D.N) → ℝ) (hG : SideTest D S G)
    (hA : ∀ m ∈ ({i,j} : Labels), markLeft m ∈ (physicalFork S p T).labels ∧
      markRight m ∈ (physicalFork S p T).labels)
    (hSame : ∀ m ∈ ({i,j} : Labels), sitePairPayoff D (physicalFork S p T) m =
      sitePairPayoff D (physicalFork S p' T) m)
    (hc : Compatible T {i,j} markLeft markRight) (h : TwoUsed T markLeft markRight i j r s) :
    productMoment D ht G {i,j} (physicalFork S p' T) - productMoment D ht G {i,j} (physicalFork S p T) =
      twoValue D (sitePairPayoff D (physicalFork S p T)) (G ∘ old) S T markLeft markRight i j r s p p' := by
  have h₀ := frame_order_weak S p T ho
  have h₁ := frame_order_weak S p' T ho'
  have hclock (q : Level) (hq : q ∈ ({p,p'} : Finset Level)) : (physicalFork S q T).forward 0 := by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact SKSharp.Heat.Sites.forward 0 _ ho
    · obtain rfl := Finset.mem_singleton.mp hq
      exact SKSharp.Heat.Sites.forward 0 _ ho'
  have eij : @insert ℕ (Finset ℕ) (@Finset.instInsert ℕ (fun a b => Classical.propDecidable (a=b))) i {j}
      = ({i,j} : Finset ℕ) := by
    ext m
    simp
  let E := S.labels.toFinset
  have hG' (u v : Name O → Configuration D.N) (hu : ∀ z ∈ E, u z = v z) :
      (G ∘ old) u = (G ∘ old) v := hG u v (fun x hx => hu x (Multiset.mem_toFinset.mpr hx))
  have he := forkPairValue_active D ht S h₀.1 h₀.2.1 hpp T h₀.2.2 h₁.2.2 hn hclock i j markLeft
    markRight (sitePairPayoff D (physicalFork S p T)) (G ∘ old) E hG'
    (fun _ hz => Multiset.mem_toFinset.mp hz) (by rw [eij]; exact hA) (by rw [eij]; exact hc) h
  dsimp only at he
  rw [eij] at he
  refine Eq.trans ?_ he
  apply congrArg (· - productMoment D ht G {i,j} (physicalFork S p T))
  unfold productMoment forkPairValue
  congr 1
  funext z
  apply congrArg (G (old z) * ·)
  refine Finset.prod_congr rfl fun m hm => ?_
  rw [hSame m hm]
  rfl

private theorem armDelta_weak {O : Type} {k : ℕ} (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {S : Spine (Name O)} {T : Fin k → CompactTree (Name O)} {q p : Level} (hqp : q ≤ p)
    (ho : Deletion.Ordered 0 (physicalFork S p T)) (hn : (physicalFork S q T).labels.Nodup)
    {i : ℕ} {r : Fin k} {x : Name O} (h : OutsideOne S T i r x) (ζ : SideOutcome D.N S) :
    armDelta D S T r (markLeft i) (markRight i) (sitePairPayoff D (physicalFork S q T) i) ζ q p
      =ᵐ[physicalLaw D] fun ω => terminalIncrement D q p (ω,sideSpin D S ζ x) := by
  let _ : DecidableEq (Name O) := Classical.decEq _
  let W := (.fork q (indexedForest T) : CompactTree (Name O))
  let c := expectedSelfOverlap D ((S.plug W).sharedLevel (markLeft i) (markRight i))
  have hT := (frame_order_weak S p T ho).2.2 r
  have hX := h.inactive hn
  have hW : x ∉ W.labels := (activeChild_none T x).mp hX
  have hFork := forest_nodup hn
  have hNodup := child_nodup hFork r
  have hY (y : Name O) (hy : y ∈ (T r).labels) : ¬(S.plug W).shareLeaf x y := by
    have hyW : y ∈ W.labels := (mem_indexedForest_labels T y).mpr ⟨r,hy⟩
    rw [S.shareLeaf_plug W x y (S.omitsOutside_of_plug_nodup W hn hyW)]
    exact fun hyS => hW (SKSharp.Scalar.shareLeaf_mem_labels x y W hyS).1
  rcases h.arms with ⟨he,hy⟩|⟨he,hy⟩
  · have hsep : ¬(physicalFork S q T).shareLeaf (markLeft i) (markRight i) := by
      rw [he]
      exact hY _ hy
    have hPay : sitePairPayoff D (physicalFork S q T) i = fun σ τ => overlap D.N σ τ-c := by
      funext σ τ
      unfold sitePairPayoff
      rw [ite_eq_right hsep]
    have hyCount : (T r).labels.count (markRight i) = 1 := by
      have h₁ := Multiset.nodup_iff_count_le_one.mp hNodup (markRight i)
      have h₂ := Multiset.count_pos.mpr hy
      omega
    rw [hPay,he]
    exact earlierArmDelta D hN hρ hqp S T r hT x _ hX
      ((activeChild_some T hFork _ _).mpr hy) hyCount c ζ
  · have hsep : ¬(physicalFork S q T).shareLeaf (markLeft i) (markRight i) := by
      rw [he,CompactTree.shareLeaf_comm]
      exact hY _ hy
    have hPay : sitePairPayoff D (physicalFork S q T) i = fun σ τ => overlap D.N σ τ-c := by
      funext σ τ
      unfold sitePairPayoff
      rw [ite_eq_right hsep]
    have hyCount : (T r).labels.count (markLeft i) = 1 := by
      have h₁ := Multiset.nodup_iff_count_le_one.mp hNodup (markLeft i)
      have h₂ := Multiset.count_pos.mpr hy
      omega
    rw [hPay,he]
    exact earlierArmDelta_swap D hN hρ hqp S T r hT x _ hX
      ((activeChild_some T hFork _ _).mpr hy) hyCount c ζ

private theorem productMoment_mixed_weak {O : Type} {k : ℕ} (D : Trial) (hN : 2 ≤ D.N)
    (hρ : 0 < D.ρ)
    {S : Spine (Name O)} {T : Fin k → CompactTree (Name O)} {q p : Level} (hqp : q ≤ p)
    (ho : Deletion.Ordered 0 (physicalFork S q T)) (ho' : Deletion.Ordered 0 (physicalFork S p T))
    (hn : (physicalFork S q T).labels.Nodup)
    (G : (O → Configuration D.N) → ℝ) (hG : SideTest D S G)
    {i j : ℕ} {r s : Fin k} (hrs : r ≠ s)
    {x : Name O} (he : OutsideOne S T i r x) (hl : Inside T j s) (hs : (T s).orderedForks) :
    productMoment D hρ G {i,j} (physicalFork S p T) - productMoment D hρ G {i,j} (physicalFork S q T) =
      ∑ ζ, ∫ ω, trialSideMass D S ζ ω * G (old (sideSpin D S ζ)) *
        (terminalIncrement D q p (ω, sideSpin D S ζ x) *
          forecastDiff hN hρ q p (internalTime (T s) j) ω) ∂Path.law D := by
  have hFork := forest_nodup hn
  have hI := he.evidence hn
  have hUsed : TwoUsed T markLeft markRight i j r s := ⟨hI.1,hl.child hFork,hrs⟩
  have hC : Compatible T {i,j} markLeft markRight := by
    intro m hm t ht
    rcases Finset.mem_insert.mp hm with rfl|hm
    · obtain rfl := Option.some.inj (ht.symm.trans hI.1)
      exact ⟨hI.2.1,hI.2.2.1⟩
    · obtain rfl := Finset.mem_singleton.mp hm
      obtain rfl := Option.some.inj (ht.symm.trans (hl.child hFork))
      exact ⟨Or.inr ((activeChild_some T hFork _ _).mpr hl.first),
        Or.inr ((activeChild_some T hFork _ _).mpr hl.second)⟩
  have hA : ∀ m∈({i,j}:Labels),markLeft m∈(physicalFork S q T).labels ∧
      markRight m∈(physicalFork S q T).labels := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl|hm
    · exact hI.2.2.2
    · obtain rfl := Finset.mem_singleton.mp hm
      exact ⟨S.mem_plug _ ((mem_indexedForest_labels T _).mpr ⟨s,hl.first⟩),
        S.mem_plug _ ((mem_indexedForest_labels T _).mpr ⟨s,hl.second⟩)⟩
  rw [productMoment_active_weak D hρ hqp ho ho' hn G hG hA (compatible_payoff D hn hA hC p) hC hUsed]
  unfold twoValue
  refine Finset.sum_congr rfl fun ζ _ => ?_
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  have hm : Measurable (trialSideMass D S ζ) :=
    ((S.trialSideKernel D).measurable_coe (measurableSet_singleton ζ)).ennreal_toReal
  have hA (m : ℕ) (l : Fin k) (F : Configuration D.N → Configuration D.N → ℝ) :
      Measurable (armDelta D S T l (markLeft m) (markRight m) F ζ q p) :=
    (armProjection_measurable D p _ _ _).sub (armProjection_measurable D q _ _ _)
  have hmeas : Measurable (fun ω : Sample D => trialSideMass D S ζ ω * (G ∘ old) (sideSpin D S ζ) *
      (armDelta D S T r (markLeft i) (markRight i) (sitePairPayoff D (physicalFork S q T) i) ζ q p ω *
        armDelta D S T s (markLeft j) (markRight j) (sitePairPayoff D (physicalFork S q T) j) ζ q p ω)) :=
    (hm.mul_const _).mul ((hA i r _).mul (hA j s _))
  refine (Thermal.integralCompletion (physicalLaw D) hmeas).symm.trans ?_
  apply integral_congr_ae
  have hT : (T s).forward p := (frame_order_weak S p T ho').2.2 s
  have hLate := laterArmDelta D hN hρ hqp S T s hT hs (child_nodup hFork s) hFork
    hl.distinct hl.first hl.second hl.split ζ
  rw [← inside_test D hn hl] at hLate
  filter_upwards [armDelta_weak D hN hρ hqp ho' hn he ζ, hLate] with ω h1 h2
  simp only [Function.comp]
  rw [show _ = _ from h1, show _ = _ from h2]

private theorem point_measurable {D : Trial} {f : Sample D → ℝ} (hf : Measurable f) :
    Measurable (fun ω : Point D => f ω) := fun _ hs => (hf hs).nullMeasurableSet

private theorem side_fubini {X : Type} (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (S : Spine X) (Gc : (X → Configuration D.N) → ℝ) (x : X) (q₀ p₀ : Level)
    (ν : Measure Level) [IsFiniteMeasure ν] (g : Level → ℝ) (hgm : Measurable g)
    (hg : Integrable g ν) :
    (∫ q, g q * ∑ ζ, ∫ ω, trialSideMass D S ζ ω * Gc (sideSpin D S ζ) *
        (terminalIncrement D q₀ p₀ (ω, sideSpin D S ζ x) * forecastDiff hN hρ q₀ p₀ q ω)
          ∂Path.law D ∂ν) =
      ∫ ω, ∫ y, Gc (fun o => S.readSide y o) * (terminalIncrement D q₀ p₀ (ω, S.readSide y x) *
        ∫ q, g q * forecastDiff hN hρ q₀ p₀ q ω ∂ν) ∂S.trialSideKernel D ω ∂Path.law D := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  have _ := S.trialSideKernel_markov D
  let P := Path.law D
  let F : Level → Point D → ℝ := forecastDiff hN hρ q₀ p₀
  have hF : Measurable (Function.uncurry F) := forecastDiff_meas hN hρ q₀ p₀
  have hFb (q : Level) (ω : Point D) : |F q ω| ≤ 8 := forecastDiff_bound hN hρ q₀ p₀ q ω
  let A : SideOutcome D.N S → Point D → ℝ := fun ζ ω =>
    trialSideMass D S ζ ω * Gc (sideSpin D S ζ) * terminalIncrement D q₀ p₀ (ω, sideSpin D S ζ x)
  have hAm (ζ : SideOutcome D.N S) : Measurable (A ζ) := by
    have hm : Measurable (fun ω : Point D => trialSideMass D S ζ ω) :=
      point_measurable ((S.trialSideKernel D).measurable_coe (measurableSet_singleton ζ)).ennreal_toReal
    exact (hm.mul_const _).mul
      ((terminalIncrement_measurable D hN hρ q₀ p₀).comp (measurable_id.prodMk measurable_const))
  have hAb (ζ : SideOutcome D.N S) (ω : Point D) : |A ζ ω| ≤ |Gc (sideSpin D S ζ)| * 2 := by
    simp only [A, abs_mul]
    have h1 := trialSideMass_le_one D S ζ ω
    have h0 := trialSideMass_nonneg D S ζ ω
    have h2 := terminalIncrement_abs_le D q₀ p₀ (ω, sideSpin D S ζ x)
    rw [abs_of_nonneg h0]
    have hG := abs_nonneg (Gc (sideSpin D S ζ))
    have h3 := abs_nonneg (terminalIncrement D q₀ p₀ (ω, sideSpin D S ζ x))
    nlinarith [mul_le_mul h1 h2 h3 zero_le_one]
  have hInt (ζ : SideOutcome D.N S) :
      Integrable (Function.uncurry fun q ω => g q * (A ζ ω * F q ω)) (ν.prod P) := by
    refine (hg.comp_fst P).mul_bdd (c := |Gc (sideSpin D S ζ)| * 2 * 8) ?_ (.of_forall fun z => ?_)
    · exact (((hAm ζ).comp measurable_snd).mul hF).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hAb ζ z.2) (hFb z.1 z.2) (abs_nonneg _) (by positivity)
  let Φ : Point D → ℝ := fun ω => ∫ q, g q * F q ω ∂ν
  have hΦm : Measurable Φ :=
    (((hgm.comp measurable_fst).mul hF).stronglyMeasurable.integral_prod_left
      (f := fun q ω => g q * F q ω)).measurable
  have hΦb (ω : Point D) : |Φ ω| ≤ ∫ q, |g q| * 8 ∂ν := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hg.abs.mul_const 8) (.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hFb q ω) (abs_nonneg _)

  have hR : (fun ω => ∫ y, Gc (fun o => S.readSide y o) * (terminalIncrement D q₀ p₀
      (ω, S.readSide y x) * Φ ω) ∂S.trialSideKernel D ω) = fun ω => ∑ ζ, A ζ ω * Φ ω := by
    funext ω
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    have e1 : (fun o => S.readSide ζ o) = sideSpin D S ζ := rfl
    have e2 : S.readSide ζ x = sideSpin D S ζ x := rfl
    simp only [A, smul_eq_mul, trialSideMass]
    rw [e1, e2]
    ring
  change _ = ∫ ω, (fun ω => ∫ y, Gc (fun o => S.readSide y o) * (terminalIncrement D q₀ p₀
      (ω, S.readSide y x) * Φ ω) ∂S.trialSideKernel D ω) ω ∂P
  rw [hR, integral_finsetSum _ (fun ζ _ => ?_)]
  swap
  · refine Integrable.of_bound ((hAm ζ).mul hΦm).aestronglyMeasurable
      ((|Gc (sideSpin D S ζ)| * 2) * ∫ q, |g q| * 8 ∂ν) (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hAb ζ ω) (hΦb ω) (abs_nonneg _) (by positivity)
  have hL : (fun q => g q * ∑ ζ, ∫ ω, trialSideMass D S ζ ω * Gc (sideSpin D S ζ) *
        (terminalIncrement D q₀ p₀ (ω, sideSpin D S ζ x) * forecastDiff hN hρ q₀ p₀ q ω) ∂P) =
      fun q => ∑ ζ, ∫ ω, g q * (A ζ ω * F q ω) ∂P := by
    funext q
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    rw [← integral_const_mul]
    congr 1
    funext ω
    simp only [A, F]
    ring
  rw [hL, integral_finsetSum (f := fun ζ q => ∫ ω, g q * (A ζ ω * F q ω) ∂P) _
    (fun ζ _ => (hInt ζ).integral_prod_left)]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [integral_integral_swap (hInt ζ)]
  congr 1
  funext ω
  rw [← integral_const_mul]
  congr 1
  funext q
  ring

mutual
  private theorem strict_tree {X : Type} (τ : Times) (a : Level) :
      ∀ (T : CompactTree X), Deletion.Ordered a (T.retimeClocks τ) →
        (windowForks univ T).Nodup →
        (∀ u ∈ T.forkNodes, ∀ v ∈ T.forkNodes, τ u = τ v → u = v) →
        (T.retimeClocks τ).orderedForks
    | .leaf _, _, _, _ => by simp [CompactTree.retimeClocks, orderedForks]
    | .fork p cs, ho, hn, hi => by
      simp only [CompactTree.retimeClocks, orderedForks] at ho ⊢
      simp only [windowForks, Set.mem_univ, ite_true, Multiset.nodup_cons] at hn
      have hp : p ∉ forestForkNodes cs := fun h =>
        hn.1 ((CompactForest.mem_windowForks _ _ _).mpr ⟨Set.mem_univ _, h⟩)
      exact strict_forest τ p cs ho.2 hn.2 (by simpa [forkNodes] using hi) hp
    termination_by structural T => T

  private theorem strict_forest {X : Type} (τ : Times) (p : Level) :
      ∀ (cs : CompactForest X), Deletion.OrderedForest (τ p) (cs.retimeClocks τ) →
        (CompactForest.windowForks univ cs).Nodup →
        (∀ u ∈ insert p (forestForkNodes cs), ∀ v ∈ insert p (forestForkNodes cs),
          τ u = τ v → u = v) →
        p ∉ forestForkNodes cs → orderedForest (τ p) (cs.retimeClocks τ)
    | .nil, _, _, _, _ => by simp [CompactForest.retimeClocks, orderedForest]
    | .cons T cs, ho, hn, hi, hp => by
      simp only [CompactForest.retimeClocks, orderedForest] at ho ⊢
      simp only [CompactForest.windowForks, Multiset.nodup_add] at hn
      simp only [forestForkNodes, Finset.mem_union, not_or] at hp
      have hiT : ∀ u ∈ T.forkNodes, ∀ v ∈ T.forkNodes, τ u = τ v → u = v := fun u hu v hv =>
        hi u (by simp [forestForkNodes, hu]) v (by simp [forestForkNodes, hv])
      have hics : ∀ u ∈ insert p (forestForkNodes cs), ∀ v ∈ insert p (forestForkNodes cs),
          τ u = τ v → u = v := fun u hu v hv => by
        refine hi u ?_ v ?_ <;> simp only [forestForkNodes, Finset.mem_insert, Finset.mem_union] at hu hv ⊢
        · tauto
        · tauto
      refine ⟨?_, strict_tree τ (τ p) T ho.1 hn.1 hiT, strict_forest τ p cs ho.2 hn.2.1 hics hp.2⟩
      intro q ds hT
      cases T with
      | leaf _ => simp [CompactTree.retimeClocks] at hT
      | fork q' ds' =>
        simp only [CompactTree.retimeClocks, CompactTree.fork.injEq] at hT
        obtain ⟨rfl, -⟩ := hT
        have hle : τ p ≤ τ q' := ho.1.1
        have hq' : q' ∈ forestForkNodes (CompactForest.cons (CompactTree.fork q' ds') cs) := by
          simp [forestForkNodes, forkNodes]
        have hne : τ p ≠ τ q' := fun e => hp.1 (by
          have := hi p (Finset.mem_insert_self _ _) q' (Finset.mem_insert_of_mem hq') e
          subst this; simp [forkNodes])
        exact lt_of_le_of_ne hle hne
    termination_by structural cs => cs
end

private theorem jointPast_levels {h : ℕ} (v : Fin h → Level) :
    (jointPast v).map Prod.fst = List.ofFn v := by
  rw [jointPast, List.map_ofFn]
  rfl

private theorem retime_comb {X : Type} (g : Times) (x y : X) (p : Level) (L : Observations X) :
    (combTree x y p L).retimeClocks g = combTree x y (g p) (L.map fun z => (g z.1, z.2)) := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    obtain ⟨q, a, b⟩ := z
    rw [comb_cons, List.map_cons, comb_cons]
    simp only [CompactTree.retimeClocks, CompactForest.retimeClocks, retimeTwig, ih]

private theorem comb_ordered_weak {X : Type} (x y : X) (p : Level) (L : Observations X) (q : Level)
    (h : List.Pairwise (· ≤ ·) (q :: (L.map Prod.fst ++ [p]))) :
    Deletion.Ordered q (combTree x y p L) := by
  induction L generalizing q with
  | nil => simpa [comb_empty, Scalar.scalarPairTree, twig, Deletion.Ordered, Deletion.OrderedForest] using h
  | cons z L ih =>
    obtain ⟨r, a, b⟩ := z
    rw [comb_cons]
    exact ⟨(List.pairwise_cons.mp h).1 r (by simp), trivial, trivial,
      ih r (List.pairwise_cons.mp h).2, trivial⟩

private theorem joint_ordered_weak {D : Trial} {h : ℕ} {t : JointTimes h}
    (ht : t ∈ jointDomain D h (· ≤ ·)) :
    Deletion.Ordered 0 (jointTree t) := by
  unfold jointTree
  apply comb_ordered_weak
  rw [jointPast_levels]
  exact List.pairwise_cons.mpr ⟨fun _ _ => bot_le, ht.1⟩

private theorem fold_clock_fixed {h : ℕ} (v : Fin h → Level) (t : JointTimes h)
    (L : List (Fin h)) (σ : Times) (q : Level) (hq : ∀ i ∈ L, v i ≠ q) :
    (L.foldl (fun τ i => Function.update τ (v i) (t.1 i)) σ) q = σ q := by
  induction L generalizing σ with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldl_cons, ih _ (fun j hj => hq j (List.mem_cons_of_mem _ hj)),
      Function.update_of_ne (hq _ List.mem_cons_self).symm]

private theorem fold_clock_read {h : ℕ} (v : Fin h → Level) (t : JointTimes h)
    (hv : Function.Injective v) (L : List (Fin h)) (σ : Times) (i : Fin h) (hi : i ∈ L) :
    (L.foldl (fun τ j => Function.update τ (v j) (t.1 j)) σ) (v i) = t.1 i := by
  induction L generalizing σ with
  | nil => simp at hi
  | cons j L ih =>
    rw [List.foldl_cons]
    by_cases hi' : i ∈ L
    · exact ih _ hi'
    · have he := (List.mem_cons.mp hi).resolve_right hi'
      subst j
      rw [fold_clock_fixed v t L _ _ (fun j hj he => by
        have hji : j = i := hv he
        exact hi' (hji ▸ hj)), Function.update_self]

private theorem fold_clock_update {h : ℕ} (v : Fin h → Level) (t : JointTimes h)
    (L : List (Fin h)) (σ : Times) (u q : Level) (hq : ∀ i, v i ≠ u) :
    L.foldl (fun τ i => Function.update τ (v i) (t.1 i)) (Function.update σ u q) =
      Function.update (L.foldl (fun τ i => Function.update τ (v i) (t.1 i)) σ) u q := by
  induction L generalizing σ with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldl_cons, List.foldl_cons, ← ih, Function.update_comm (Ne.symm (hq i))]

private theorem panel_fork {h a : ℕ} (c : ShortPanel h a) (q : Level) :
    q ∈ (jointTree (c.v,c.p)).forkNodes ↔ (∃ i, c.v i = q) ∨ q = c.p := by
  unfold jointTree
  rw [comb_forks, jointPast_levels, List.mem_ofFn]

private theorem panel_clocks {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    (∀ i, c.clock t σ (c.v i) = t.1 i) ∧ c.clock t σ c.p = t.2 ∧
      c.clock t σ 0 = 0 ∧ c.clock t σ 1 = 1 := by
  have hv : Function.Injective c.v := List.nodup_ofFn.mp
    ((List.nodup_append.mp (c.ordered.imp (fun h => ne_of_lt h))).1)
  have hlt (i : Fin h) : c.v i < c.p :=
    (List.pairwise_append.mp c.ordered).2.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _ (by simp)
  have hvi (i : Fin h) : c.v i ∈ Ioo (0 : Level) 1 :=
    c.interior _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have hp : c.p ∈ Ioo (0 : Level) 1 := c.interior _ (by simp)
  have h01 : (0 : Level) ≠ 1 := by
    intro e
    have he := congrArg (fun p : Level => (p : ℝ)) e
    norm_num at he
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · simp only [ShortPanel.clock, Function.update_of_ne (hvi i).2.ne,
      Function.update_of_ne (hvi i).1.ne', Function.update_of_ne (hlt i).ne]
    exact fold_clock_read c.v t hv _ _ _ (by simp)
  · simp only [ShortPanel.clock, Function.update_of_ne hp.2.ne,
      Function.update_of_ne hp.1.ne', Function.update_self]
  · simp only [ShortPanel.clock, Function.update_of_ne h01, Function.update_self]
  · simp only [ShortPanel.clock, Function.update_self]

private theorem panel_base_retime {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    (jointTree (c.v,c.p)).retimeClocks (c.clock t σ) = jointTree t := by
  obtain ⟨hv,hp,_,_⟩ := panel_clocks c t σ
  unfold jointTree
  rw [retime_comb, hp]
  congr 1
  rw [jointPast, List.map_ofFn, jointPast]
  congr 1
  funext i
  simp [hv i]

private theorem panel_clock_move {h a : ℕ} (c : ShortPanel h a) (v : Fin h → Level)
    (q q' : Level) (σ : Times) :
    c.clock (v,q') σ = Function.update (c.clock (v,q) σ) c.p q' := by
  have hp : c.p ∈ Ioo (0 : Level) 1 := c.interior _ (by simp)
  have h0 : c.p ≠ 0 := hp.1.ne'
  have h1 : c.p ≠ 1 := hp.2.ne
  funext r
  simp only [ShortPanel.clock, Function.update_apply]
  by_cases hr1 : r = 1
  · subst hr1; simp [h1.symm]
  · by_cases hr0 : r = 0
    · subst hr0; simp [h0.symm]
    · by_cases hrp : r = c.p
      · subst hrp; simp [h0, h1]
      · simp [hr1, hr0, hrp]

private theorem panel_clock_update {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times)
    (u q : Level) (hv : ∀ i, c.v i ≠ u) (hp : c.p ≠ u) (h0 : u ≠ 0) (h1 : u ≠ 1) :
    c.clock t (Function.update σ u q) = Function.update (c.clock t σ) u q := by
  simp only [ShortPanel.clock]
  rw [fold_clock_update c.v t _ σ u q hv, Function.update_comm hp.symm,
    Function.update_comm h0, Function.update_comm h1]

private theorem panel_clock_fixed {h a : ℕ} (c : ShortPanel h a) (t t' : JointTimes h) (σ : Times)
    (ℓ : Level) (hv : ∀ i, c.v i ≠ ℓ) (hp : ℓ ≠ c.p) :
    c.clock t σ ℓ = c.clock t' σ ℓ := by
  simp only [ShortPanel.clock, Function.update_apply]
  by_cases h1 : ℓ = 1
  · simp [h1]
  by_cases h0 : ℓ = 0
  · simp [h0]
  simp only [h1, h0, hp, ite_false]
  rw [fold_clock_fixed c.v t _ σ ℓ (fun i _ => hv i), fold_clock_fixed c.v t' _ σ ℓ (fun i _ => hv i)]

mutual
  private theorem weak_step {X : Type} (γ : Times) (x : X) (u q : Level) (T : CompactTree X)
      {e : Step (CompactTree X)} (he : e ∈ steps x u q T)
      (hT : Deletion.Ordered (γ q) (T.retimeClocks γ)) (hE : e.draw.Allows γ) :
      Deletion.Ordered (γ q) (e.result.retimeClocks γ) := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · trivial
      · have hu : γ q < γ u := hE.1
        exact ⟨hu.le, trivial, trivial, trivial⟩
    | fork p P =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨e, he, rfl⟩ | rfl | rfl
      · exact ⟨hT.1, weak_forest γ x u p P he hT.2 hE⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · have hu : γ q < γ u ∧ γ u < γ p := hE
        exact ⟨hu.1.le, ⟨hu.2.le, hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem weak_forest {X : Type} (γ : Times) (x : X) (u q : Level) (P : CompactForest X)
      {e : Step (CompactForest X)} (he : e ∈ forestSteps x u q P)
      (hP : Deletion.OrderedForest (γ q) (P.retimeClocks γ)) (hE : e.draw.Allows γ) :
      Deletion.OrderedForest (γ q) (e.result.retimeClocks γ) := by
    cases P with
    | nil => simp [forestSteps] at he
    | cons T P =>
      simp only [forestSteps, List.mem_append, List.mem_map] at he
      rcases he with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact ⟨weak_step γ x u q T he hP.1 hE, hP.2⟩
      · exact ⟨hP.1, weak_forest γ x u q P he hP.2 hE⟩
  termination_by structural P
end

private theorem weak_route {X : Type} (γ : Times) {q : Level} {L : List (X × Level)}
    {T : CompactTree X} {R : Route X} (hR : R ∈ routes q L T)
    (hT : Deletion.Ordered (γ q) (T.retimeClocks γ)) (hA : R.allowed γ) :
    Deletion.Ordered (γ q) (R.tree.retimeClocks γ) := by
  induction L generalizing T R with
  | nil =>
    simp only [routes, List.mem_singleton] at hR
    subst R
    exact hT
  | cons z L ih =>
    obtain ⟨x,v⟩ := z
    rw [routes] at hR
    obtain ⟨e,he,hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hR
    exact ih (R := S) hS (weak_step γ x v q T he hT (hA _ List.mem_cons_self))
      (fun d hd => hA d (List.mem_cons_of_mem _ hd))

private theorem panel_forward {D : Trial} {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h}
    (hR : R ∈ c.rs) {t : JointTimes h} (ht : t ∈ jointDomain D h (· ≤ ·)) {σ : Times}
    (hL : c.legal R t σ) : Deletion.Ordered 0 (c.tree R t σ) := by
  have hb : Deletion.Ordered (c.clock t σ 0)
      ((jointTree (c.v,c.p)).retimeClocks (c.clock t σ)) := by
    rw [(panel_clocks c t σ).2.2.1, panel_base_retime]
    exact joint_ordered_weak ht
  have h := weak_route (c.clock t σ) hR hb hL
  rwa [(panel_clocks c t σ).2.2.1] at h

private theorem jointName_mem_jointTree {h : ℕ} (t : JointTimes h) (o : JointName h) :
    (Sum.inl o : Name (JointName h)) ∈ (jointTree t).labels := by
  rcases o with ⟨i, b⟩
  cases i with
  | none => cases b <;> simp [jointTree, jointPast, comb_labels]
  | some i => cases b <;> simp [jointTree, jointPast, comb_labels]

private theorem panel_clock_free {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times)
    (ℓ : Level) (hv : ∀ i, c.v i ≠ ℓ) (hp : ℓ ≠ c.p) (h0 : ℓ ≠ 0) (h1 : ℓ ≠ 1) :
    c.clock t σ ℓ = σ ℓ := by
  simp only [ShortPanel.clock, Function.update_apply, h1, h0, hp, ite_false]
  exact fold_clock_fixed c.v t _ σ ℓ (fun i _ => hv i)

private theorem coeff_bound {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x)
    {h : ℕ} (c : ShortPanel h 2) {R : ShortRoute h} (hR : R ∈ c.rs) :
    ∃ B, ∀ t σ, |c.coeff f R t σ| ≤ B := by
  let ν := freeMeasure x.D
  have _ : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
  let w := CompactWeights.ofFree x.D.s ν
  have hle (S : Set Level) : ν.real S ≤ ν.real univ := measureReal_mono (subset_univ _)
  have hw : w.Bounded (|x.D.s| + ν.real univ) (ν.real univ) := by
    refine ⟨by positivity, measureReal_nonneg, fun p => ?_, fun p => ?_, le_rfl⟩
    · change ‖x.D.s + ν.real (Iio p)‖ ≤ _
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg measureReal_nonneg]
      linarith [hle (Iio p)]
    · change ‖x.D.s + ν.real (Iic p)‖ ≤ _
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg measureReal_nonneg]
      linarith [hle (Iic p)]
  obtain M := route_coeff_bound hw hR
  set M0 := (1 + (1 + ((jointTree (c.v,c.p)).size + 2 * c.tags.length : ℕ)) *
    (|x.D.s| + ν.real univ)) ^ c.tags.length
  have hM0 : 0 ≤ M0 := (norm_nonneg _).trans (M id)
  have hpair : ∀ v : JointName h → Bool, |Heat.Sites.pair (none,false) (none,true) v| ≤ 1 := by
    intro v
    unfold Heat.Sites.pair Paper.spinSign
    split_ifs <;> norm_num
  refine ⟨M0 * cumulantBound (Finset.range 2), fun t σ => ?_⟩
  unfold ShortPanel.coeff
  rw [abs_mul]
  refine mul_le_mul ?_ (abs_scalarFactor _ _ _ hpair _ _) (abs_nonneg _) hM0
  rw [Route.factor_eq]
  split_ifs
  · rw [← Real.norm_eq_abs]
    exact M _
  · simpa using hM0

private theorem foldr_max_lt (f : Level → Level) (q : Level) :
    ∀ L : List Level, (L.map f).foldr max 0 < q ↔ 0 < q ∧ ∀ ℓ ∈ L, f ℓ < q
  | [] => by simp
  | b :: L => by
    rw [List.map_cons, List.foldr_cons, max_lt_iff, foldr_max_lt f q L]
    simp only [List.forall_mem_cons]
    tauto

private theorem lt_foldr_min (f : Level → Level) (q : Level) :
    ∀ L : List Level, q < (L.map f).foldr min 1 ↔ q < 1 ∧ ∀ ℓ ∈ L, q < f ℓ
  | [] => by simp
  | b :: L => by
    rw [List.map_cons, List.foldr_cons, lt_min_iff, lt_foldr_min f q L]
    simp only [List.forall_mem_cons]
    tauto

private theorem le_foldr_min (f : Level → Level) (q : Level) :
    ∀ L : List Level, q ≤ (L.map f).foldr min 1 ↔ q ≤ 1 ∧ ∀ ℓ ∈ L, q ≤ f ℓ
  | [] => by simp
  | b :: L => by
    rw [List.map_cons, List.foldr_cons, le_min_iff, le_foldr_min f q L]
    simp only [List.forall_mem_cons]
    tauto

private theorem window_bounds (P : Times → Prop) (LO UP : List Level)
    (L : Times → Level → Prop)
    (hW : ∀ τ q, L τ q ↔ P τ ∧ (∀ ℓ ∈ LO, τ ℓ < q) ∧ (∀ ℓ ∈ UP, q < τ ℓ))
    (K : Level → Prop) (κ : Level → Level) (τT τF : Times) (hi : Level)
    (hmov : ∀ ℓ, ¬K ℓ → τT ℓ ≤ hi ∧ τF ℓ ≤ hi) (hconst : ∀ ℓ, K ℓ → τT ℓ = κ ℓ ∧ τF ℓ = κ ℓ) :
    (∀ q, hi < q → L τT q → L τF q →
      (P τT ∧ P τF ∧ ∀ ℓ ∈ UP, K ℓ) ∧
        (LO.map (fun ℓ => if K ℓ then κ ℓ else 0)).foldr max 0 < q ∧
        q ≤ (UP.map (fun ℓ => if K ℓ then κ ℓ else 1)).foldr min 1) ∧
    (∀ q, (P τT ∧ P τF ∧ ∀ ℓ ∈ UP, K ℓ) →
      max ((LO.map (fun ℓ => if K ℓ then κ ℓ else 0)).foldr max 0) hi < q →
      q < (UP.map (fun ℓ => if K ℓ then κ ℓ else 1)).foldr min 1 → L τT q ∧ L τF q) := by
  have h0 (q : Level) (hq : hi < q) : (0 : Level) < q := lt_of_le_of_lt bot_le hq
  constructor
  · intro q hq hT hF
    obtain ⟨pT, lT, uT⟩ := (hW τT q).mp hT
    obtain ⟨pF, -, -⟩ := (hW τF q).mp hF
    have hK : ∀ ℓ ∈ UP, K ℓ := by
      intro ℓ hℓ
      by_contra hn
      exact absurd ((hmov ℓ hn).1.trans_lt hq) (not_lt.mpr (uT ℓ hℓ).le)
    refine ⟨⟨pT, pF, hK⟩, (foldr_max_lt _ q LO).mpr ⟨h0 q hq, fun ℓ hℓ => ?_⟩,
      (le_foldr_min _ q UP).mpr ⟨q.2.2, fun ℓ hℓ => ?_⟩⟩
    · by_cases hk : K ℓ
      · simp only [hk, ite_true]
        rw [← (hconst ℓ hk).1]
        exact lT ℓ hℓ
      · simp only [hk, ite_false]
        exact h0 q hq
    · simp only [hK ℓ hℓ, ite_true]
      rw [← (hconst ℓ (hK ℓ hℓ)).1]
      exact (uT ℓ hℓ).le
  · intro q ⟨pT, pF, hK⟩ hq hr
    have ha := (foldr_max_lt _ q LO).mp (lt_of_le_of_lt (le_max_left _ _) hq)
    have hh : hi < q := lt_of_le_of_lt (le_max_right _ _) hq
    have hu := (lt_foldr_min _ q UP).mp hr
    have key (τ : Times) (hτ : ∀ ℓ, K ℓ → τ ℓ = κ ℓ) (hτ' : ∀ ℓ, ¬K ℓ → τ ℓ ≤ hi) (pτ : P τ) :
        L τ q := by
      refine (hW τ q).mpr ⟨pτ, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_⟩
      · by_cases hk : K ℓ
        · have := ha.2 ℓ hℓ
          simp only [hk, ite_true] at this
          rw [hτ ℓ hk]
          exact this
        · exact (hτ' ℓ hk).trans_lt hh
      · have := hu.2 ℓ hℓ
        simp only [hK ℓ hℓ, ite_true] at this
        rw [hτ ℓ (hK ℓ hℓ)]
        exact this
    exact ⟨key τT (fun ℓ h => (hconst ℓ h).1) (fun ℓ h => (hmov ℓ h).1) pT,
      key τF (fun ℓ h => (hconst ℓ h).2) (fun ℓ h => (hmov ℓ h).2) pF⟩

section Core

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
  (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word)
  (d : ShortShiftDiagram (u.len w)) (R : ShortRoute (u.len w)) (e : d.Fork R)

private def KLevel (ℓ : Level) : Prop := (∀ i, d.c.v i ≠ ℓ) ∧ ℓ ≠ d.c.p

private def lowCut (σ : Times) (LO : List Level) : Level :=
  (LO.map (fun ℓ => if KLevel u w d ℓ then d.c.clock (fun _ => 0, 0) σ ℓ else 0)).foldr max 0

private def topCut (σ : Times) (UP : List Level) : Level :=
  (UP.map (fun ℓ => if KLevel u w d ℓ then d.c.clock (fun _ => 0, 0) σ ℓ else 1)).foldr min 1

private structure SlotFacts (t : Level) : Prop where
  rs : R ∈ d.c.rs
  free : t ∈ R.freeSlots
  nodes : ∀ q ∈ R.freeSlots, (∀ i, d.c.v i ≠ q) ∧ d.c.p ≠ q ∧ q ≠ 0 ∧ q ≠ 1

private theorem slotFacts_of (hR : R ∈ d.c.rs) {t : Level} (ht : t ∈ R.freeSlots) :
    SlotFacts u w d R t := by
  refine ⟨hR, ht, fun q hq => ?_⟩
  have hfresh := d.c.valid.fresh
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hq)
  have hJ : z.2 ∉ (jointTree (d.c.v, d.c.p)).forkNodes := (hfresh.2 z hz).2
  refine ⟨fun i hi => hJ ((panel_fork d.c _).2 (Or.inl ⟨i, hi⟩)),
    fun hp => hJ ((panel_fork d.c _).2 (Or.inr hp.symm)), (hfresh.2 z hz).1, ?_⟩
  intro h1
  exact CombPanel.route_top d.c.valid hR (h1 ▸ hq)

private theorem window_z (σ : Times) (z : Z) (t : Level) (j : ℕ) (s₁ : Fin e.m)
    (hl : Inside e.T j s₁) (htdef : t = internalTime (e.T s₁) j) (hF : SlotFacts u w d R t)
    (P : Times → Prop) (LO UP : List Level)
    (hW : ∀ τ q, (∀ dd ∈ R.draws, dd.Allows (Function.update τ t q)) ↔
        P τ ∧ (∀ ℓ ∈ LO, τ ℓ < q) ∧ (∀ ℓ ∈ UP, q < τ ℓ))
    (hlohi : u.lo w z < u.hi w z) (hpast : ∀ k, u.past w z k ≤ u.hi w z)
    (hdom : ∀ b, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·)) :
    let C := (∀ r' ∈ R.freeSlots, r' ≠ t → σ r' ∉ u.window w z) ∧
      (P (d.c.clock (u.upper w true z) σ) ∧ P (d.c.clock (u.upper w false z) σ) ∧
        ∀ ℓ ∈ UP, KLevel u w d ℓ)
    let l := max (lowCut u w d σ LO) (u.hi w z)
    (∀ q, u.outside w d.c R z (Function.update σ t q) → C ∧ l < q ∧ q ≤ topCut u w d σ UP) ∧
    (∀ q, C → l < q → q < topCut u w d σ UP → u.outside w d.c R z (Function.update σ t q)) := by
  intro C l
  have hf := e.frame
  have hp : d.c.p ∈ (jointTree (d.c.v, d.c.p)).forkNodes := (panel_fork d.c _).2 (Or.inr rfl)
  obtain ⟨hRs, htF, hnodes⟩ := hF
  obtain ⟨htv, htp, ht0, ht1⟩ := hnodes t htF
  set τF := d.c.clock (u.upper w false z) σ with hτF
  set τT := d.c.clock (u.upper w true z) σ with hτT
  have hcq (b : Bool) (q : Level) : d.c.clock (u.upper w b z) (Function.update σ t q) =
      Function.update (d.c.clock (u.upper w b z) σ) t q :=
    panel_clock_update d.c _ σ t q htv htp ht0 ht1
  have hlegal (b : Bool) (q : Level) : d.c.legal R (u.upper w b z) (Function.update σ t q) ↔
      ∀ dd ∈ R.draws, dd.Allows (Function.update (d.c.clock (u.upper w b z) σ) t q) := by
    unfold ShortPanel.legal
    rw [hcq b q]

  have hiq (q : Level) (ho : u.outside w d.c R z (Function.update σ t q)) : u.hi w z < q := by
    obtain ⟨hnh, hlg⟩ := ho
    have hT := panel_forward d.c hRs (hdom true) (hlg true)
    set τq := d.c.clock (u.upper w false z) (Function.update σ t q) with hτq
    have hmove : d.c.clock (u.upper w true z) (Function.update σ t q) =
        Function.update τq d.c.p (u.hi w z) := panel_clock_move d.c _ _ _ _
    have eT : d.c.tree R (u.upper w true z) (Function.update σ t q) =
        physicalFork (e.S.retimeClocks τq) (u.hi w z) (fun m => (e.T m).retimeClocks τq) := by
      unfold ShortPanel.tree
      rw [hmove]
      exact hf.single_move hp τq _
    rw [eT] at hT
    have hfw := (frame_order_weak _ _ _ hT).2.2 s₁
    have hle := forward_sharedLevel_le ((e.T s₁).retimeClocks τq) (u.hi w z) hfw
      (markLeft j) (markRight j)
    have hclk : sharedLevel (markLeft j) (markRight j) ((e.T s₁).retimeClocks τq) = q := by
      rw [hl.clock τq]
      change τq (internalTime (e.T s₁) j) = q
      rw [← htdef, hτq, hcq false q, Function.update_self]
    rw [hclk] at hle
    refine lt_of_le_of_ne hle (fun heq => hnh ⟨t, htF, ?_⟩)
    rw [Function.update_self, ← heq]
    exact ⟨hlohi.le, le_rfl⟩
  have hmov : ∀ ℓ, ¬KLevel u w d ℓ → τT ℓ ≤ u.hi w z ∧ τF ℓ ≤ u.hi w z := by
    intro ℓ hk
    unfold KLevel at hk
    push Not at hk
    by_cases hv : ∃ k, d.c.v k = ℓ
    · obtain ⟨k, rfl⟩ := hv
      rw [hτT, hτF, (panel_clocks d.c _ σ).1 k, (panel_clocks d.c _ σ).1 k]
      exact ⟨hpast k, hpast k⟩
    · push Not at hv
      have := hk hv
      subst this
      rw [hτT, hτF, (panel_clocks d.c _ σ).2.1, (panel_clocks d.c _ σ).2.1]
      exact ⟨le_rfl, hlohi.le⟩
  have hconst : ∀ ℓ, KLevel u w d ℓ →
      τT ℓ = d.c.clock (fun _ => 0, 0) σ ℓ ∧ τF ℓ = d.c.clock (fun _ => 0, 0) σ ℓ :=
    fun ℓ hk => ⟨panel_clock_fixed d.c _ _ σ ℓ hk.1 hk.2, panel_clock_fixed d.c _ _ σ ℓ hk.1 hk.2⟩
  obtain ⟨hB1, hB2⟩ := window_bounds P LO UP
    (fun τ q => ∀ dd ∈ R.draws, dd.Allows (Function.update τ t q)) hW (KLevel u w d)
    (d.c.clock (fun _ => 0, 0) σ) τT τF (u.hi w z) hmov hconst
  have hhit (q : Level) : ¬u.hit w R z (Function.update σ t q) ↔
      (∀ r' ∈ R.freeSlots, r' ≠ t → σ r' ∉ u.window w z) ∧ q ∉ u.window w z := by
    unfold ShortRun.hit
    constructor
    · intro h
      refine ⟨fun r' hr' hne hw => h ⟨r', hr', by rwa [Function.update_of_ne hne]⟩,
        fun hw => h ⟨t, htF, by rwa [Function.update_self]⟩⟩
    · rintro ⟨h1, h2⟩ ⟨r', hr', hw⟩
      by_cases he' : r' = t
      · subst he'
        rw [Function.update_self] at hw
        exact h2 hw
      · rw [Function.update_of_ne he'] at hw
        exact h1 r' hr' he' hw
  constructor
  · intro q ho
    have hq := hiq q ho
    obtain ⟨hnh, hlg⟩ := ho
    obtain ⟨⟨pT, pF, hK⟩, ha, hr⟩ := hB1 q hq ((hlegal true q).mp (hlg true))
      ((hlegal false q).mp (hlg false))
    exact ⟨⟨((hhit q).mp hnh).1, pT, pF, hK⟩, max_lt ha hq, hr⟩
  · intro q hC hlq hqr
    have hq : u.hi w z < q := lt_of_le_of_lt (le_max_right _ _) hlq
    obtain ⟨lT, lF⟩ := hB2 q hC.2 hlq hqr
    refine ⟨(hhit q).mpr ⟨hC.1, fun hw => absurd hw.2 (not_le.mpr hq)⟩, fun b => ?_⟩
    cases b
    · exact (hlegal false q).mpr lF
    · exact (hlegal true q).mpr lT

private theorem arm_levels_nodup (hf : Frame R.tree d.c.p (jointTree (d.c.v, d.c.p))
    (Sum.inl (ShortShiftDiagram.a (u.len w))) (Sum.inl (ShortShiftDiagram.b (u.len w))) e.S e.T)
    (s₁ : Fin e.m) : (windowForks univ (e.T s₁)).Nodup := by
  have h := hf.levels
  rw [hf.plug, plug_slots, Multiset.nodup_add] at h
  have h2 := h.2.1
  simp only [windowForks, Set.mem_univ, ite_true, Multiset.nodup_cons] at h2
  obtain ⟨L, R', hcut⟩ := index_cut e.T s₁
  have h3 := h2.2
  rw [hcut, CompactForest.windowForks_append, Multiset.nodup_add] at h3
  have h4 := h3.2.1
  simp only [CompactForest.windowForks, Multiset.nodup_add] at h4
  exact h4.1

private theorem phys_z (σ : Times) (z : Z) (t q : Level) (i j : ℕ) (r₁ s₁ : Fin e.m)
    (x' : Twig.Label (u.len w))
    (hpool : Finset.range 2 = ({i,j} : Finset ℕ)) (hrs : r₁ ≠ s₁)
    (he : OutsideOne e.S e.T i r₁ x') (hl : Inside e.T j s₁)
    (htdef : t = internalTime (e.T s₁) j) (hF : SlotFacts u w d R t)
    (hsep : ∀ u1 ∈ R.freeSlots, ∀ u2 ∈ R.freeSlots, u1 ≠ t → u2 ≠ t → u1 ≠ u2 → σ u1 ≠ σ u2)
    (hq : ∀ u1 ∈ R.freeSlots, u1 ≠ t → q ≠ σ u1)
    (hlohi : u.lo w z < u.hi w z)
    (hdom : ∀ b, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·))
    (hIgn : IgnoresMovingPair (D := x.D) (u.centered f w z) (none,false) (none,true))
    (ho : u.outside w d.c R z (Function.update σ t q)) :
    u.physical f w d.c R true z (Function.update σ t q) -
        u.physical f w d.c R false z (Function.update σ t q) =
      ∑ ζ, ∫ ω, trialSideMass x.D (e.S.retimeClocks (d.c.clock (u.upper w false z) σ)) ζ ω *
        u.centered f w z (old (sideSpin x.D (e.S.retimeClocks (d.c.clock (u.upper w false z) σ)) ζ)) *
        (terminalIncrement x.D (u.lo w z) (u.hi w z)
            (ω, sideSpin x.D (e.S.retimeClocks (d.c.clock (u.upper w false z) σ)) ζ x') *
          forecastDiff (show 2 ≤ x.D.N by rw [f.size]; have := f.hm; omega) f.ht.1
            (u.lo w z) (u.hi w z) q ω) ∂Path.law x.D := by
  have hN : 2 ≤ x.D.N := by rw [f.size]; have := f.hm; omega
  have hf := e.frame
  have hp : d.c.p ∈ (jointTree (d.c.v, d.c.p)).forkNodes := (panel_fork d.c _).2 (Or.inr rfl)
  obtain ⟨hRs, htF, hnodes⟩ := hF
  obtain ⟨htv, htp, ht0, ht1⟩ := hnodes t htF
  have htT : t ∈ (e.T s₁).forkNodes := htdef ▸ frame_slot hf hl
  set τF := d.c.clock (u.upper w false z) σ with hτF
  set τq := d.c.clock (u.upper w false z) (Function.update σ t q) with hτq
  have hτq' : τq = Function.update τF t q := panel_clock_update d.c _ σ t q htv htp ht0 ht1
  have hτp : τq d.c.p = u.lo w z := (panel_clocks d.c _ _).2.1
  have hmove : d.c.clock (u.upper w true z) (Function.update σ t q) =
      Function.update τq d.c.p (u.hi w z) := panel_clock_move d.c _ _ _ _
  have eT : d.c.tree R (u.upper w true z) (Function.update σ t q) =
      physicalFork (e.S.retimeClocks τq) (u.hi w z) (fun m => (e.T m).retimeClocks τq) := by
    unfold ShortPanel.tree
    rw [hmove]
    exact hf.single_move hp τq _
  have eF : d.c.tree R (u.upper w false z) (Function.update σ t q) =
      physicalFork (e.S.retimeClocks τq) (u.lo w z) (fun m => (e.T m).retimeClocks τq) := by
    have h1 := hf.single_move hp τq (τq d.c.p)
    rw [Function.update_eq_self] at h1
    unfold ShortPanel.tree
    rw [← hτq, h1, hτp]
  have hoT := panel_forward d.c hRs (hdom true) (ho.2 true)
  have hoF := panel_forward d.c hRs (hdom false) (ho.2 false)
  rw [eT] at hoT
  rw [eF] at hoF
  have hn : (physicalFork (e.S.retimeClocks τq) (u.lo w z)
      (fun m => (e.T m).retimeClocks τq)).labels.Nodup := by
    rw [← eF]
    unfold ShortPanel.tree
    rw [CompactTree.retime_labels]
    exact hf.names
  have hG : SideTest x.D (e.S.retimeClocks τq) (u.centered f w z) := by
    intro v1 v2 hv
    apply hIgn
    intro o ha hb
    apply hv
    rw [Spine.retime_labels]
    exact hf.exterior _ (jointName_mem_jointTree _ o)
      (fun h => ha (Sum.inl_injective h)) (fun h => hb (Sum.inl_injective h))
  have hval (a : Level) (ha : a ∈ (e.T s₁).forkNodes) : τq a = if a = t then q else σ a := by
    have haF : a ∈ R.freeSlots := Frame.slot hf hRs ha
    obtain ⟨hav, hap, ha0, ha1⟩ := hnodes a haF
    rw [hτq']
    by_cases hat : a = t
    · subst hat; simp
    · rw [Function.update_of_ne hat, ite_eq_right hat, hτF]
      exact panel_clock_free d.c _ σ a hav (Ne.symm hap) ha0 ha1
  have hinj : ∀ a ∈ (e.T s₁).forkNodes, ∀ b ∈ (e.T s₁).forkNodes, τq a = τq b → a = b := by
    intro a ha b hb hab
    rw [hval a ha, hval b hb] at hab
    have haF : a ∈ R.freeSlots := Frame.slot hf hRs ha
    have hbF : b ∈ R.freeSlots := Frame.slot hf hRs hb
    by_cases hat : a = t <;> by_cases hbt : b = t
    · rw [hat, hbt]
    · rw [ite_eq_left hat, ite_eq_right hbt] at hab
      exact absurd hab (hq b hbF hbt)
    · rw [ite_eq_right hat, ite_eq_left hbt] at hab
      exact absurd hab.symm (hq a haF hat)
    · rw [ite_eq_right hat, ite_eq_right hbt] at hab
      by_contra hne
      exact hsep a haF b hbF hat hbt hne hab
  have hs : ((fun m => (e.T m).retimeClocks τq) s₁).orderedForks :=
    strict_tree τq (u.hi w z) (e.T s₁) (frame_child_weak _ _ _ hoT s₁)
      (arm_levels_nodup u w d R e hf s₁) hinj
  have hmix := productMoment_mixed_weak x.D hN f.ht.1 hlohi.le hoF hoT hn (u.centered f w z) hG
    hrs (he.retime τq) (hl.retime τq) hs
  have hS : e.S.retimeClocks τq = e.S.retimeClocks τF := by
    rw [hτq']
    exact frame_internal_retime_spine hf htT τF q
  have hI : internalTime ((e.T s₁).retimeClocks τq) j = q := by
    change sharedLevel (markLeft j) (markRight j) ((e.T s₁).retimeClocks τq) = q
    rw [hl.clock τq]
    change τq (internalTime (e.T s₁) j) = q
    rw [← htdef, hτq', Function.update_self]
  unfold ShortRun.physical ShortPanel.phys
  rw [eT, eF, hpool, hmix, hI, hS]

private theorem lines_z (σ : Times) (Q : Set Level) (z : Z) (t : Level)
    (i j : ℕ) (r₁ s₁ : Fin e.m) (x' : Twig.Label (u.len w))
    (hpool : Finset.range 2 = ({i,j} : Finset ℕ)) (hi2 : i ∈ Finset.range 2) (hrs : r₁ ≠ s₁)
    (he : OutsideOne e.S e.T i r₁ x') (hl : Inside e.T j s₁)
    (htdef : t = internalTime (e.T s₁) j) (hF : SlotFacts u w d R t)
    (P : Times → Prop) (LO UP : List Level)
    (hW : ∀ τ q, (∀ dd ∈ R.draws, dd.Allows (Function.update τ t q)) ↔
        P τ ∧ (∀ ℓ ∈ LO, τ ℓ < q) ∧ (∀ ℓ ∈ UP, q < τ ℓ))
    (hν : ∀ q, freeMeasure x.D {q} = 0)
    (hGood : ∀ U : Set Level, IsOpen U → freeMeasure x.D U ≠ 0 → (U ∩ Q).Nonempty)
    (hsep : ∀ u1 ∈ R.freeSlots, ∀ u2 ∈ R.freeSlots, u1 ≠ t → u2 ≠ t → u1 ≠ u2 → σ u1 ≠ σ u2)
    (hQz : ∀ q ∈ Q, u.outside w d.c R z (Function.update σ t q) →
        u.Prefix f w z (u.sides w d R e z (Function.update σ t q)) ∧
        ∀ i' ∈ Finset.range 2, ∀ r' j', OutsideOne e.S e.T i' r' j' →
          u.Retains f w R z (Function.update σ t q) (u.sides w d R e z (Function.update σ t q)) j')
    (hlohi : u.lo w z < u.hi w z) (hpast : ∀ k, u.past w z k ≤ u.hi w z)
    (hdom : ∀ b, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·))
    (hIgn : IgnoresMovingPair (D := x.D) (u.centered f w z) (none,false) (none,true))
    (hcdf : x.v ≤ cdf x.D (u.hi w z)) :
    let X := u.piece f w d R z [t] σ
    X = 0 ∨ ∃ (S : u.Net w) (j : Twig.Label (u.len w)) (l : Level),
      u.sameSide f w R z [t] σ j S ∧ u.cutOK w (lowCut u w d σ LO) l (topCut u w d σ UP) z ∧
      u.lineOpen w d R z σ t l (topCut u w d σ UP) ∧
      ∀ g : Level → ℝ, Measurable g →
        (∀ q ∈ Ioo l (topCut u w d σ UP), g q = u.scalar f w d.c R true z (Function.update σ t q)) →
        X = u.sideRead f w z S (fun ω y => u.sideSlope w z S j ω y *
          ∫ q in Ioc l (topCut u w d σ UP), g q * u.forecast f w z q ω ∂x.future) := by
  intro X
  have hN : 2 ≤ x.D.N := by rw [f.size]; have := f.hm; omega
  have hf := e.frame
  have _ : IsFiniteMeasure (freeMeasure x.D) := parisiFreeMeasure_finite _ _
  have hFc := hF
  obtain ⟨hRs, htF, hnodes⟩ := hFc
  obtain ⟨htv, htp, ht0, ht1⟩ := hnodes t htF
  have htT : t ∈ (e.T s₁).forkNodes := htdef ▸ frame_slot hf hl
  have hWz := window_z u w d R e σ z t j s₁ hl htdef hF P LO UP hW hlohi hpast hdom
  simp only [] at hWz
  obtain ⟨hW1, hW2⟩ := hWz
  set A0 := lowCut u w d σ LO with hA0
  set B0 := topCut u w d σ UP with hB0
  set l := max A0 (u.hi w z) with hldef
  have hX : X = ∫ q, u.frozen f w d.c R z (Function.update σ t q) ∂freeMeasure x.D := rfl
  by_cases hCase : ((∀ r' ∈ R.freeSlots, r' ≠ t → σ r' ∉ u.window w z) ∧
      (P (d.c.clock (u.upper w true z) σ) ∧ P (d.c.clock (u.upper w false z) σ) ∧
        ∀ ℓ ∈ UP, KLevel u w d ℓ)) ∧ freeMeasure x.D (Ioo l B0) ≠ 0
  swap
  · left
    rw [hX]
    apply integral_eq_zero_of_ae
    have hno : ∀ᵐ q ∂freeMeasure x.D, ¬ u.outside w d.c R z (Function.update σ t q) := by
      by_cases hC : (∀ r' ∈ R.freeSlots, r' ≠ t → σ r' ∉ u.window w z) ∧
          (P (d.c.clock (u.upper w true z) σ) ∧ P (d.c.clock (u.upper w false z) σ) ∧
            ∀ ℓ ∈ UP, KLevel u w d ℓ)
      · have h0 : freeMeasure x.D (Ioo l B0) = 0 := by
          by_contra h
          exact hCase ⟨hC, h⟩
        have hIoc : freeMeasure x.D (Ioc l B0) = 0 := by
          refine measure_mono_null (fun q hq => ?_) (measure_union_null h0 (hν B0))
          by_cases hqB : q = B0
          · exact Or.inr hqB
          · exact Or.inl ⟨hq.1, lt_of_le_of_ne hq.2 hqB⟩
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hIoc] with q hq ho
        exact hq ⟨(hW1 q ho).2.1, (hW1 q ho).2.2⟩
      · exact .of_forall fun q ho => hC (hW1 q ho).1
    filter_upwards [hno] with q hq
    unfold ShortRun.frozen
    rw [ite_eq_right hq]
    rfl
  obtain ⟨hC, hpos⟩ := hCase
  have hlB : l < B0 := by
    by_contra h
    push Not at h
    exact hpos (by rw [Ioo_eq_empty (not_lt.mpr h)]; simp)
  right
  set S : u.Net w := e.S.retimeClocks (d.c.clock (u.upper w false z) σ) with hSdef
  refine ⟨S, x', l, ?_, ⟨max_choice _ _, le_max_right _ _, hlB⟩,
    fun q hq => hW2 q hC hq.1 hq.2, ?_⟩
  ·
    let dep := exteriorDeparture 0 S x'
    have hU : freeMeasure x.D (Ioo l B0 ∩ {dep}ᶜ) ≠ 0 := by
      rw [← Set.sdiff_eq, measure_sdiff_null (hν dep)]
      exact hpos
    obtain ⟨q0, ⟨hq0I, hq0d⟩, hq0Q⟩ :=
      hGood _ (isOpen_Ioo.inter isOpen_compl_singleton) hU
    have ho0 := hW2 q0 hC hq0I.1 hq0I.2
    obtain ⟨hPre, hRet⟩ := hQz q0 hq0Q ho0
    have hside : u.sides w d R e z (Function.update σ t q0) = S := by
      unfold ShortRun.sides
      rw [panel_clock_update d.c _ σ t q0 htv htp ht0 ht1]
      exact frame_internal_retime_spine hf htT _ q0
    rw [hside] at hPre hRet
    refine ⟨hPre, ?_⟩
    rcases hRet i hi2 r₁ x' he with hPrior | ⟨t', ht'F, hdep, hcost⟩
    · exact Or.inl hPrior
    · by_cases ht't : t' = t
      · subst ht't
        rw [Function.update_self] at hdep
        exact absurd hdep.symm hq0d
      · refine Or.inr ⟨t', ?_, ?_⟩
        · rw [List.diff_cons, List.diff_nil]
          exact (List.mem_erase_of_ne ht't).mpr ht'F
        · rw [Function.update_of_ne ht't] at hcost
          exact hcost
  ·
    intro g hgm hg
    have hfin : ∀ᵐ q ∂freeMeasure x.D, ∀ u1 ∈ R.freeSlots, u1 ≠ t → q ≠ σ u1 := by
      have h : ∀ u1 ∈ {v | v ∈ R.freeSlots}, ∀ᵐ q ∂freeMeasure x.D, q ≠ σ u1 :=
        fun u1 _ => ae_time_ne hν (σ u1)
      exact ((ae_ball_iff (R.freeSlots.finite_toSet.countable)).mpr h).mono
        fun q hq u1 hu1 _ => hq u1 hu1
    let Pi : Level → ℝ := fun q =>
      ∑ ζ, ∫ ω, trialSideMass x.D S ζ ω * u.centered f w z (old (sideSpin x.D S ζ)) *
        (terminalIncrement x.D (u.lo w z) (u.hi w z) (ω, sideSpin x.D S ζ x') *
          forecastDiff hN f.ht.1 (u.lo w z) (u.hi w z) q ω) ∂Path.law x.D
    have hae : ∀ᵐ q ∂freeMeasure x.D, u.frozen f w d.c R z (Function.update σ t q) =
        (Ioc l B0).indicator (fun q => g q * Pi q) q := by
      filter_upwards [hfin, ae_time_ne hν B0] with q hq hqr
      unfold ShortRun.frozen
      by_cases hqI : q ∈ Ioo l B0
      · have ho := hW2 q hC hqI.1 hqI.2
        rw [ite_eq_left ho, Set.indicator_of_mem (Ioo_subset_Ioc_self hqI), ← hg q hqI]
        congr 1
        exact phys_z u f w d R e σ z t q i j r₁ s₁ x' hpool hrs he hl htdef hF hsep hq hlohi
          hdom hIgn ho
      · have hqI' : q ∉ Ioc l B0 := fun h => hqI ⟨h.1, lt_of_le_of_ne h.2 hqr⟩
        have ho : ¬ u.outside w d.c R z (Function.update σ t q) := fun ho =>
          hqI' ⟨(hW1 q ho).2.1, (hW1 q ho).2.2⟩
        rw [ite_eq_right ho, Set.indicator_of_notMem hqI']
    have hres : (freeMeasure x.D).restrict (Ioc l B0) = x.future.restrict (Ioc l B0) := by
      change _ = ((freeMeasure x.D).restrict {q | x.v ≤ cdf x.D q}).restrict (Ioc l B0)
      rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr]
      intro q hq
      have hle : u.hi w z ≤ q := (le_max_right _ _).trans hq.1.le
      exact hcdf.trans (Paper.parisiCDF_monotone _ (Subtype.coe_le_coe.mpr hle))
    have hX' : X = ∫ q in Ioc l B0, g q * Pi q ∂x.future := by
      rw [hX, integral_congr_ae hae, integral_indicator measurableSet_Ioc, hres]
    obtain ⟨B, hB⟩ := coeff_bound f d.c hRs
    have hgI : Integrable g (x.future.restrict (Ioc l B0)) := by
      refine Integrable.of_bound hgm.aestronglyMeasurable B ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (ae_restrict_of_ae (ae_time_ne hν B0))] with q hq hqr
      rw [Real.norm_eq_abs, hg q ⟨hq.1, lt_of_le_of_ne hq.2 hqr⟩]
      exact hB _ _
    rw [hX']
    exact side_fubini x.D hN f.ht.1 S (fun v => u.centered f w z (old v)) x' (u.lo w z) (u.hi w z)
      _ g hgm hgI

end Core

private theorem slotsAE_of_forall {ν : Measure ClockLevel} {P : Times → Prop} (h : ∀ σ, P σ) :
    ∀ (us : List ClockLevel) (σ : Times), SlotsAE ν P us σ
  | [], σ => h σ
  | _ :: us, _ => Filter.Eventually.of_forall fun _ => slotsAE_of_forall h us _

private def Good (ν : Measure Level) (Q : Set Level) : Prop :=
  Q.Countable ∧ ∀ U : Set Level, IsOpen U → ν U ≠ 0 → (U ∩ Q).Nonempty

private theorem exists_good {ν : Measure Level} {G : Set Level} (hG : ν Gᶜ = 0) :
    ∃ Q ⊆ G, Good ν Q := by
  obtain ⟨c, hc, hd⟩ := TopologicalSpace.exists_countable_dense G
  refine ⟨Subtype.val '' c, by rintro _ ⟨y, _, rfl⟩; exact y.2, hc.image _, fun U hU hν => ?_⟩
  have hUG : (U ∩ G).Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    apply hν
    refine le_antisymm ?_ bot_le
    calc ν U ≤ ν (U ∩ G) + ν (U \ G) := measure_le_inter_add_sdiff ν U G
      _ ≤ ν (U ∩ G) + ν Gᶜ := by
          gcongr
          exact fun x (hx : x ∈ U \ G) => hx.2
      _ = 0 := by rw [hE, hG]; simp
  obtain ⟨y, hyU, hyG⟩ := hUG
  obtain ⟨c', hc', hcU⟩ := hd.exists_mem_open (hU.preimage continuous_subtype_val)
    ⟨⟨y, hyG⟩, hyU⟩
  exact ⟨c'.1, hcU, c', hc', rfl⟩

private theorem slotsAE_countable {ν : Measure Level} {Q : Set Level} (hQ : Q.Countable)
    {P : Level → Times → Prop} : ∀ (l : List Level) (σ : Times),
    (∀ q ∈ Q, SlotsAE ν (P q) l σ) → SlotsAE ν (fun τ => ∀ q ∈ Q, P q τ) l σ
  | [], _, h => h
  | u :: l, σ, h => by
    have h' : ∀ᵐ r ∂ν, ∀ q ∈ Q, SlotsAE ν (P q) l (Function.update σ u r) :=
      (ae_ball_iff hQ).mpr (fun q hq => h q hq)
    exact h'.mono fun r hr => slotsAE_countable hQ l _ hr

private theorem slotsAE_update {ν : Measure Level} {P : Times → Prop} (t q : Level) :
    ∀ (l : List Level), t ∉ l → ∀ σ,
      SlotsAE ν P l (Function.update σ t q) → SlotsAE ν (fun τ => P (Function.update τ t q)) l σ
  | [], _, _, h => h
  | u :: l, ht, σ, h => by
    have hu : t ≠ u := fun e => ht (e ▸ List.mem_cons_self ..)
    change ∀ᵐ r ∂ν, SlotsAE ν P l (Function.update (Function.update σ t q) u r) at h
    change ∀ᵐ r ∂ν, SlotsAE ν _ l (Function.update σ u r)
    refine h.mono fun r hr => ?_
    apply slotsAE_update t q l (fun h' => ht (List.mem_cons_of_mem _ h'))
    rwa [Function.update_comm hu] at hr

private theorem slotsAE_extract {ν : Measure Level} {P : Times → Prop} (t : Level) :
    ∀ (L : List Level), L.Nodup → t ∈ L → ∀ σ, SlotsAE ν P L σ →
      SlotsAE ν (fun τ => ∃ Q, Good ν Q ∧ ∀ q ∈ Q, P (Function.update τ t q)) (L.erase t) σ
  | [], _, h, _, _ => absurd h List.not_mem_nil
  | u :: L, hn, ht, σ, h => by
    by_cases hu : u = t
    · subst hu
      rw [List.erase_cons_head]
      change ∀ᵐ q ∂ν, SlotsAE ν P L (Function.update σ u q) at h
      obtain ⟨Q, hQG, hQ⟩ := exists_good (G := {q | SlotsAE ν P L (Function.update σ u q)})
        (ae_iff.mp h)
      have hL : u ∉ L := (List.nodup_cons.mp hn).1
      have h2 : ∀ q ∈ Q, SlotsAE ν (fun τ => P (Function.update τ u q)) L σ :=
        fun q hq => slotsAE_update u q L hL σ (hQG hq)
      exact SlotsAE.mono L σ (slotsAE_countable hQ.1 L σ h2) (fun τ hτ => ⟨Q, hQ, hτ⟩)
    · rw [List.erase_cons_tail (by simpa [Subtype.ext_iff] using hu)]
      change ∀ᵐ r ∂ν, _ at h
      change ∀ᵐ r ∂ν, _
      exact h.mono fun r hr => slotsAE_extract t L (List.nodup_cons.mp hn).2
        ((List.mem_cons.mp ht).resolve_left (Ne.symm hu)) _ hr

private theorem draw_window (d : Draw) (hd : d.Clean) (t : Level) :
    ∃ (P : Times → Prop) (lo up : List Level), (∀ ℓ ∈ lo, ℓ ≠ t) ∧ (∀ ℓ ∈ up, ℓ ≠ t) ∧
      ∀ τ q, d.Allows (Function.update τ t q) ↔
        P τ ∧ (∀ ℓ ∈ lo, τ ℓ < q) ∧ (∀ ℓ ∈ up, q < τ ℓ) := by
  cases d with
  | stay => exact ⟨fun _ => True, [], [], by simp, by simp, fun τ q => by simp [Draw.Allows]⟩
  | join p k => exact ⟨fun _ => True, [], [], by simp, by simp, fun τ q => by simp [Draw.Allows]⟩
  | birth u a b =>
    obtain ⟨ha, hb⟩ := hd
    by_cases hu : u = t
    · subst hu
      cases b with
      | none =>
        refine ⟨fun _ => True, [a], [], by simpa using ha, by simp, fun τ q => ?_⟩
        simp only [Draw.Allows, Draw.domain, Function.update_self, Function.update_of_ne ha,
          Set.mem_Ioc, List.mem_singleton, forall_eq, List.not_mem_nil, false_imp_iff,
          implies_true, and_true, true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, q.2.2⟩⟩
      | some b =>
        have hb' : b ≠ u := hb b rfl
        refine ⟨fun _ => True, [a], [b], by simpa using ha, by simpa using hb', fun τ q => ?_⟩
        simp only [Draw.Allows, Draw.domain, Function.update_self, Function.update_of_ne ha,
          Function.update_of_ne hb', Set.mem_Ioo, List.mem_singleton, forall_eq, true_and]
    · cases b with
      | none =>
        by_cases hat : a = t
        · subst hat
          refine ⟨fun _ => True, [], [u], by simp, by simpa using hu, fun τ q => ?_⟩
          simp only [Draw.Allows, Draw.domain, Function.update_self, Function.update_of_ne hu,
            Set.mem_Ioc, List.mem_singleton, forall_eq, List.not_mem_nil, false_imp_iff,
            implies_true, true_and]
          exact ⟨fun h => h.1, fun h => ⟨h, (τ u).2.2⟩⟩
        · refine ⟨fun τ => τ u ∈ Ioc (τ a) 1, [], [], by simp, by simp, fun τ q => ?_⟩
          simp [Draw.Allows, Draw.domain, Function.update_of_ne hu, Function.update_of_ne hat]
      | some b =>
        by_cases hat : a = t
        · by_cases hbt : b = t
          · subst hat; subst hbt
            refine ⟨fun _ => False, [], [], by simp, by simp, fun τ q => ?_⟩
            simp only [Draw.Allows, Draw.domain, Function.update_self, Function.update_of_ne hu,
              Set.mem_Ioo, false_and, iff_false, not_and, not_lt]
            exact fun h => h.le
          · subst hat
            refine ⟨fun τ => τ u < τ b, [], [u], by simp, by simpa using hu, fun τ q => ?_⟩
            simp only [Draw.Allows, Draw.domain, Function.update_self, Function.update_of_ne hu,
              Function.update_of_ne hbt, Set.mem_Ioo, List.not_mem_nil, false_imp_iff,
              implies_true, List.mem_singleton, forall_eq, true_and]
            exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
        · by_cases hbt : b = t
          · subst hbt
            refine ⟨fun τ => τ a < τ u, [u], [], by simpa using hu, by simp, fun τ q => ?_⟩
            simp only [Draw.Allows, Draw.domain, Function.update_self, Function.update_of_ne hu,
              Function.update_of_ne hat, Set.mem_Ioo, List.not_mem_nil, false_imp_iff,
              implies_true, List.mem_singleton, forall_eq, and_true]
          · refine ⟨fun τ => τ u ∈ Ioo (τ a) (τ b), [], [], by simp, by simp, fun τ q => ?_⟩
            simp [Draw.Allows, Draw.domain, Function.update_of_ne hu, Function.update_of_ne hat,
              Function.update_of_ne hbt]

private theorem draws_window (t : Level) : ∀ (ds : List Draw), (∀ d ∈ ds, d.Clean) →
    ∃ (P : Times → Prop) (lo up : List Level), (∀ ℓ ∈ lo, ℓ ≠ t) ∧ (∀ ℓ ∈ up, ℓ ≠ t) ∧
      ∀ τ q, (∀ d ∈ ds, d.Allows (Function.update τ t q)) ↔
        P τ ∧ (∀ ℓ ∈ lo, τ ℓ < q) ∧ (∀ ℓ ∈ up, q < τ ℓ)
  | [], _ => ⟨fun _ => True, [], [], by simp, by simp, fun τ q => by simp⟩
  | d :: ds, hc => by
    obtain ⟨P₁, l₁, u₁, hl₁, hu₁, h₁⟩ := draw_window d (hc d List.mem_cons_self) t
    obtain ⟨P₂, l₂, u₂, hl₂, hu₂, h₂⟩ :=
      draws_window t ds (fun d' hd' => hc d' (List.mem_cons_of_mem _ hd'))
    refine ⟨fun τ => P₁ τ ∧ P₂ τ, l₁ ++ l₂, u₁ ++ u₂, ?_, ?_, fun τ q => ?_⟩
    · intro ℓ hℓ
      rcases List.mem_append.mp hℓ with h | h
      · exact hl₁ ℓ h
      · exact hl₂ ℓ h
    · intro ℓ hℓ
      rcases List.mem_append.mp hℓ with h | h
      · exact hu₁ ℓ h
      · exact hu₂ ℓ h
    rw [List.forall_mem_cons, h₁, h₂]
    simp only [List.mem_append]
    constructor
    · rintro ⟨⟨a1, b1, c1⟩, a2, b2, c2⟩
      exact ⟨⟨a1, a2⟩, fun ℓ h => h.elim (b1 ℓ) (b2 ℓ), fun ℓ h => h.elim (c1 ℓ) (c2 ℓ)⟩
    · rintro ⟨⟨a1, a2⟩, b, c⟩
      exact ⟨⟨a1, fun ℓ h => b ℓ (.inl h), fun ℓ h => c ℓ (.inl h)⟩,
        a2, fun ℓ h => b ℓ (.inr h), fun ℓ h => c ℓ (.inr h)⟩

private theorem lines_of {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (hV : u.Valid) (f : ShortFrame x) (w : History.Word)
    (a₀ : ℕ) (hLoc : u.Local f w a₀) (hPr : u.Pruned f w) : u.Lines f w := by
  intro d R hReg e hmix
  obtain ⟨i, j, r₁, s₁, x', hpool, hi2, hrs, he, hl⟩ : ∃ (i j : ℕ) (r₁ s₁ : Fin e.m)
      (x' : Twig.Label (u.len w)), Finset.range 2 = ({i,j} : Finset ℕ) ∧ i ∈ Finset.range 2 ∧
      r₁ ≠ s₁ ∧ OutsideOne e.S e.T i r₁ x' ∧ Inside e.T j s₁ := by
    obtain ⟨r, s', hrs, h⟩ := hmix
    rcases h with ⟨x', he, hl⟩ | ⟨y, hl, he⟩
    · exact ⟨d.i, d.j, r, s', x', d.pool, by rw [d.pool]; simp, hrs, he, hl⟩
    · exact ⟨d.j, d.i, s', r, y, d.pool.trans (Finset.pair_comm _ _), by rw [d.pool]; simp,
        hrs.symm, he, hl⟩
  set t := internalTime (e.T s₁) j with htdef
  have hf := e.frame
  have hRs : R ∈ d.c.rs := hReg.1.1
  have htT : t ∈ (e.T s₁).forkNodes := frame_slot hf hl
  have htF : t ∈ R.freeSlots := Frame.slot hf hRs htT
  have hF : SlotFacts u w d R t := slotFacts_of u w d R hRs htF
  have hclean : ∀ dd ∈ R.draws, dd.Clean := Route.clean_draws d.c.valid.fresh R hRs
  obtain ⟨P, LO, UP, -, -, hW⟩ := draws_window t R.draws hclean
  have hν : ∀ q, freeMeasure x.D {q} = 0 := actualFree_atomless x.geometry.2.1 x.geometry.2.2.1
  have hnd : R.freeSlots.Nodup := (freeSlots_sub hRs).nodup d.c.valid.fresh.1
  refine ⟨t, htF, ?_⟩
  have hdiff : R.freeSlots.diff [t] = R.freeSlots.erase t := by rw [List.diff_cons, List.diff_nil]
  rw [hdiff]
  have hExt := slotsAE_extract (ν := freeMeasure x.D) t R.freeSlots hnd htF id (hPr d R hReg e)
  have hSep : SlotsAE (freeMeasure x.D) (fun τ => ∀ u1 ∈ R.freeSlots, ∀ u2 ∈ R.freeSlots,
      u1 ≠ t → u2 ≠ t → u1 ≠ u2 → τ u1 ≠ τ u2) (R.freeSlots.erase t) id := by
    apply SlotsAE.forall_list R.freeSlots _ id
      (fun τ u1 => ∀ u2 ∈ R.freeSlots, u1 ≠ t → u2 ≠ t → u1 ≠ u2 → τ u1 ≠ τ u2)
    intro u1 hu1
    apply SlotsAE.forall_list R.freeSlots _ id
      (fun τ u2 => u1 ≠ t → u2 ≠ t → u1 ≠ u2 → τ u1 ≠ τ u2)
    intro u2 _
    by_cases h : u1 ≠ t ∧ u1 ≠ u2
    · exact SlotsAE.mono _ id (SlotsAE.avoid_pair hν _ id u1 u2 h.2
        (Or.inl ((List.mem_erase_of_ne h.1).mpr hu1))) (fun τ hτ _ _ _ => hτ)
    · exact slotsAE_of_forall (fun τ h1 _ h3 => absurd ⟨h1, h3⟩ h) _ _

  obtain ⟨hMarks, hStage, hHist, -, -, -⟩ := hLoc
  obtain ⟨hpm, -, hStz⟩ := hStage
  obtain ⟨-, -, -, -, hMz⟩ := hMarks
  obtain ⟨b0, hcaps⟩ := hV.caps
  have hη : ∀ᵐ q : Level ∂x.η₀, x.v ≤ cdf x.D q :=
    (x.geometry.2.2.2.2.2.2.1).mono fun q hq => hq.1.1.1
  have hcdfz : ∀ᵐ z ∂u.χ, x.v ≤ cdf x.D (u.hi w z) :=
    ae_of_ae_map (hpm true).1.aemeasurable
      (ae_mono (hpm true).2 (ae_mono hcaps.sub hη))
  refine SlotsAE.mono _ id (SlotsAE.and _ id hExt hSep) (fun σ hσ => ?_)
  obtain ⟨⟨Q, hQ, hQP⟩, hsep⟩ := hσ
  refine ⟨lowCut u w d σ LO, topCut u w d σ UP, ?_⟩
  have hQz := (ae_ball_iff hQ.1).mpr hQP
  filter_upwards [hQz, hStz, hMz, hHist, hcdfz] with z hQz' hz hm hH hc
  obtain ⟨_, hbase, hlohi, _, _, _, _, hdom⟩ := hz
  obtain ⟨_, _, hpb⟩ := hm
  have hpast : ∀ k, u.past w z k ≤ u.hi w z := fun k =>
    ((hpb k).trans hbase.le).trans hlohi.le
  exact lines_z u f w d R e σ Q z t i j r₁ s₁ x' hpool hi2 hrs he hl htdef hF P LO UP hW hν hQ.2
    hsep (fun q hq ho => hQz' q hq ho) hlohi hpast hdom (hH.2 true).1 hc

end

public theorem ShortShiftLines : SKSharp.ShortShiftLinesStatement := by
  intro Z _ s a
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun n => ?_
  intro x _ u hV f w _ hA
  exact lines_of u hV f w a hA.1 hA.2

end SKSharp.Short.Proofs
