module
public import SX.Expand.Statements.PhysicalSpine
public import HeatNativeSidePair
public import HeatChartSidePair
public import HeatSlotNames
public import ShortMixedDoublePath
public import EnergySpineNamedPlacement
public import EnergySpineTrialFactor

namespace SKSharp.Expand.Proofs

open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Spine SKSharp.Heat.CompactShape SKSharp.Thermal
open SKSharp.Heat.MarkedNames

noncomputable section

variable {O : Type}

private theorem bound_of_finite' {α : Type} [Finite α] (f : α → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun x => ‖f x‖).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun x => (hC ⟨x, rfl⟩).trans (le_max_left _ _)⟩

private def sideRead (D : Trial) (S : Spine (Name O)) (G : (O → Configuration D.N) → ℝ)
    (s : SideOutcome D.N S) : ℝ :=
  G (fun o => readName (.fork S.sideShape) s (Sum.inl o))

private def activeRead (D : Trial) (x y : Name O) (F : SKSharp.Path.PairSpin D → ℝ)
    (f : ForkOutcome D.N (Spine.two x y)) : ℝ :=
  F (readName (.fork (forestShapeOf (Spine.two x y)).1) f x,
    readName (.fork (forestShapeOf (Spine.two x y)).1) f y)

private theorem count_two_fst {X : Type} (x y : X) (hxy : x ≠ y) :
    (shapeLabels (CompactShape.fork (CompactForestShape.cons (CompactShape.leaf (x ::ₘ 0))
      (CompactForestShape.cons (CompactShape.leaf (y ::ₘ 0)) CompactForestShape.nil)))).count x ≤ 1 := by
  simp [shapeLabels, forestShapeLabels, hxy]

private theorem count_two_snd {X : Type} (x y : X) (hxy : x ≠ y) :
    (shapeLabels (CompactShape.fork (CompactForestShape.cons (CompactShape.leaf (x ::ₘ 0))
      (CompactForestShape.cons (CompactShape.leaf (y ::ₘ 0)) CompactForestShape.nil)))).count y ≤ 1 := by
  simp [shapeLabels, forestShapeLabels, hxy.symm]

private theorem readName_two_fst {X S : Type} [Inhabited S] (x y : X) (hxy : x ≠ y)
    (u v : S) (w : Unit) :
    readName (CompactShape.fork (CompactForestShape.cons (CompactShape.leaf (x ::ₘ 0))
      (CompactForestShape.cons (CompactShape.leaf (y ::ₘ 0)) CompactForestShape.nil))) (u, (v, w)) x = u := by
  refine readName_of_occurs _ _ x (count_two_fst x y hxy) (s := u) ?_
  unfold occurs occursForest
  exact Or.inl ⟨Multiset.mem_cons_self x 0, rfl⟩

private theorem readName_two_snd {X S : Type} [Inhabited S] (x y : X) (hxy : x ≠ y)
    (u v : S) (w : Unit) :
    readName (CompactShape.fork (CompactForestShape.cons (CompactShape.leaf (x ::ₘ 0))
      (CompactForestShape.cons (CompactShape.leaf (y ::ₘ 0)) CompactForestShape.nil))) (u, (v, w)) y = v := by
  refine readName_of_occurs _ _ y (count_two_snd x y hxy) (s := v) ?_
  unfold occurs occursForest
  exact Or.inr (Or.inl ⟨Multiset.mem_cons_self y 0, rfl⟩)

private theorem pathPair_forest {X : Type} (D : Trial) (p : Level) (x y : X) (hxy : x ≠ y)
    (F : SKSharp.Path.PairSpin D → ℝ) (ω : Sample D) :
    ∫ z, F (readName (.fork (forestShapeOf (Spine.two x y)).1) z x,
        readName (.fork (forestShapeOf (Spine.two x y)).1) z y)
      ∂trialPathForest D p (forestShapeOf (Spine.two x y)).1 (forestShapeOf (Spine.two x y)).2 ω
      = statePairRead D p F (vectorTrialObservation D p ω.1) := by
  have hS : forestShapeOf (Spine.two x y) =
      ⟨CompactForestShape.cons (CompactShape.leaf (x ::ₘ 0))
        (CompactForestShape.cons (CompactShape.leaf (y ::ₘ 0)) CompactForestShape.nil), ((), ((), ()))⟩ := rfl
  rw [hS]
  dsimp only
  have hL : ∀ z : Configuration D.N × (Configuration D.N × Unit),
      F (readName (CompactShape.fork (CompactForestShape.cons (CompactShape.leaf (x ::ₘ 0))
        (CompactForestShape.cons (CompactShape.leaf (y ::ₘ 0)) CompactForestShape.nil))) z x,
        readName (CompactShape.fork (CompactForestShape.cons (CompactShape.leaf (x ::ₘ 0))
        (CompactForestShape.cons (CompactShape.leaf (y ::ₘ 0)) CompactForestShape.nil))) z y)
      = F (z.1, z.2.1) := by
    rintro ⟨u, v, w⟩
    rw [readName_two_fst x y hxy, readName_two_snd x y hxy]
  unfold trialPathForest
  rw [Kernel.comap_apply]
  unfold statePairRead
  rw [Kernel.prod_apply]
  simp only [trialForestKernel, trialTreeKernel, Kernel.prod_apply, Kernel.const_apply]
  rw [integral_congr_ae (ae_of_all _ hL), integral_prod _ Integrable.of_finite,
    integral_prod (fun y : Configuration D.N × Configuration D.N => F y) Integrable.of_finite]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  dsimp only
  rw [integral_prod _ Integrable.of_finite]
  simp

private theorem mem_two_fst {X : Type} (x y : X) :
    x ∈ forestShapeLabels (forestShapeOf (Spine.two x y)).1 := by
  show x ∈ forestShapeLabels (CompactForestShape.cons (CompactShape.leaf (x ::ₘ 0))
    (CompactForestShape.cons (CompactShape.leaf (y ::ₘ 0)) CompactForestShape.nil))
  simp [forestShapeLabels, shapeLabels]

private theorem mem_two_snd {X : Type} (x y : X) :
    y ∈ forestShapeLabels (forestShapeOf (Spine.two x y)).1 := by
  show y ∈ forestShapeLabels (CompactForestShape.cons (CompactShape.leaf (x ::ₘ 0))
    (CompactForestShape.cons (CompactShape.leaf (y ::ₘ 0)) CompactForestShape.nil))
  simp [forestShapeLabels, shapeLabels]

private theorem payoff_split (D : Trial) (S : Spine (Name O)) (p : Level) (a b : O)
    (G : (O → Configuration D.N) → ℝ) (hG : IgnoresMovingPair (D := D) G a b)
    (F : SKSharp.Path.PairSpin D → ℝ)
    (hlab : ∀ o, o ≠ a → o ≠ b → (Sum.inl o : Name O) ∈ S.labels)
    (hnod : (S.plug (.fork p (Spine.two (Sum.inl a : Name O) (Sum.inl b)))).labels.Nodup)
    (y : Sample D × (SideOutcome D.N S × ForkOutcome D.N (Spine.two (Sum.inl a : Name O) (Sum.inl b)))) :
    G (fun o => readName (S.continuationShape (.fork p (Spine.two (Sum.inl a : Name O) (Sum.inl b))))
        (S.readPhysicalFork D p (Spine.two (Sum.inl a : Name O) (Sum.inl b)) y) (Sum.inl o)) *
      F (readName (S.continuationShape (.fork p (Spine.two (Sum.inl a : Name O) (Sum.inl b))))
          (S.readPhysicalFork D p (Spine.two (Sum.inl a : Name O) (Sum.inl b)) y) (Sum.inl a),
        readName (S.continuationShape (.fork p (Spine.two (Sum.inl a : Name O) (Sum.inl b))))
          (S.readPhysicalFork D p (Spine.two (Sum.inl a : Name O) (Sum.inl b)) y) (Sum.inl b)) =
    sideRead D S G y.2.1 * activeRead D (Sum.inl a) (Sum.inl b) F y.2.2 := by
  have hcnt : ∀ x : Name O,
      (S.plug (.fork p (Spine.two (Sum.inl a : Name O) (Sum.inl b)))).labels.count x ≤ 1 :=
    fun x => Multiset.nodup_iff_count_le_one.mp hnod x
  have hG' : G (fun o => readName (S.continuationShape (.fork p (Spine.two (Sum.inl a : Name O) (Sum.inl b))))
        (S.readPhysicalFork D p (Spine.two (Sum.inl a : Name O) (Sum.inl b)) y) (Sum.inl o)) =
      sideRead D S G y.2.1 := by
    unfold sideRead
    apply hG
    intro o hoa hob
    exact S.readPhysicalFork_sideName D p (Spine.two (Sum.inl a : Name O) (Sum.inl b)) (Sum.inl o)
      (by rw [sideShape_labels]; exact hlab o hoa hob) (by convert hcnt (Sum.inl o)) y
  have hA := S.readPhysicalFork_activeName D p (Spine.two (Sum.inl a : Name O) (Sum.inl b)) (Sum.inl a)
    (mem_two_fst _ _) (by convert hcnt (Sum.inl a)) y
  have hB := S.readPhysicalFork_activeName D p (Spine.two (Sum.inl a : Name O) (Sum.inl b)) (Sum.inl b)
    (mem_two_snd _ _) (by convert hcnt (Sum.inl b)) y
  rw [hG', hA, hB]
  rfl

public theorem PhysicalForkSplit : SKSharp.ExpPhysForkSplitStatement := by
  intro D ht O _ S a b p hch G hG F
  dsimp only
  have hch' := hch
  unfold SKSharp.expPhysChart at hch'
  dsimp only at hch'
  obtain ⟨hab, hclock, hnod, -, -, hlab⟩ := hch'
  have : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  obtain ⟨C1, hC1n, hC1⟩ := bound_of_finite' G
  obtain ⟨C2, hC2n, hC2⟩ := bound_of_finite' F
  have hne : (Sum.inl a : Name O) ≠ Sum.inl b := fun h => hab (Sum.inl_injective h)

  have hSm : Measurable (rawPrefixRead D S G) := rawPrefixRead_measurable D S G
  have hPm : Measurable (fun ω : Sample D => pathPairRead D p F ω) := by
    have hfun : (fun ω : Sample D => pathPairRead D p F ω) =
        fun ω : Sample D => statePairRead D p F (vectorTrialObservation D p ω.1) :=
      funext fun ω => pathPairRead_state D p F ω
    rw [hfun]
    exact (statePairRead_measurable D p F).comp ((vectorTrialObservation_measurable D p).comp measurable_fst)
  have hPb : ∀ ω : Sample D, ‖pathPairRead D p F ω‖ ≤ C2 := fun ω =>
    (congrArg (fun t : ℝ => ‖t‖) (pathPairRead_state D p F ω)).trans_le
      (statePairRead_bound D p F hC2 (vectorTrialObservation D p ω.1))
  have hWm : Measurable (fun ω : Sample D => rawPrefixRead D S G ω * pathPairRead D p F ω) :=
    hSm.mul hPm
  have hW : Integrable (fun ω : Sample D => rawPrefixRead D S G ω * pathPairRead D p F ω)
      (physicalLaw D) := by
    refine Integrable.of_bound hWm.aestronglyMeasurable (C1 * C2) (ae_of_all _ fun ω => ?_)
    rw [norm_mul]
    exact mul_le_mul (rawPrefixRead_bound D S G hC1 ω) (hPb ω) (norm_nonneg _) hC1n

  have hA : ∀ q : Sample D × SideOutcome D.N S, ‖sideRead D S G q.2‖ ≤ C1 := fun q => hC1 _
  have hB : ∀ q : Sample D × ForkOutcome D.N (Spine.two (Sum.inl a : Name O) (Sum.inl b)),
      ‖activeRead D (Sum.inl a) (Sum.inl b) F q.2‖ ≤ C2 := fun q => hC2 _
  have hFs : Measurable (fun q : Sample D × SideOutcome D.N S => sideRead D S G q.2) := by
    let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
    exact (measurable_of_finite (sideRead D S G)).comp measurable_snd
  have hFa : Measurable (fun q : Sample D × ForkOutcome D.N (Spine.two (Sum.inl a : Name O) (Sum.inl b)) =>
      activeRead D (Sum.inl a) (Sum.inl b) F q.2) := by
    let _ := forestOutcomeSingleton (S := Configuration D.N)
      (forestShapeOf (Spine.two (Sum.inl a : Name O) (Sum.inl b))).1
    exact (measurable_of_finite (activeRead D (Sum.inl a) (Sum.inl b) F)).comp measurable_snd

  have step1 : SKSharp.jointExpect D ht (S.pairChart (Sum.inl a) (Sum.inl b) p)
      (fun z => G z * F (z a, z b)) =
      ∫ y, sideRead D S G y.2.1 * activeRead D (Sum.inl a) (Sum.inl b) F y.2.2
        ∂(physicalLaw D ⊗ₘ S.trialForkKernel D p (Spine.two (Sum.inl a : Name O) (Sum.inl b))) := by
    unfold SKSharp.jointExpect
    refine (S.trialFork_namedEval D ht p (Spine.two (Sum.inl a : Name O) (Sum.inl b))
      (fun w => G (fun o => w (Sum.inl o)) * F (w (Sum.inl a), w (Sum.inl b))) hclock hnod).trans ?_
    exact integral_congr_ae (ae_of_all _ fun y => payoff_split D S p a b G hG F hlab hnod y)

  have step2 : ∫ y, sideRead D S G y.2.1 * activeRead D (Sum.inl a) (Sum.inl b) F y.2.2
      ∂(physicalLaw D ⊗ₘ S.trialForkKernel D p (Spine.two (Sum.inl a : Name O) (Sum.inl b))) =
      ∫ ω : Sample D, rawPrefixRead D S G ω * pathPairRead D p F ω ∂physicalLaw D := by
    have hfac := S.trialFork_factor_integral D p (Spine.two (Sum.inl a : Name O) (Sum.inl b))
      (F := fun q : Sample D × SideOutcome D.N S => sideRead D S G q.2)
      (G := fun q : Sample D × ForkOutcome D.N (Spine.two (Sum.inl a : Name O) (Sum.inl b)) =>
        activeRead D (Sum.inl a) (Sum.inl b) F q.2) hFs hFa hA hB
    refine hfac.trans ?_
    apply integral_congr_ae
    refine ae_of_all _ fun ω => ?_
    have e2 := pathPair_forest D p (Sum.inl a : Name O) (Sum.inl b) hne F ω
    have e3 := pathPairRead_state D p F ω
    exact congrArg₂ (· * ·) rfl (e2.trans e3.symm)
  exact ⟨hW, step1.trans step2⟩

end

end SKSharp.Expand.Proofs
