module
public import SX.EarlyLong.Statements.MixedCharts

namespace SKSharp.EarlyLong.Proofs
noncomputable section

open Filter MeasureTheory Set Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical

private abbrev decMName : DecidableEq SKSharp.EL.MName := fun a b => Classical.propDecidable (a = b)

private theorem pivot_labels (t q : Level) (u v a x : SKSharp.EL.MName) :
    ((SKSharp.Heat.Spine.twoSlots t q (SKSharp.Heat.CompactTree.twig u)
        (SKSharp.Heat.CompactTree.twig v)).plug
      (SKSharp.Heat.CompactTree.leaf (a ::ₘ {x}))).labels = a ::ₘ v ::ₘ u ::ₘ {x} := by
  simp [SKSharp.Heat.Spine.plug_labels, SKSharp.Heat.Spine.twoSlots, SKSharp.Heat.Spine.slot,
    SKSharp.Heat.Spine.labels, SKSharp.Heat.CompactTree.twig, SKSharp.Heat.CompactTree.labels,
    SKSharp.Heat.CompactTree.forestLabels]

private theorem pivot_count_one (t q : Level) (u v a x : SKSharp.EL.MName)
    (M : Finset SKSharp.EL.MName) (hnd : (a ::ₘ v ::ₘ u ::ₘ {x}).Nodup)
    (hM : ∀ w ∈ M, w = u ∨ w = v ∨ w = a ∨ w = x) :
    ∀ w ∈ M, @Multiset.count SKSharp.EL.MName decMName w
      ((SKSharp.Heat.Spine.twoSlots t q (SKSharp.Heat.CompactTree.twig u)
        (SKSharp.Heat.CompactTree.twig v)).plug
      (SKSharp.Heat.CompactTree.leaf (a ::ₘ {x}))).labels = 1 := by
  intro w hw
  rw [pivot_labels]
  exact @Multiset.count_eq_one_of_mem _ decMName _ _ hnd (by
    rcases hM w hw with h | h | h | h <;> subst h <;> simp)

private def slotRead (D : Trial) (p : Level) (b : SKSharp.EL.MName) (ω : Sample D) : ℝ :=
  ∫ τ, (overlap D.N ω.2 τ - expectedSelfOverlap D p) ∂
    SKSharp.Heat.Spine.trialSlotKernel D p (SKSharp.Heat.CompactTree.twig b) ω

private theorem slotRead_measurable (D : Trial) (p : Level) (b : SKSharp.EL.MName) :
    Measurable (slotRead D p b) := by
  have := SKSharp.Heat.Spine.trialSlotKernel_markov D p (SKSharp.Heat.CompactTree.twig b)
  let G : Sample D × Configuration D.N → ℝ :=
    fun z => overlap D.N z.1.2 z.2 - expectedSelfOverlap D p
  have hG : Measurable G :=
    (measurable_of_finite (fun w : Configuration D.N × Configuration D.N =>
      overlap D.N w.1 w.2 - expectedSelfOverlap D p)).comp (measurable_fst.snd.prodMk measurable_snd)
  exact (hG.stronglyMeasurable.integral_kernel_prod_right'
    (κ := SKSharp.Heat.Spine.trialSlotKernel D p (SKSharp.Heat.CompactTree.twig b))).measurable

private theorem slotRead_eq (D : Trial) (p : Level) (b : SKSharp.EL.MName) (ω : Sample D) :
    slotRead D p b ω = SKSharp.Path.read D p (SKSharp.Path.X D p) ω := by
  unfold slotRead
  rw [SKSharp.Heat.Spine.trialSlot_twig]
  rfl

private theorem slotRead_ae (D : Trial) (hρ : 0 < D.ρ) (p : Level) (b : SKSharp.EL.MName) :
    ∀ᵐ ω ∂SKSharp.Path.law D,
      slotRead D p b ω = centeredSelf D p ω + SKSharp.Thermal.longitudinalResidual D p ω := by
  filter_upwards [SKSharp.Energy.read_X_eq_B_add_xi D hρ p] with ω hω
  rw [slotRead_eq]
  exact hω

private theorem le_endpoint (s : SKSharp.EL.Site) (f : SKSharp.EL.Four) {p z : Level}
    (hpz : p ≤ z) :
    f.pay s p z ((SKSharp.Heat.Spine.pivotPairSlots p z f.b f.y).plug
        (SKSharp.Heat.CompactTree.leaf (f.a ::ₘ {f.x}))) =
      ∫ ω, slotRead s.D p f.b ω * slotRead s.D z f.y ω ∂physicalLaw s.D := by
  unfold SKSharp.EL.Four.pay
  simp only [SKSharp.Heat.Spine.pivotPairSlots, hpz, ↓reduceIte]
  have ha : f.a ∈ f.labels := by simp [SKSharp.EL.Four.labels]
  have hx : f.x ∈ f.labels := by simp [SKSharp.EL.Four.labels]
  have hb : f.b ∈ f.labels := by simp [SKSharp.EL.Four.labels]
  have hy : f.y ∈ f.labels := by simp [SKSharp.EL.Four.labels]
  have hA : f.a ∈ f.a ::ₘ {f.x} := Multiset.mem_cons_self _ _
  have hX : f.x ∈ f.a ::ₘ {f.x} := by simp
  have hb' : f.b ∈ (SKSharp.Heat.CompactTree.twig f.b).labels := by
    simp [SKSharp.Heat.CompactTree.twig, SKSharp.Heat.CompactTree.labels]
  have hy' : f.y ∈ (SKSharp.Heat.CompactTree.twig f.y).labels := by
    simp [SKSharp.Heat.CompactTree.twig, SKSharp.Heat.CompactTree.labels]
  have hM : ∀ w ∈ f.labels, w = f.b ∨ w = f.y ∨ w = f.a ∨ w = f.x := by
    intro w hw
    simp only [SKSharp.EL.Four.labels, Finset.mem_insert, Finset.mem_singleton] at hw
    tauto
  have nd : (f.a ::ₘ f.y ::ₘ f.b ::ₘ {f.x}).Nodup := by
    simp [Multiset.nodup_cons, f.distinct.ab, f.distinct.ax, f.distinct.ay, f.distinct.bx,
      f.distinct.by'.symm, f.distinct.xy.symm]
  have hc := pivot_count_one p z f.b f.y f.a f.x f.labels nd hM
  refine (SKSharp.Heat.Spine.twoSlots_endpoint s.D s.time.1 hpz
    (SKSharp.Heat.CompactTree.twig f.b) (SKSharp.Heat.CompactTree.twig f.y) trivial trivial
    (f.a ::ₘ {f.x}) f.labels _ hc
    (fun σ τ υ => (overlap s.D.N σ τ - expectedSelfOverlap s.D p) *
      (overlap s.D.N σ υ - expectedSelfOverlap s.D z)) ?_).trans ?_
  · intro ω y
    rw [(SKSharp.Heat.Spine.twoSlots p z (SKSharp.Heat.CompactTree.twig f.b)
        (SKSharp.Heat.CompactTree.twig f.y)).readPhysicalLeaf_pivot s.D (f.a ::ₘ {f.x}) f.labels
        f.a ha hA (hc f.a ha) (ω, y),
      (SKSharp.Heat.Spine.twoSlots p z (SKSharp.Heat.CompactTree.twig f.b)
        (SKSharp.Heat.CompactTree.twig f.y)).readPhysicalLeaf_pivot s.D (f.a ::ₘ {f.x}) f.labels
        f.x hx hX (hc f.x hx) (ω, y),
      SKSharp.Heat.Spine.readSlot_one s.D p z (SKSharp.Heat.CompactTree.twig f.b)
        (SKSharp.Heat.CompactTree.twig f.y) (f.a ::ₘ {f.x}) f.labels f.b hb hb' (hc f.b hb) ω y,
      SKSharp.Heat.Spine.readTwig f.b (SKSharp.Heat.Spine.slotOneRead s.D p z
        (SKSharp.Heat.CompactTree.twig f.b) (SKSharp.Heat.CompactTree.twig f.y) y),
      SKSharp.Heat.Spine.readSlot_two s.D p z (SKSharp.Heat.CompactTree.twig f.b)
        (SKSharp.Heat.CompactTree.twig f.y) (f.a ::ₘ {f.x}) f.labels f.y hy hy' (hc f.y hy) ω y,
      SKSharp.Heat.Spine.readTwig f.y (SKSharp.Heat.Spine.slotTwoRead s.D p z
        (SKSharp.Heat.CompactTree.twig f.b) (SKSharp.Heat.CompactTree.twig f.y) y)]
  · apply integral_congr_ae (.of_forall fun ω => ?_)
    simp only [slotRead]
    simp_rw [integral_const_mul, integral_mul_const]

private theorem gt_endpoint (s : SKSharp.EL.Site) (f : SKSharp.EL.Four) {p z : Level}
    (hzp : z ≤ p) (hpz : ¬ p ≤ z) :
    f.pay s p z ((SKSharp.Heat.Spine.pivotPairSlots p z f.b f.y).plug
        (SKSharp.Heat.CompactTree.leaf (f.a ::ₘ {f.x}))) =
      ∫ ω, slotRead s.D p f.b ω * slotRead s.D z f.y ω ∂physicalLaw s.D := by
  unfold SKSharp.EL.Four.pay
  simp only [SKSharp.Heat.Spine.pivotPairSlots, hpz, ↓reduceIte]
  have ha : f.a ∈ f.labels := by simp [SKSharp.EL.Four.labels]
  have hx : f.x ∈ f.labels := by simp [SKSharp.EL.Four.labels]
  have hb : f.b ∈ f.labels := by simp [SKSharp.EL.Four.labels]
  have hy : f.y ∈ f.labels := by simp [SKSharp.EL.Four.labels]
  have hA : f.a ∈ f.a ::ₘ {f.x} := Multiset.mem_cons_self _ _
  have hX : f.x ∈ f.a ::ₘ {f.x} := by simp
  have hb' : f.b ∈ (SKSharp.Heat.CompactTree.twig f.b).labels := by
    simp [SKSharp.Heat.CompactTree.twig, SKSharp.Heat.CompactTree.labels]
  have hy' : f.y ∈ (SKSharp.Heat.CompactTree.twig f.y).labels := by
    simp [SKSharp.Heat.CompactTree.twig, SKSharp.Heat.CompactTree.labels]
  have hM : ∀ w ∈ f.labels, w = f.y ∨ w = f.b ∨ w = f.a ∨ w = f.x := by
    intro w hw
    simp only [SKSharp.EL.Four.labels, Finset.mem_insert, Finset.mem_singleton] at hw
    tauto
  have nd : (f.a ::ₘ f.b ::ₘ f.y ::ₘ {f.x}).Nodup := by
    simp [Multiset.nodup_cons, f.distinct.ab, f.distinct.ax, f.distinct.ay, f.distinct.bx,
      f.distinct.by', f.distinct.xy.symm]
  have hc := pivot_count_one z p f.y f.b f.a f.x f.labels nd hM
  refine (SKSharp.Heat.Spine.twoSlots_endpoint s.D s.time.1 hzp
    (SKSharp.Heat.CompactTree.twig f.y) (SKSharp.Heat.CompactTree.twig f.b) trivial trivial
    (f.a ::ₘ {f.x}) f.labels _ hc
    (fun σ τ υ => (overlap s.D.N σ υ - expectedSelfOverlap s.D p) *
      (overlap s.D.N σ τ - expectedSelfOverlap s.D z)) ?_).trans ?_
  · intro ω y
    rw [(SKSharp.Heat.Spine.twoSlots z p (SKSharp.Heat.CompactTree.twig f.y)
        (SKSharp.Heat.CompactTree.twig f.b)).readPhysicalLeaf_pivot s.D (f.a ::ₘ {f.x}) f.labels
        f.a ha hA (hc f.a ha) (ω, y),
      (SKSharp.Heat.Spine.twoSlots z p (SKSharp.Heat.CompactTree.twig f.y)
        (SKSharp.Heat.CompactTree.twig f.b)).readPhysicalLeaf_pivot s.D (f.a ::ₘ {f.x}) f.labels
        f.x hx hX (hc f.x hx) (ω, y),
      SKSharp.Heat.Spine.readSlot_two s.D z p (SKSharp.Heat.CompactTree.twig f.y)
        (SKSharp.Heat.CompactTree.twig f.b) (f.a ::ₘ {f.x}) f.labels f.b hb hb' (hc f.b hb) ω y,
      SKSharp.Heat.Spine.readTwig f.b (SKSharp.Heat.Spine.slotTwoRead s.D z p
        (SKSharp.Heat.CompactTree.twig f.y) (SKSharp.Heat.CompactTree.twig f.b) y),
      SKSharp.Heat.Spine.readSlot_one s.D z p (SKSharp.Heat.CompactTree.twig f.y)
        (SKSharp.Heat.CompactTree.twig f.b) (f.a ::ₘ {f.x}) f.labels f.y hy hy' (hc f.y hy) ω y,
      SKSharp.Heat.Spine.readTwig f.y (SKSharp.Heat.Spine.slotOneRead s.D z p
        (SKSharp.Heat.CompactTree.twig f.y) (SKSharp.Heat.CompactTree.twig f.b) y)]
  · apply integral_congr_ae (.of_forall fun ω => ?_)
    simp only [slotRead]
    simp_rw [integral_mul_const, integral_const_mul]

public theorem MixedPivot : SKSharp.EL.MixedPivotStatement := by
  unfold SKSharp.EL.MixedPivotStatement
  intro s f p z
  have key : f.pay s p z (f.pivot p z) =
      ∫ ω, slotRead s.D p f.b ω * slotRead s.D z f.y ω ∂physicalLaw s.D := by
    unfold SKSharp.EL.Four.pivot
    by_cases hpz : p ≤ z
    · exact le_endpoint s f hpz
    · exact gt_endpoint s f (not_le.mp hpz).le hpz
  rw [key]
  have hmeas : Measurable (fun ω => slotRead s.D p f.b ω * slotRead s.D z f.y ω) :=
    (slotRead_measurable s.D p f.b).mul (slotRead_measurable s.D z f.y)
  rw [← SKSharp.Energy.integral_measure_completion (physicalLaw s.D) _ hmeas]
  simp only [SKSharp.EL.armProduct, SKSharp.EL.project]
  apply integral_congr_ae
  filter_upwards [slotRead_ae s.D s.time.1 p f.b, slotRead_ae s.D s.time.1 z f.y] with ω h1 h2
  rw [h1, h2]
  rfl

end

end SKSharp.EarlyLong.Proofs
