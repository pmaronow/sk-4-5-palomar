module
public import SKUpper.Route.Marked.NativeSlotShapes
public import SKUpper.Assemblies.III.PairedExteriorChartsV5
import all SKUpper.Assemblies.III.PairedExteriorChartsV5
import all SKUpper.Marked.GenealogyRanks

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical

namespace SKUpper.Route

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open private SKUpper.finite_fusionUnitAddressMeasure from SKUpper.Assemblies.III.PairedExteriorChartsV5
open private SKUpper.measurable_legalAddress_fiber from SKUpper.Marked.GenealogyRanks

def fusionUnitAddressAllowed {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) :
    AddressChoice v → Prop
  | .inl i => 2 ≤ outgoingCount T i
  | .inr (i,w) => w ∈ Ioo 0 (1 - D.s) ∧ legalAddress T (i,freeQuantile D w)

def fusionUnitAddressWeight {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (a : AddressChoice v) : ℝ :=
  if fusionUnitAddressAllowed D T a then 1 else 0

def fusionUnitFutureWeight {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (a : AddressChoice v) (w : ℝ) : ℝ :=
  if w ∈ Ioo 0 (1 - D.s) ∧ (choiceAddress D T a).2 < freeQuantile D w then 1 else 0

def fusionUnitCoefficient {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) :
    WithinMove v k → ℝ
  | .oldPair .. => 1
  | .oldFresh _ a | .same a => fusionUnitAddressWeight D T a
  | .separate a b => fusionUnitAddressWeight D T a * fusionUnitAddressWeight D T b
  | .branch a w => fusionUnitAddressWeight D T a * fusionUnitFutureWeight D T a w

private theorem sample_measurable {v : ℕ} (a : AddressSlot v) : Measurable a.sample := by
  cases a with
  | structural i => exact measurable_const
  | free i => exact measurable_inr.comp (measurable_const.prodMk measurable_id)

private theorem slot_allowed_measurable {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (a : AddressSlot v) : MeasurableSet {w | fusionUnitAddressAllowed D T (a.sample w)} := by
  cases a with
  | structural i =>
    by_cases h : 2 ≤ outgoingCount T i
    · convert MeasurableSet.univ (α := ℝ) using 1
      ext w
      simp [AddressSlot.sample, fusionUnitAddressAllowed, h]
    · convert MeasurableSet.empty (α := ℝ) using 1
      ext w
      simp [AddressSlot.sample, fusionUnitAddressAllowed, h]
  | free i =>
    exact measurableSet_Ioo.inter ((measurable_legalAddress_fiber T i).preimage
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s))

private theorem slot_weight_measurable {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (a : AddressSlot v) :
    Measurable (fun w => fusionUnitAddressWeight D T (a.sample w)) :=
  measurable_const.ite (slot_allowed_measurable D T a) measurable_const

private def addressSlotEquiv (v : ℕ) : (Fin (v+1) ⊕ Fin (v+1)) ≃ AddressSlot v where
  toFun := Sum.elim .structural .free
  invFun := fun a => match a with | .structural i => .inl i | .free i => .inr i
  left_inv := by intro a; cases a <;> rfl
  right_inv := by intro a; cases a <;> rfl

private theorem fusionUnitAddressMeasure_eq_slots {v k : ℕ} (D : Trial)
    (T : MarkedSkeleton v k) :
    fusionUnitAddressMeasure D T = ∑ a : AddressSlot v,
      ((rankSlotLaw D a.usesRank).restrict {w | fusionUnitAddressAllowed D T (a.sample w)}).map
        a.sample := by
  let law (a : AddressSlot v) :=
    ((rankSlotLaw D a.usesRank).restrict {w | fusionUnitAddressAllowed D T (a.sample w)}).map
      a.sample
  have hstruct (i : Fin (v+1)) :
      law (.structural i) = if 2 ≤ outgoingCount T i then Measure.dirac (.inl i) else 0 := by
    change ((Measure.dirac (0 : ℝ)).restrict {w : ℝ | 2 ≤ outgoingCount T i}).map
      (fun _ => (Sum.inl i : AddressChoice v)) = _
    by_cases hi : 2 ≤ outgoingCount T i
    · have hs : {w : ℝ | 2 ≤ outgoingCount T i} = univ := by ext; simp [hi]
      rw [hs, Measure.restrict_univ, Measure.map_dirac' measurable_const, ite_eq_left hi]
    · have hs : {w : ℝ | 2 ≤ outgoingCount T i} = ∅ := by ext; simp [hi]
      rw [hs, Measure.restrict_empty, Measure.map_zero, ite_eq_right hi]
  have hfree (i : Fin (v+1)) :
      law (.free i) = ((freeRanks D.s).restrict {w | legalAddress T (i,freeQuantile D w)}).map
        (fun w => .inr (i,w)) := by
    change ((freeRanks D.s).restrict {w | w ∈ Ioo 0 (1-D.s) ∧
        legalAddress T (i,freeQuantile D w)}).map (fun w => (Sum.inr (i,w) : AddressChoice v)) = _
    have he : {w | legalAddress T (i,freeQuantile D w)} =ᵐ[freeRanks D.s]
        {w | w ∈ Ioo 0 (1-D.s) ∧ legalAddress T (i,freeQuantile D w)} := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (s := Ioo 0 (1-D.s)) measurableSet_Ioo] with w hw
      simp only [hw, true_and]
    rw [← Measure.restrict_congr_set he]
  calc
    fusionUnitAddressMeasure D T = ∑ i : Fin (v+1), (law (.structural i) + law (.free i)) := by
      simp only [fusionUnitAddressMeasure, hstruct, hfree]
    _ = ∑ b : Fin (v+1) ⊕ Fin (v+1), law (addressSlotEquiv v b) := by
      rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
      rfl
    _ = ∑ a : AddressSlot v, law a :=
      Fintype.sum_equiv (addressSlotEquiv v) _ _ (fun _ => rfl)

private theorem integrable_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hg : Measurable g) {M : ℝ}
    (bound : ∀ a, |g a| ≤ M) :
    Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable M
      (.of_forall (fun a => by simpa only [Real.norm_eq_abs] using bound a))

private theorem integral_fusionUnitAddress_eq_slots {v k : ℕ} (D : Trial)
    (T : MarkedSkeleton v k) (g : AddressChoice v → ℝ) (hg : Measurable g) {M : ℝ}
    (bound : ∀ a, |g a| ≤ M) :
    (∫ a, g a ∂fusionUnitAddressMeasure D T) =
      ∑ a : AddressSlot v, ∫ w, fusionUnitAddressWeight D T (a.sample w) *
        g (a.sample w) ∂rankSlotLaw D a.usesRank := by
  let μ (a : AddressSlot v) :=
    ((rankSlotLaw D a.usesRank).restrict {w | fusionUnitAddressAllowed D T (a.sample w)}).map
      a.sample
  have hint (a : AddressSlot v) : Integrable g (μ a) := by
    let _ : IsFiniteMeasure (μ a) := by dsimp [μ]; infer_instance
    exact integrable_of_bound hg bound
  rw [fusionUnitAddressMeasure_eq_slots]
  change (∫ a, g a ∂(∑ b, μ b)) = _
  rw [integral_finsetSum_measure (fun a _ => hint a)]
  apply Finset.sum_congr rfl
  intro a _
  unfold μ
  rw [integral_map (sample_measurable a).aemeasurable hg.aestronglyMeasurable,
    ← integral_indicator (slot_allowed_measurable D T a)]
  congr 1
  funext w
  by_cases hw : fusionUnitAddressAllowed D T (a.sample w) <;>
    simp [fusionUnitAddressWeight, hw]

private theorem integral_rankPair_unused (D : Trial) (used : Bool) (g : ℝ → ℝ)
    (hg : Measurable g) : (∫ w, g w.1 ∂rankPairLaw D (used,false)) =
      ∫ w, g w ∂rankSlotLaw D used := by
  change (∫ w, g w.1 ∂(rankSlotLaw D used).prod (Measure.dirac 0)) = _
  rw [Measure.prod_dirac]
  have hm : Measurable (fun x : ℝ => (x,(0 : ℝ))) :=
    measurable_id.prodMk measurable_const
  exact integral_map hm.aemeasurable
    (show AEStronglyMeasurable (fun x : ℝ × ℝ => g x.1) _ from
      (hg.comp measurable_fst).aestronglyMeasurable)

private theorem integral_fusionUnit_oneAddress {v k : ℕ} (D : Trial)
    (T : MarkedSkeleton v k) (g : AddressChoice v → ℝ) (hg : Measurable g) {M : ℝ}
    (bound : ∀ a, |g a| ≤ M) :
    (∫ a, g a ∂fusionUnitAddressMeasure D T) =
      ∑ a : AddressSlot v, ∫ w, fusionUnitAddressWeight D T (a.sample w.1) *
        g (a.sample w.1) ∂rankPairLaw D (a.usesRank,false) := by
  rw [integral_fusionUnitAddress_eq_slots D T g hg bound]
  apply Finset.sum_congr rfl
  intro a _
  exact (integral_rankPair_unused D a.usesRank _ ((slot_weight_measurable D T a).mul
    (hg.comp (sample_measurable a)))).symm

private theorem norm_integral_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {M : ℝ} (bound : ∀ x, |f x| ≤ M) :
    |∫ a, f a ∂μ| ≤ M * μ.real univ := by
  simpa only [Real.norm_eq_abs, mul_comm] using
    (norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := M)
      (.of_forall (fun x => by simpa only [Real.norm_eq_abs] using bound x)))

private theorem weight_norm_mul_le {M a f : ℝ} (ha : |a| ≤ 1) (hf : |f| ≤ M) :
    |a * f| ≤ M := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (by simpa only [one_mul] using hf)

private theorem addressWeight_abs_le {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (a : AddressChoice v) : |fusionUnitAddressWeight D T a| ≤ 1 := by
  unfold fusionUnitAddressWeight
  split <;> norm_num

private theorem integral_fusionUnit_separate {v k : ℕ} (D : Trial)
    (T : MarkedSkeleton v k) (g : AddressChoice v × AddressChoice v → ℝ)
    (hg : Measurable g) {M : ℝ} (bound : ∀ a, |g a| ≤ M) :
    (∫ a, ∫ b, g (a,b) ∂fusionUnitAddressMeasure D T ∂fusionUnitAddressMeasure D T) =
      ∑ a : AddressSlot v, ∑ b : AddressSlot v,
        ∫ w, fusionUnitAddressWeight D T (a.sample w.1) *
          fusionUnitAddressWeight D T (b.sample w.2) * g (a.sample w.1,b.sample w.2)
        ∂rankPairLaw D (a.usesRank,b.usesRank) := by
  let ω := fusionUnitAddressMeasure D T
  let _ : IsFiniteMeasure ω := finite_fusionUnitAddressMeasure (D := D) T
  let C (a : AddressSlot v) (w : ℝ) := fusionUnitAddressWeight D T (a.sample w)
  have hC (a : AddressSlot v) : Measurable (C a) := slot_weight_measurable D T a
  let P (a b : AddressSlot v) (w : ℝ × ℝ) :=
    C a w.1 * C b w.2 * g (a.sample w.1,b.sample w.2)
  have hP (a b : AddressSlot v) : Integrable (P a b) (rankPairLaw D (a.usesRank,b.usesRank)) :=
    integrable_of_bound
      (((hC a).comp measurable_fst).mul ((hC b).comp measurable_snd) |>.mul
        (hg.comp (((sample_measurable a).comp measurable_fst).prodMk
          ((sample_measurable b).comp measurable_snd))))
      (fun w => by
        unfold P
        rw [mul_assoc]
        exact weight_norm_mul_le (addressWeight_abs_le D T _) (weight_norm_mul_le
          (addressWeight_abs_le D T _) (bound _)))
  have hInner (a : AddressChoice v) : (∫ b, g (a,b) ∂ω) =
      ∑ b : AddressSlot v, ∫ y, C b y * g (a,b.sample y) ∂rankSlotLaw D b.usesRank :=
    integral_fusionUnitAddress_eq_slots D T _ (hg.comp (measurable_const.prodMk measurable_id))
      (fun b => bound (a,b))
  calc
    (∫ a, ∫ b, g (a,b) ∂ω ∂ω) =
        ∑ a : AddressSlot v, ∫ x, C a x *
          (∫ b, g (a.sample x,b) ∂ω) ∂rankSlotLaw D a.usesRank :=
      integral_fusionUnitAddress_eq_slots D T _ hg.stronglyMeasurable.integral_prod_right'.measurable
        (fun a => norm_integral_bound (fun b => bound (a,b)))
    _ = ∑ a : AddressSlot v, ∑ b : AddressSlot v, ∫ w, P a b w
          ∂rankPairLaw D (a.usesRank,b.usesRank) := by
      apply Finset.sum_congr rfl
      intro a _
      simp_rw [hInner, Finset.mul_sum, ← integral_const_mul, ← mul_assoc]
      have hProd (b : AddressSlot v) := hP a b
      rw [integral_finsetSum _ (fun b _ => (hProd b).integral_prod_left)]
      exact Finset.sum_congr rfl (fun b _ => (integral_prod _ (hProd b)).symm)

private theorem legalFuture_measurable {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (a : AddressChoice v) :
    MeasurableSet {w | (choiceAddress D T a).2 < freeQuantile D w} :=
  measurableSet_lt measurable_const
    (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)

private theorem integral_fusionUnit_branch {v k : ℕ} (D : Trial)
    (T : MarkedSkeleton v k) (g : AddressChoice v → ℝ → ℝ)
    (hg : Measurable (fun z : AddressChoice v × ℝ =>
      if (choiceAddress D T z.1).2 < freeQuantile D z.2 then g z.1 z.2 else 0))
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ a w, |g a w| ≤ M) :
    (∫ a, ∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w},
      g a w ∂freeRanks D.s ∂fusionUnitAddressMeasure D T) =
      ∑ a : AddressSlot v, ∫ w, fusionUnitAddressWeight D T (a.sample w.1) *
        fusionUnitFutureWeight D T (a.sample w.1) w.2 * g (a.sample w.1) w.2
      ∂rankPairLaw D (a.usesRank,true) := by
  let _ := finiteRanks D
  let G (z : AddressChoice v × ℝ) := fusionUnitFutureWeight D T z.1 z.2 * g z.1 z.2
  have hG : Measurable G := by
    have he : G = fun z => if z.2 ∈ Ioo 0 (1-D.s) then
        (if (choiceAddress D T z.1).2 < freeQuantile D z.2 then g z.1 z.2 else 0) else 0 := by
      funext z
      by_cases hw : z.2 ∈ Ioo 0 (1-D.s)
      · simp only [G, fusionUnitFutureWeight, hw, true_and, ite_true, ite_mul, one_mul, zero_mul]
      · simp only [G, fusionUnitFutureWeight, hw, false_and, ite_false, zero_mul]
    rw [he]
    exact Measurable.ite (measurableSet_Ioo.preimage measurable_snd) hg measurable_const
  have hBound (z : AddressChoice v × ℝ) : |G z| ≤ M := by
    unfold G fusionUnitFutureWeight
    split
    · simpa only [one_mul] using bound z.1 z.2
    · simpa only [zero_mul, abs_zero] using hM
  have he (a : AddressChoice v) :
      (∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w},
        g a w ∂freeRanks D.s) = ∫ w, G (a,w) ∂freeRanks D.s := by
    rw [← integral_indicator (legalFuture_measurable D T a)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioo 0 (1-D.s)) measurableSet_Ioo] with w hw
    simp only [G, fusionUnitFutureWeight, hw, true_and, Set.indicator, Set.mem_ofPred,
      ite_mul, one_mul, zero_mul]
  simp_rw [he]
  rw [integral_fusionUnitAddress_eq_slots D T _
    hG.stronglyMeasurable.integral_prod_right'.measurable
    (fun a => norm_integral_bound (fun w => hBound (a,w)))]
  apply Finset.sum_congr rfl
  intro a _
  let P (w : ℝ × ℝ) := fusionUnitAddressWeight D T (a.sample w.1) * G (a.sample w.1,w.2)
  have hP : Integrable P (rankPairLaw D (a.usesRank,true)) :=
    integrable_of_bound
      (((slot_weight_measurable D T a).comp measurable_fst).mul
        (hG.comp (((sample_measurable a).comp measurable_fst).prodMk measurable_snd)))
      (fun w => weight_norm_mul_le (addressWeight_abs_le D T _) (hBound _))
  simp_rw [← integral_const_mul]
  have hu : rankSlotLaw D true = freeRanks D.s := rfl
  simpa only [P, G, mul_assoc, rankPairLaw, hu] using (integral_prod P hP).symm

private theorem sum_moveSlot {v k : ℕ} (f : MoveSlot v k → ℝ) :
    ∑ s, f s =
      (∑ ij : {ij : Fin k × Fin k // ij.1 ≠ ij.2}, f (.oldPair ij)) +
      ((∑ i : Fin k, ∑ a : AddressSlot v, f (.oldFresh i a)) +
      ((∑ a : AddressSlot v, ∑ b : AddressSlot v, f (.separate a b)) +
      ((∑ a : AddressSlot v, f (.same a)) + ∑ a : AddressSlot v, f (.branch a)))) := by
  rw [← Fintype.sum_equiv (MoveSlot.proxyTypeEquiv v k) _ _ (fun _ => rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl

private theorem sum_oldPairs {v k : ℕ} (F : WithinMove v k → ℝ) :
    (∑ i : Fin k, ∑ j : Fin k, if h : i ≠ j then F (.oldPair i j h) else 0) =
      ∑ ij : {ij : Fin k × Fin k // ij.1 ≠ ij.2},
        F (.oldPair ij.val.1 ij.val.2 ij.property) := by
  let G (ij : Fin k × Fin k) := if h : ij.1 ≠ ij.2 then
    F (.oldPair ij.1 ij.2 h) else 0
  change (∑ i : Fin k, ∑ j : Fin k, G (i,j)) = _
  rw [← Fintype.sum_prod_type]
  have hs : ∀ x : Fin k × Fin k, x ∈ (Finset.univ.filter (fun ij : Fin k × Fin k => ij.1 ≠ ij.2))
      ↔ x.1 ≠ x.2 := fun x => by simp
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun ij : Fin k × Fin k => ij.1 ≠ ij.2)]
  rw [Finset.sum_subtype _ hs]
  have hz : (∑ x ∈ Finset.univ.filter (fun ij : Fin k × Fin k => ¬ (ij.1 ≠ ij.2)), G x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp [G, (Finset.mem_filter.mp hx).2]
  rw [hz, add_zero]
  exact Finset.sum_congr rfl (fun ij _ => by simp [G,ij.property])

theorem fusionUnitMoveIntegral_eq_rankSlots {D : Trial} {k : ℕ}
    (H : HistoryTree k) (F : WithinMove H.vertices k → ℝ)
    (sections : FusionUnitMoveMeasurableV5 (D := D) H F)
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ u, |F u| ≤ M) :
    fusionUnitMoveIntegral (D := D) H F = ∑ s : MoveSlot H.vertices k,
      ∫ w, fusionUnitCoefficient D H.skeleton (s.sample w) * F (s.sample w)
        ∂rankPairLaw D s.usage := by
  obtain ⟨hOld, hSeparate, hSame, hBranch⟩ := sections
  have hOldFresh (i : Fin k) := integral_fusionUnit_oneAddress D H.skeleton
    (fun a => F (.oldFresh i a)) (hOld i) (fun a => bound (.oldFresh i a))
  have hs := integral_fusionUnit_oneAddress D H.skeleton (fun a => F (.same a))
    hSame (fun a => bound (.same a))
  have hsep := integral_fusionUnit_separate D H.skeleton
    (fun a => F (.separate a.1 a.2)) hSeparate (fun a => bound (.separate a.1 a.2))
  have hb := integral_fusionUnit_branch D H.skeleton (fun a w => F (.branch a w)) hBranch hM
    (fun a w => bound (.branch a w))
  rw [sum_moveSlot]
  simp only [fusionUnitMoveIntegral, MoveSlot.sample, MoveSlot.usage, fusionUnitCoefficient, one_mul]
  simp_rw [hOldFresh]
  rw [hs, hsep, hb, sum_oldPairs]
  have hPair (ij : {ij : Fin k × Fin k // ij.1 ≠ ij.2}) :
      (∫ _ : ℝ × ℝ, F (.oldPair ij.val.1 ij.val.2 ij.property)
          ∂rankPairLaw D (false,false)) = F (.oldPair ij.val.1 ij.val.2 ij.property) := by
    rw [integral_rankPair_unused D false (fun _ => F (.oldPair ij.val.1 ij.val.2 ij.property))
      measurable_const]
    have h : rankSlotLaw D false = Measure.dirac (0 : ℝ) := rfl
    rw [h, integral_dirac]
  simp_rw [hPair]
  ac_rfl

end SKUpper.Route
