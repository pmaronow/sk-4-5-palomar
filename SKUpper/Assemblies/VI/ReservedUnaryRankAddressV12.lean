module
public import SKUpper.Assemblies.VI.ReservedCanonicalConnectedTransportV9
public import SKUpper.Assemblies.VI.ReservedNativeClassPromotionV6
import all SKUpper.Assemblies.VI.ReservedUnaryRankTransportV6

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace SKUpper.Subdivision

theorem ae_dropSubdivision_addressV12 {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (hk : 0 < k) (i : Fin (v+1)) (q : Level)
    (lo : T.level (T.parent i) < q) (hi : q < T.level i) :
    ∀ᵐ b ∂addressRankMeasure D (skeleton T i q lo hi),
      legalChoice D T (dropRankChoiceV6 i b) ∧
      point i q (choiceAddress D T (dropRankChoiceV6 i b)) = choiceAddress D (skeleton T i q lo hi) b := by
  let J := skeleton T i q lo hi
  let drop := dropRankChoiceV6 i
  have legalLeft := (addressRankMeasureLaw D (v+1) k J hk).2.1
  have legalRight := (addressRankMeasureLaw D v k T hk).2.1
  have push := addressRankMeasure_dropSubdivisionV6 D T i q lo hi
  have hLegal : ∀ᵐ b ∂addressRankMeasure D J, legalChoice D T (drop b) :=
    ae_of_ae_map (measurable_dropRankChoiceV6 i).aemeasurable (push.symm ▸ legalRight)
  filter_upwards [legalLeft,hLegal,ae_choiceAddressLevel_dropSubdivisionV6 D T i q lo hi] with b hL hR time
  refine ⟨hR,?_⟩
  have pivotDrop : i.predAbove (pivot i) = i := Fin.predAbove_castSucc_of_le i i le_rfl
  cases b with
  | inl j =>
    by_cases h : j = pivot i
    · subst j
      change T.level (i.predAbove (pivot i)) = J.level (pivot i) at time
      rw [pivotDrop,show J.level (pivot i) = q from level_pivot T i q] at time
      exact (hi.ne time.symm).elim
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
      change point i q (i.predAbove (keep i j),T.level (i.predAbove (keep i j))) =
        (keep i j,J.level (keep i j))
      rw [Fin.predAbove_succAbove,point_vertex T i q hi,show J.level (keep i j) = T.level j from level_keep T i q j]
  | inr pair =>
    obtain ⟨j,w⟩ := pair
    have hLoc : legalAddress J (j,freeQuantile D w) := hL.2
    change point i q (i.predAbove j,freeQuantile D w) = (j,freeQuantile D w)
    by_cases h : j = pivot i
    · subst j
      have m : w ∈ rankFiber D J (pivot i) := hLoc
      rw [mem_rankFiber_pivot] at m
      have le : freeQuantile D w ≤ q := m.elim Eq.le fun h => h.2.le
      rw [pivotDrop]
      unfold point
      exact Prod.ext (ite_eq_left (show i = i ∧ freeQuantile D w ≤ q from ⟨rfl,le⟩)) rfl
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
      rw [Fin.predAbove_succAbove]
      unfold point
      refine Prod.ext ?_ rfl
      change (if j = i ∧ freeQuantile D w ≤ q then pivot i else keep i j) = keep i j
      apply ite_eq_right
      intro equal
      have e : j = i := equal.1
      subst j
      have m : w ∈ rankFiber D J (keep i i) := hLoc
      rw [mem_rankFiber_child] at m
      exact (m.elim (fun e => e ▸ hi) And.left).not_ge equal.2

def PaddingMoveAddressesV12 {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (i : Fin (v+1)) (q : Level) (lo : T.level (T.parent i) < q) (hi : q < T.level i) :
    WithinMove (v+1) k → Prop :=
  let J := skeleton T i q lo hi
  let paid := fun b => legalChoice D T (dropRankChoiceV6 i b) ∧
    point i q (choiceAddress D T (dropRankChoiceV6 i b)) = choiceAddress D J b
  fun move => match move with
    | .oldPair .. => True
    | .oldFresh _ b | .same b => paid b
    | .separate b c => paid b ∧ paid c
    | .branch b w => paid b ∧ w ∈ Ioo 0 (1-D.s) ∧
        (choiceAddress D T (dropRankChoiceV6 i b)).2 < freeQuantile D w

theorem nativePromotion_moveAddressesV12 (D : Trial) {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1) :
    ReservedWithinMoveAEV6 D (nativePromotion H a lo hi).after
      (PaddingMoveAddressesV12 D H.skeleton a.1 a.2 lo hi) := by
  let J := (nativePromotion H a lo hi).after
  have lift := ae_dropSubdivision_addressV12 D H.skeleton hk a.1 a.2 lo hi
  have hrank : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1-D.s) := ae_restrict_mem measurableSet_Ioo
  constructor
  · intro i j ne
    exact True.intro
  · intro i
    exact lift
  · have ll : ∀ᵐ b ∂addressRankMeasure D J.skeleton,
        legalChoice D H.skeleton (dropRankChoiceV6 a.1 b) ∧
          point a.1 a.2 (choiceAddress D H.skeleton (dropRankChoiceV6 a.1 b)) = choiceAddress D J.skeleton b := lift
    filter_upwards [ll] with b hb
    filter_upwards [ll] with c hc
    exact ⟨hb,hc⟩
  · exact lift.mono fun _ h _ => h
  · have ll : ∀ᵐ b ∂addressRankMeasure D J.skeleton,
        legalChoice D H.skeleton (dropRankChoiceV6 a.1 b) ∧
          point a.1 a.2 (choiceAddress D H.skeleton (dropRankChoiceV6 a.1 b)) = choiceAddress D J.skeleton b := lift
    filter_upwards [ll] with b hb
    let cut := {w : ℝ | (choiceAddress D J.skeleton b).2 < freeQuantile D w}
    have hm : MeasurableSet cut := measurableSet_lt measurable_const
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
    filter_upwards [ae_restrict_of_ae (s := cut) hrank,ae_restrict_mem (μ := freeRanks D.s) hm] with w hw hcut
    have ht := congrArg Prod.snd hb.2
    exact ⟨hb,hw,ht.symm ▸ hcut⟩

end SKUpper.Subdivision
