module
public import SX.Short.Statements.GrowthCut
import HeatPairTrialMarginal
import KBinaryOffEntrance
import KEarlierGeometry
import SitesCombReadout

namespace SKSharp.Short.Proofs

noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.Sites SKSharp.Heat.MarkedNames SKSharp.Thermal CompactShape

private theorem namedEval_bridge {Z : Type} (D : SKUpper.Trial) (ht : 0 < D.ρ)
    (T : CompactTree Z) (ho : T.orderedForks) (M : Finset Z) {x y : Z}
    (hx : x ∈ M) (hy : y ∈ M) (F : SKSharp.Path.PairSpin D → ℝ) :
    T.namedEval (trialCompleted D ht) D.profile.val D.s (fun w => F (w x, w y)) =
      namedTrialEndpoint D ht M (fun a => F (readAssignment a x, readAssignment a y)) T := by
  unfold CompactTree.namedEval namedTrialEndpoint endpointValue
  dsimp only
  rw [CompactShape.clip_eq _ _ _ (Sites.forward 0 T (Deletion.from_strict ho)), mapClocks_id]
  apply integral_congr_ae (.of_forall fun z => ?_)
  rw [read_mem _ hx, read_mem _ hy]

private theorem jointExpect_pair {n j : ℕ} (D : SKUpper.Trial) (hn : 0 < n) (hN : D.N = n + 1)
    (ht : D.ρ ∈ Set.Ioo (0:ℝ) 1) (hc : WeakClock D) (hν : ∀ q, freeMeasure D {q} = 0)
    (T : CompactTree (Name (SKSharp.JointName j))) (ho : T.orderedForks) (hd : T.labels.Nodup)
    (a b : SKSharp.JointName j) (hab : a ≠ b)
    (ha : (Sum.inl a : Name (SKSharp.JointName j)) ∈ T.labels)
    (hb : (Sum.inl b : Name (SKSharp.JointName j)) ∈ T.labels)
    (hs : ¬ T.shareLeaf (Sum.inl a) (Sum.inl b)) (F : SKSharp.Path.PairSpin D → ℝ) :
    SKSharp.jointExpect D ht.1 T (fun v => F (v a, v b)) =
      ∫ ω, F ω.2 ∂replicaLaw D (T.sharedLevel (Sum.inl a) (Sum.inl b)) := by
  have hp := trialNamedEndpoint_pair D hn hN ht hc hν T ho hd (Sum.inl_injective.ne hab) ha hb hs F
  dsimp only at hp
  refine Eq.trans ?_ hp
  exact namedEval_bridge D ht.1 T ho _ (by simp) (by simp) F

private abbrev J0a : SKSharp.JointName 0 := (none, false)
private abbrev J0b : SKSharp.JointName 0 := (none, true)

private abbrev zeroTimes (a : SKUpper.Level) : SKSharp.JointTimes 0 :=
  (fun i => (Fin.elim0 i : SKUpper.Level), a)

private abbrev zeroPair (D : SKUpper.Trial) (a : SKUpper.Level) :
    SKSharp.JointTimes 0 × SKSharp.JointTest 0 D.N :=
  (zeroTimes a, fun v => (fun p : SKSharp.Path.PairSpin D =>
    |overlap D.N p.1 p.2 - expectedSelfOverlap D a| ^ 8) (v J0a, v J0b))

private theorem zero_chart (a : SKUpper.Level) :
    SKSharp.jointTree (zeroTimes a) =
      (Heat.Spine.hole : Heat.Spine (Name (SKSharp.JointName 0))).pairChart
        (Sum.inl J0a) (Sum.inl J0b) a := rfl

private theorem zero_names_ne : J0a ≠ J0b := by
  intro h
  simp [J0a, J0b] at h

private theorem zero_ne : (Sum.inl J0a : Name (SKSharp.JointName 0)) ≠ Sum.inl J0b :=
  fun h => zero_names_ne (Sum.inl_injective h)

private theorem zero_hs (a : SKUpper.Level) :
    ¬ (SKSharp.jointTree (zeroTimes a)).shareLeaf (Sum.inl J0a) (Sum.inl J0b) ∧
      (SKSharp.jointTree (zeroTimes a)).sharedLevel (Sum.inl J0a) (Sum.inl J0b) = a := by
  rw [zero_chart]
  exact chart_pair_geometry (Sum.inl J0a) (Sum.inl J0b) zero_ne Heat.Spine.hole a trivial

private theorem zero_labels (a : SKUpper.Level) :
    (SKSharp.jointTree (zeroTimes a)).labels =
      (Sum.inl J0a : Name (SKSharp.JointName 0)) ::ₘ (Sum.inl J0b) ::ₘ 0 := by
  rw [zero_chart]
  simp [Heat.Spine.pairChart, Heat.Spine.plug, Scalar.scalarPairTree, CompactTree.twig,
    CompactTree.labels, CompactTree.forestLabels]

private theorem zero_ho (a : SKUpper.Level) :
    (SKSharp.jointTree (zeroTimes a)).orderedForks := by
  rw [zero_chart]
  simp [Heat.Spine.pairChart, Heat.Spine.plug, Scalar.scalarPairTree, CompactTree.twig,
    CompactTree.orderedForks, CompactTree.orderedForest]

private theorem zero_nodup (a : SKUpper.Level) :
    (SKSharp.jointTree (zeroTimes a)).labels.Nodup := by
  rw [zero_labels]
  simp [Multiset.nodup_cons, J0a, J0b]

private theorem zero_mem_a (a : SKUpper.Level) :
    (Sum.inl J0a : Name (SKSharp.JointName 0)) ∈ (SKSharp.jointTree (zeroTimes a)).labels := by
  rw [zero_labels]
  simp

private theorem zero_mem_b (a : SKUpper.Level) :
    (Sum.inl J0b : Name (SKSharp.JointName 0)) ∈ (SKSharp.jointTree (zeroTimes a)).labels := by
  rw [zero_labels]
  simp

private theorem zero_rep (D : SKUpper.Trial) {n : ℕ} (hn : 0 < n) (hN : D.N = n + 1)
    (ht : D.ρ ∈ Set.Ioo (0:ℝ) 1) (hc : WeakClock D) (hν : ∀ q, freeMeasure D {q} = 0)
    (a : SKUpper.Level) :
    SKSharp.jointExpect D ht.1 (SKSharp.jointTree (zeroTimes a))
        (fun v => (fun p : SKSharp.Path.PairSpin D =>
          |overlap D.N p.1 p.2 - expectedSelfOverlap D a| ^ 8) (v J0a, v J0b)) =
      SKSharp.Path.replicaMoment D a 1 8 := by
  rw [jointExpect_pair D hn hN ht hc hν _ (zero_ho a) (zero_nodup a) J0a J0b zero_names_ne
    (zero_mem_a a) (zero_mem_b a) (zero_hs a).1
    (fun p : SKSharp.Path.PairSpin D => |overlap D.N p.1 p.2 - expectedSelfOverlap D a| ^ 8),
    (zero_hs a).2]
  unfold SKSharp.Path.replicaMoment
  simp only [div_one]

private theorem zero_mem_dom (D : SKUpper.Trial) {a : SKUpper.Level}
    (ha : a ∈ Set.Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D) :
    zeroTimes a ∈ SKSharp.jointDomain D 0 (· ≤ ·) := by
  refine ⟨?_, ?_⟩
  · simp
  · intro p hp
    have hpa : p = a := by simpa using hp
    subst hpa
    exact ha

private theorem zero_cont (D : SKUpper.Trial) {n : ℕ} (hn : 0 < n) (hN : D.N = n + 1)
    (ht : D.ρ ∈ Set.Ioo (0:ℝ) 1) (hc : WeakClock D) (hV : VarianceClockMassTransport D)
    (hν : ∀ q, freeMeasure D {q} = 0) (hO : SKSharp.OrderedTraceStatement)
    {a0 : SKUpper.Level} (ha0 : a0 ∈ Set.Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D) :
    ContinuousWithinAt (fun a : SKUpper.Level => SKSharp.Path.replicaMoment D a 1 8)
      (Set.Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D) a0 := by
  have hE : Continuous (expectedSelfOverlap D) :=
    QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)
  have hG : Continuous (fun a : SKUpper.Level => fun v : SKSharp.JointName 0 → Configuration D.N =>
      (fun p : SKSharp.Path.PairSpin D => |overlap D.N p.1 p.2 - expectedSelfOverlap D a| ^ 8)
        (v J0a, v J0b)) := by
    apply continuous_pi
    intro v
    exact ((continuous_const.sub hE).abs).pow 8
  have hφ : Continuous (zeroPair D) :=
    (continuous_const.prodMk continuous_id).prodMk hG
  have hF := (hO D n hn hN ht hc hV 0 3 (Finset.range 4) (le_refl 3) (by simp)).2.1
  have hmaps : Set.MapsTo (zeroPair D)
      (Set.Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D)
      (SKSharp.jointDomain D 0 (· ≤ ·) ×ˢ Set.univ) :=
    fun a ha => ⟨zero_mem_dom D ha, Set.mem_univ _⟩
  have hcomp := ContinuousWithinAt.comp (hF _ (hmaps ha0)) hφ.continuousWithinAt hmaps
  exact ContinuousWithinAt.congr hcomp (fun a _ => (zero_rep D hn hN ht hc hν a).symm)
    (zero_rep D hn hN ht hc hν a0).symm

private theorem mark_mem (D : SKUpper.Trial) {j : ℕ} {y : SKSharp.JointTimes j}
    (hy : y ∈ SKSharp.jointDomain D j (· ≤ ·)) (i : Option (Fin j)) :
    i.elim y.2 y.1 ∈ Set.Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D := by
  rcases hy with ⟨-, h⟩
  cases i with
  | none => exact h _ (by simp)
  | some k => exact h _ (by simp)

public theorem GrowthEighthNear : SKSharp.GrowthEighthNearStatement := by
  intro hO p j
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun N R hR => ?_
  obtain ⟨⟨hS, -⟩, ⟨hOr, hMom⟩⟩ := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, hH, hHW, -, -, -, -, hVar, hν, -, -⟩ := hS
  obtain ⟨-, -, -, -, -, -, hroot⟩ := hOr
  have hmom8 := le_trans
    (Nat.cast_le.2 (show 2 * 8 ≤ 20 * R.order + 2 * R.tailOrder + 16384 by omega)) hroot
  intro w
  have hWpos : 0 < R.W := lt_of_lt_of_le hH hHW
  have hact : ∀ i : Option (Fin w.h), R.active (i.elim w.a w.u) := by
    intro i
    cases i with
    | none => exact w.current
    | some k => exact w.active k
  have hmomAt : ∀ i : Option (Fin w.h), ∀ᵐ z ∂(R.χ),
      SKSharp.Path.replicaMoment R.D (R.mark (i.elim w.a w.u) z) R.W 8 ≤
        (UpperFlank.momentConstant p.top p.C * ((8:ℕ):ℝ) ^ 7) ^ 8 := by
    intro i
    filter_upwards [hMom _ (hact i)] with z hz
    exact (hz 8 (by norm_num) hmom8).1
  filter_upwards [w.domain, ae_all_iff.2 hmomAt] with z hdom hzm
  show ∀ᶠ y in 𝓝[w.strict] (w.times z), ∀ i : Option (Fin w.h),
      SKSharp.Path.replicaMoment R.D (w.markAt y i) 1 8 ≤
        (GrowthInput.num (p := p) 8 * R.W) ^ 8
  rw [Filter.eventually_all]
  intro i
  have hmk : w.markAt (w.times z) i = R.mark (i.elim w.a w.u) z := by
    cases i <;> rfl
  have hmem : w.markAt (w.times z) i ∈ Set.Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport R.D :=
    mark_mem R.D hdom i
  have hcontA := zero_cont R.D w.hn w.hN w.ht w.hc hVar hν hO hmem
  have hcy : ContinuousWithinAt (fun y : SKSharp.JointTimes w.h => w.markAt y i) w.weak
      (w.times z) := by
    apply Continuous.continuousWithinAt
    cases i with
    | none => exact continuous_snd
    | some k => exact (continuous_apply k).comp continuous_fst
  have hmaps : Set.MapsTo (fun y : SKSharp.JointTimes w.h => w.markAt y i) w.weak
      (Set.Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport R.D) :=
    fun y hy => mark_mem R.D hy i
  have hcont : ContinuousWithinAt (fun y : SKSharp.JointTimes w.h =>
      SKSharp.Path.replicaMoment R.D (w.markAt y i) 1 8) w.weak (w.times z) :=
    ContinuousWithinAt.comp (g := fun a : SKUpper.Level => SKSharp.Path.replicaMoment R.D a 1 8)
      (f := fun y : SKSharp.JointTimes w.h => w.markAt y i) (x := w.times z) hcontA hcy hmaps
  have hlt : SKSharp.Path.replicaMoment R.D (w.markAt (w.times z) i) 1 8 <
      (GrowthInput.num (p := p) 8 * R.W) ^ 8 := by
    rw [SKSharp.Energy.replicaMoment_scale R.D _ hWpos 8, hmk]
    have hbd := hzm i
    have hnum : GrowthInput.num (p := p) 8 =
        4 + 2 * (UpperFlank.momentConstant p.top p.C * ((8:ℕ):ℝ) ^ 7) := by
      unfold GrowthInput.num
      ring
    have hX : 0 ≤ UpperFlank.momentConstant p.top p.C * ((8:ℕ):ℝ) ^ 7 :=
      mul_nonneg (UpperFlank.momentConstant_pos p.top p.C).le (by positivity)
    have hC : UpperFlank.momentConstant p.top p.C * ((8:ℕ):ℝ) ^ 7 <
        GrowthInput.num (p := p) 8 := by
      rw [hnum]
      linarith
    calc R.W ^ 8 * SKSharp.Path.replicaMoment R.D (R.mark (i.elim w.a w.u) z) R.W 8
        ≤ R.W ^ 8 * (UpperFlank.momentConstant p.top p.C * ((8:ℕ):ℝ) ^ 7) ^ 8 :=
          mul_le_mul_of_nonneg_left hbd (pow_nonneg hWpos.le 8)
      _ < R.W ^ 8 * (GrowthInput.num (p := p) 8) ^ 8 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hC hX (by norm_num)) (pow_pos hWpos 8)
      _ = (GrowthInput.num (p := p) 8 * R.W) ^ 8 := by ring
  have hev := Filter.Tendsto.eventually_lt_const hlt hcont
  have hsub : w.strict ⊆ w.weak := by
    intro x hx
    rcases hx with ⟨h1, h2⟩
    exact ⟨List.Pairwise.imp (fun h => le_of_lt h) h1, h2⟩
  exact (Filter.Eventually.filter_mono (nhdsWithin_mono _ hsub) hev).mono fun y hy => hy.le

end

end SKSharp.Short.Proofs
