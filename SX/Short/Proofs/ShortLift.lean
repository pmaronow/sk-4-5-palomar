module
public import SX.Short.Statements.Local

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter
open SKSharp SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.Spine SKSharp.Heat.Sites
open SKSharp.UpperFlank SKSharp.History SKSharp.Heat.MarkedNames SKUpper
open SKSharp.Heat.CompactShape QuantitativePaper QuantitativeFollowup
open scoped Classical

private def twigNames {X : Type} (B : Observations X) : List X :=
  B.flatMap fun z => [z.2.1, z.2.2]

private theorem jointTwigNames_nodup {l : ℕ} (τ : Fin l → Level) :
    (twigNames (SKSharp.jointPast τ)).Nodup := by
  unfold twigNames SKSharp.jointPast
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    simp
  · rw [List.pairwise_ofFn]
    intro i j hij x hx hy
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h <;> simp_all

private theorem comb_labels_aux {X : Type} (B : Observations X) :
    (comb B).labels = (↑(twigNames B) : Multiset X) := by
  induction B with
  | nil => simp [twigNames, comb, Spine.labels]
  | cons z B ih =>
    obtain ⟨q, a, b⟩ := z
    simp only [twigNames, List.flatMap_cons, comb, Spine.labels,
      CompactTree.forestLabels, CompactTree.labels, CompactTree.twig, ih,
      zero_add, add_zero, List.cons_append, List.nil_append,
      ← Multiset.cons_coe, Multiset.cons_add]

private theorem comb_sideShape_nodup {l : ℕ} (τ : Fin l → Level) :
    (forestShapeLabels (Spine.sideShape (SKSharp.Heat.Placement.comb
      (SKSharp.jointPast τ)))).Nodup := by
  rw [Spine.sideShape_labels]
  have hlabels : (SKSharp.Heat.Placement.comb (SKSharp.jointPast τ)).labels =
      (↑(twigNames (SKSharp.jointPast τ)) : Multiset (Name (JointName l))) :=
    comb_labels_aux (SKSharp.jointPast τ)
  rw [hlabels, Multiset.coe_nodup]
  exact jointTwigNames_nodup τ

private theorem comb_locate {X : Type} (B : Observations X) :
    ∀ z ∈ B, Nonempty (SideSlot z.1 (Spine.two z.2.1 z.2.2) (comb B)) := by
  induction B with
  | nil => intro z hz; cases hz
  | cons h B ih =>
    intro z hz
    obtain ⟨q, c, d⟩ := h
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ⟨SideSlot.left (comb B) .nil⟩
    · obtain ⟨j⟩ := ih z hz'
      exact ⟨SideSlot.step j⟩

private noncomputable def packPairSlot {X : Type} (p q : Level) (S : Spine X)
    (a b : X) (hqp : q ≤ p) (hab : a ≠ b)
    (slot : SideSlot q (Spine.two a b) S) : SidePairSlot p q S := by
  refine ⟨Spine.two a b, (min_eq_right hqp).symm ▸ slot, ?_, a, b, hab, ?_, ?_⟩
  · simp [CompactForest.forward, Spine.two, forestShapeOf, CompactShape.shapeOf,
      CompactTree.twig]
    exact ⟨trivial, trivial, trivial⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp [Spine.two, CompactTree.twig, forestShapeOf, CompactShape.shapeOf,
        CompactShape.shapeLabels, forestShapeLabels, hab]
    · obtain rfl := Finset.mem_singleton.mp hz
      simp [Spine.two, CompactTree.twig, forestShapeOf, CompactShape.shapeOf,
        CompactShape.shapeLabels, forestShapeLabels, hab.symm]
  · right
    refine ⟨min_eq_right hqp, ?_⟩
    simp [Spine.two, CompactForest.trimKeep, CompactTree.trimKeep, CompactTree.twig, hab]

private noncomputable def twigPairSlot {l : ℕ} (τ : Fin l → Level)
    (p : Level) (i : Fin l) (hqi : τ i ≤ p) :
    SidePairSlot p (τ i) (comb (SKSharp.jointPast τ)) := by
  let a : Name (JointName l) := Sum.inl (some i, false)
  let b : Name (JointName l) := Sum.inl (some i, true)
  have hab : a ≠ b := by simp [a, b]
  have hmem : (τ i, a, b) ∈ SKSharp.jointPast τ := by
    unfold SKSharp.jointPast
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  exact packPairSlot p (τ i) (comb (SKSharp.jointPast τ)) a b hqi hab
    (Classical.choice (comb_locate (SKSharp.jointPast τ) (τ i, a, b) hmem))

private theorem shortEndpoint_active {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z) (hu : u.Valid)
    (w : Word) (hw : w.length ≤ x.d) (b : Bool) :
    rankHistoryActive u.ζ u.o u.χ (some (upperChoiceShift x.r x.A w.length b)) := by
  let _ := hu.finite
  have hA : 0 < x.A := by linarith [x.geometry.1]
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hshift : upperChoiceShift x.r x.A w.length b ≤ 2 * upperRankShift x.r x.A x.d := by
    exact (upperChoiceShift_mem hr hA hw b).2
  have hsched : ∀ᵐ z ∂u.χ, u.o z ∈ scheduledRanks u.ζ x.r x.A x.d u.j := by
    have hm := hu.scheduled
    have he : scheduledRankLaw u.ζ x.r x.A x.d u.j =
        volume.restrict (scheduledRanks u.ζ x.r x.A x.d u.j) := rfl
    rw [he] at hm
    exact ae_of_ae_map hu.growth.rankMeas.aemeasurable
      ((ae_restrict_mem (scheduledRanks_measurable x.r x.A x.d u.j)).filter_mono
        (ae_mono hm))
  filter_upwards [hsched] with z hz
  have hz' : u.o z ∈ goodRanks u.ζ (x.d + 1)
      (fun i => 2 * upperRankShift x.r x.A i) (upperGrowth x.A u.j)
      (2 * upperRankShift x.r x.A x.d) := by
    simpa [scheduledRanks, ShortCase.d] using hz
  have hwindow := (goodRanks_shift hz').1 (upperChoiceShift x.r x.A w.length b)
    ⟨(upperChoiceShift_mem hr hA hw b).1, hshift⟩
  exact hwindow

private theorem span_le_sqrt {s : ShortScope} {n : ℕ} (x : ShortCase s n)
    (j m : ℕ) (hj : (j : ℝ) ≤ (2 * (s.Cv + 1)) * BudgetScale.ell x.D.N)
    (hm : m ≤ x.d) :
    upperTotalSpan x.r x.A j m ≤ Real.sqrt x.r := by
  have hspan : upperTotalSpan x.r x.A j m ≤ x.r ^ (199/200:ℝ) :=
    ((x.geometry.2.2.2.2.2.2.2 j hj).2 m hm).1
  have hr := radius_pos x.D.positiveSize
  have hr1 := radius_le x.D.positiveSize
  have hpow : x.r ^ (199/200:ℝ) ≤ Real.sqrt x.r := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)
  exact hspan.trans hpow

public theorem ShortLift : SKSharp.ShortLiftStatement := by
  intro hInputs
  unfold ShortThen
  intro Z _ s a
  obtain ⟨k₀, hFamily⟩ := hInputs.growth hInputs.exp hInputs.err Z s.beta s.K s.B 1 a
    s.top s.C s.Cw s.Q s.Cv s.interior s.c s.cw s.q s.cv
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hFamily
  refine Filter.eventually_atTop.mpr ⟨k₀, ?_⟩
  intro k hk
  refine Filter.eventually_atTop.mpr ⟨n₀, ?_⟩
  intro n hn x hka u hu f w hw hLocal
  let _ := hu.finite
  let _ := hu.listFinite
  have hDN : x.D.N = n := by simpa [ShortCase.D, atProfile] using x.time.1
  have hcapA : x.A ≤ x.r ^ (-(7/20:ℝ)) := by
    simpa [ShortCase.A, ShortCase.r, ShortCase.D, atProfile, hDN, x.time.1] using x.cap
  have hpolyA : x.A ≤ (BudgetScale.ell n) ^ s.B := by
    simpa [ShortCase.A, ShortCase.D, atProfile, hDN, x.time.1] using x.poly
  have hgrowth := hn₀ n hn x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty
    x.controls x.delta x.geometry.1 hcapA hpolyA x.i x.high x.band x.near x.U x.coarse
  obtain ⟨cap, hcap⟩ := hu.caps
  have hζ : u.ζ ≤ x.η₀ := hcap.sub
  have hAt := hgrowth x.geometry (ζ := u.ζ) (χ := u.χ) (x := u.o) (q := u.q)
    hζ hu.growth w.length (by
      have hw' : w.length ≤ x.d + 1 := by omega
      simpa [ShortCase.d] using hw')
  have hThermal := hAt.1
  have hA : 0 < x.A := by linarith [x.geometry.1]
  have hM : 0 < x.M := Energy.clockMass_pos x.D x.penalty.1
  have hFactor : 0 ≤ x.A ^ 13 / x.M := div_nonneg (pow_nonneg hA.le _) hM.le
  have hmono : Sides.price w.length k₀ ≤ Sides.price w.length k :=
    Energy.price_mono_depth w.length hk
  have hprice₀ : Sides.price w.length k₀ * (x.A ^ 13 / x.M) ≤
      Sides.price w.length k * (x.A ^ 13 / x.M) :=
    mul_le_mul_of_nonneg_right hmono hFactor
  have hprice : Sides.price w.length k₀ * x.A ^ 13 / x.M ≤
      Sides.price w.length k * x.A ^ 13 / x.M := by
    calc
      _ = Sides.price w.length k₀ * (x.A ^ 13 / x.M) := by ring
      _ ≤ Sides.price w.length k * (x.A ^ 13 / x.M) := hprice₀
      _ = _ := by ring
  have hout : ∀ b, Energy.WordThermalPrice x.D u.χ (u.p w.length b)
      (u.avg f w b) (Sides.price w.length k * x.A ^ 13 / x.M) := by
    intro b
    let l := u.len w
    let τ : Z → Fin l → Level := fun z => u.past w z
    let S : Z → Spine (Name (JointName l)) := fun z => comb (jointPast (τ z))
    let endpoint : Z → Level := u.p w.length b
    let shift := upperChoiceShift x.r x.A w.length b
    rcases hLocal with ⟨hMarks, hStage, hHistory, hMeas, hTest, hMoments⟩
    rcases hMarks with ⟨hPastActive, hLastActive, hPastMeas, hBaseMeas, hMarksAE⟩
    rcases hStage with ⟨hStageMap, hStageOffsets, hStageAE⟩
    have hendpointActive : rankHistoryActive u.ζ u.o u.χ (some shift) := by
      simpa [shift] using shortEndpoint_active u hu w hw b
    have hJBound : (u.j : ℝ) ≤ (2 * (s.Cv + 1)) * BudgetScale.ell x.D.N := by
      obtain ⟨cap, hcap⟩ := hu.caps
      exact hcap.index
    have hSpan := span_le_sqrt x u.j w.length hJBound (by omega)
    have hPastLe : ∀ i : Fin l, ∀ᵐ z ∂u.χ, τ z i ≤ endpoint z := by
      intro i
      filter_upwards [hMarksAE, hStageAE] with z hm hs
      have hpb : u.past w z i ≤ u.base w z := hm.2.2 i
      cases b
      · exact hpb.trans (le_of_lt hs.2.1)
      · exact hpb.trans (le_of_lt (hs.2.1.trans hs.2.2.1))
    have hWpos : 0 < x.W := by
      unfold ShortCase.W UpperFlank.width
      positivity [hA, radius_pos x.D.positiveSize]
    have hDist : ∀ i : Fin l, ∀ᵐ z ∂u.χ,
        |((τ z i : Level) : ℝ) - ((endpoint z : Level) : ℝ)| ≤ Real.sqrt x.r := by
      intro i
      filter_upwards [hMarksAE, hStageAE] with z hm hs
      have hpb : u.past w z i ≤ u.base w z := hm.2.2 i
      have hupper : (endpoint z : ℝ) - (u.past w z i : ℝ) ≤
          upperTotalSpan x.r x.A u.j w.length := by
        have hRaw := (hs.2.2.2.1 i).2
        cases b
        · have hpv : u.p w.length false z ≤ u.p w.length true z := le_of_lt hs.2.2.1
          have hpv' : (u.p w.length false z : ℝ) ≤ (u.p w.length true z : ℝ) := by
            exact_mod_cast hpv
          change (u.p w.length true z : ℝ) - (u.past w z i : ℝ) ≤ _ at hRaw
          change (u.p w.length false z : ℝ) - (u.past w z i : ℝ) ≤ _
          linarith
        · change (u.p w.length true z : ℝ) - (u.past w z i : ℝ) ≤ _ at hRaw
          exact hRaw
      have hle : (u.past w z i : Level) ≤ endpoint z := by
        cases b
        · exact hpb.trans (le_of_lt hs.2.1)
        · exact hpb.trans (le_of_lt (hs.2.1.trans hs.2.2.1))
      have hle' : (u.past w z i : ℝ) ≤ (endpoint z : ℝ) := by exact_mod_cast hle
      have hupper' : (endpoint z : ℝ) - (u.past w z i : ℝ) ≤ Real.sqrt x.r :=
        hupper.trans hSpan
      rw [abs_le]
      constructor <;> linarith
    have hAnchorEq :
        (fun z => rankHistoryMark u.ζ u.o u.q (some shift) z) = endpoint := by
      funext z
      simp [endpoint, ShortRun.p, shift, rankHistoryMark, upperChoiceShift]
    have hF : ∀ᵐ z ∂u.χ, ∀ᵐ ω ∂Path.law x.D, ∀ y,
        |(|u.centered f w z (fun o => readSideName x.D (S z) y (Sum.inl o))|)| ≤
          Sides.price w.length a * ∏ i : Fin l,
            (1 + |(overlap x.D.N
              (readSideName x.D (S z) y (Sum.inl (some i, false)))
              (readSideName x.D (S z) y (Sum.inl (some i, true))) -
              expectedSelfOverlap x.D (τ z i)) / x.W|)^1 := by
      filter_upwards [hTest] with z hz
      rcases hz with ⟨_, hBound, _⟩
      exact Filter.Eventually.of_forall fun ω y => by
        have hPoint := hBound (fun o => readSideName x.D (S z) y (Sum.inl o))
        simpa [Sides.price, SKSharp.shortTwigTest, τ, S, abs_div, abs_of_pos hWpos,
          abs_abs, pow_one] using hPoint
    have hSlots : ∀ i : Fin l, ∀ᵐ z ∂u.χ,
        ∃ c : SidePairSlot (endpoint z) (τ z i) (S z),
          (fun y =>
            (overlap x.D.N
              (readSideName x.D (S z) y (Sum.inl (some i, false)))
              (readSideName x.D (S z) y (Sum.inl (some i, true))) -
              expectedSelfOverlap x.D (τ z i)) / x.W) = c.charge x.D x.W := by
      intro i
      filter_upwards [hPastLe i] with z hqi
      let c := twigPairSlot (τ z) (endpoint z) i hqi
      refine ⟨c, ?_⟩
      funext y
      exact (SidePairSlot.charge_eq_names x.D c x.W y (comb_sideShape_nodup (τ z))).symm
    have hThermEndpoint := hThermal (Name (JointName l)) (Fin l) (some shift) hendpointActive
      (Finset.univ : Finset (Fin l)) (u.offsets w) (by
        have hseed : u.seed ≤ 2 := by unfold ShortRun.seed; split <;> omega
        simpa [l, ShortRun.len] using Nat.add_le_add_left hseed w.length)
      (fun i _ => hPastActive i)
      S
      (fun z ω y => |u.centered f w z (fun o => readSideName x.D (S z) y (Sum.inl o))|)
      (fun i z y =>
        (overlap x.D.N
          (readSideName x.D (S z) y (Sum.inl (some i, false)))
          (readSideName x.D (S z) y (Sum.inl (some i, true))) -
          expectedSelfOverlap x.D (τ z i)) / x.W)
      (fun i _ => hDist i)
      hF
      (fun i hi => hSlots i)
    have hThermK : Energy.WordThermalPrice x.D u.χ endpoint (u.avg f w b)
        (Sides.price w.length k * x.A ^ 13 / x.M) := by
      have hAveq : u.avg f w b =
          (fun z ω => ∫ y, |u.centered f w z
            (fun o => readSideName x.D (S z) y (Sum.inl o))| ∂(S z).trialSideKernel x.D ω) := by
        funext z ω
        rfl
      have hThermStart : Energy.WordThermalPrice x.D u.χ endpoint (u.avg f w b)
          (Sides.price w.length k₀ * x.A ^ 13 / x.M) := by
        rw [hAveq]
        rw [← hAnchorEq]
        exact hThermEndpoint
      exact ⟨hThermStart.longitudinal.enlarge hprice,
        hThermStart.longitudinalSq.enlarge hprice,
        hThermStart.transverse.enlarge hprice,
        hThermStart.transverseSq.enlarge hprice⟩
    exact hThermK
  change ∀ b, Energy.WordThermalPrice x.D u.χ (u.p w.length b) (u.avg f w b)
    (Sides.price w.length k * x.A ^ 13 / x.M)
  exact hout

end SKSharp.Short.Proofs
