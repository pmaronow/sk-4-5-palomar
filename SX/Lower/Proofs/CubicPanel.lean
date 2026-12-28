module
public import SX.Lower.Statements.Cubic

namespace SKSharp.Lower.Proofs

open MeasureTheory Filter Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
open SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Placement SKSharp.Heat.Sites
open SKSharp.Low

private theorem cubicPanel_clip_bound {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    |SKUpper.clip b x| ≤ b := by
  unfold SKUpper.clip
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem cubicPanel_integrate_abs_measurable {Z : Type} [MeasurableSpace Z]
    (ν : Measure ClockLevel) [IsFiniteMeasure ν] (l : List ClockLevel)
    (F : Z × Times → ℝ) (hF : Measurable F) :
    Measurable (fun x : Z => integrateSlots ν (fun σ => |F (x, σ)|) l id) := by
  exact (measurable_integrateSlots_family ν l (fun z => |F z|) hF.abs).comp
    (measurable_id.prodMk measurable_const)

set_option maxHeartbeats 1000000 in
public theorem CubicPanel : SKSharp.Low.CubicPanelStatement := by
  unfold SKSharp.Low.CubicPanelStatement
  intro _hNorm P X H B hBudget Z _ μ f j D Y A hA S R hR hFresh hLen K Δ hAmp hΔ hChange
  have hμfinite : IsFiniteMeasure μ := Y.finite
  have _instμ : IsFiniteMeasure μ := hμfinite
  have hνfinite : IsFiniteMeasure (freeMeasure X.D) := by
    unfold freeMeasure
    infer_instance
  have _instν : IsFiniteMeasure (freeMeasure X.D) := hνfinite
  have hn : 0 < X.n - 1 := by have := X.hn; omega
  have hN : X.D.N = X.n - 1 + 1 := by have := X.hN; omega
  have hν : ∀ q, freeMeasure X.D {q} = 0 :=
    trialFree_atomless X.D (SKSharp.Heat.CompactRow.trialVarianceClock_properties X.D X.hc).2.1 X.mass
  have hmass : (freeMeasure X.D).real univ ≤ 1 :=
    SKSharp.Heat.Spine.freeReal_mass X.D le_rfl
  have hs : ‖X.D.s‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos X.D.floorRange.1]
    linarith [X.D.floorRange.2]
  have hw : X.cubicWeights.Bounded 2 1 := by
    change (CompactWeights.ofFree X.D.s (freeMeasure X.D)).Bounded 2 1
    have hw₀ := CompactWeights.ofFree_bounded X.D.s (freeMeasure X.D)
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
    · intro q
      exact hw₀.left q |>.trans (by linarith [hs, hmass])
    · intro q
      exact hw₀.right q |>.trans (by linarith [hs, hmass])
    · exact hw₀.free.trans hmass
  have hFree : X.cubicWeights.free = freeMeasure X.D := rfl
  have hwL : Measurable X.cubicWeights.left :=
    CompactWeights.ofFree_left_measurable X.D.s (freeMeasure X.D)
  have hwR : Measurable X.cubicWeights.right :=
    CompactWeights.ofFree_right_measurable X.D.s (freeMeasure X.D)
  have hU : 0 ≤ X.cubicCap := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hr : 0 < X.r := radius_pos (by omega)
  have hη : 0 < Real.sqrt X.r := Real.sqrt_pos.2 hr
  have hb : 0 ≤ H * Real.sqrt X.r := mul_nonneg hBudget.positive.le hη.le
  have hε : 0 ≤ X.r ^ 20 := pow_nonneg hr.le 20
  have hΔ' : 0 ≤ Δ := hΔ
  have hcapBound (x : Z) (z : JointName Y.k → Configuration X.D.N) :
      |Y.screen x z| ≤ X.cubicCap := by
    exact cubicPanel_clip_bound hU (Y.G x z)
  have hscreenMeas : ∀ z : JointName Y.k → Configuration X.D.N,
      Measurable (fun x => Y.screen x z) := by
    intro z
    change Measurable (fun x => SKUpper.clip X.cubicCap (Y.G x z))
    have hc : Continuous (SKUpper.clip X.cubicCap) :=
      continuous_const.max (continuous_const.min continuous_id)
    exact hc.measurable.comp (Y.mg z)
  have hp : ∀ z : JointName Y.k → Bool,
      |pair (none, false) (none, true) z| ≤ 1 :=
    fun z => (pair_abs _ _ z).le
  have hRange : MeasurableSet X.cubicRange := by
    exact measurableSet_le measurable_subtype_coe measurable_const
  let F : Z × Times → ℝ := signedShiftPanel X.D X.ht.1 X.Q X.cubicWeights
    Y.screen (pair (none, false) (none, true)) A 0 S.p S.tree R S.Ξ Y.t X.cubicRange
  let J : Z × Times → ℝ := clippedShiftPanel X.D X.ht.1 (H * Real.sqrt X.r)
    Y.screen A 0 S.p S.tree R S.Ξ Y.t Y.lo Y.hi
  have hF : Measurable F := by
    dsimp [F]
    exact signedShiftPanel_measurable X.D X.ht.1 X.Q X.cubicWeights hwL hwR
      Y.screen hscreenMeas (pair (none, false) (none, true)) hp A 0 S.p S.tree R S.Ξ
      S.motion.measurable Y.t S.motion.target_measurable X.cubicRange hRange
  have hJ : Measurable J := by
    dsimp [J]
    exact clippedShiftPanel_measurable X.D X.ht.1 (H * Real.sqrt X.r)
      Y.screen hscreenMeas A 0 S.p S.tree R S.Ξ S.motion.measurable Y.t Y.lo Y.hi
      S.motion.target_measurable S.motion.lo_measurable S.motion.hi_measurable
  let W₀ : ℝ :=
    (1 + (1 + ((S.tree.size + 2 * S.slots.length : ℕ) : ℝ)) * 2) ^ S.slots.length
  have hAmpEq : S.amp = W₀ * cumulantBound A := by rfl
  have hWnonneg : 0 ≤ S.amp := by rw [hAmpEq]; positivity
  have hCnear : 0 ≤ 2 * (S.amp * X.cubicCap) := by positivity
  have hEfar : 0 ≤ Δ * X.cubicCap := mul_nonneg hΔ' hU
  have hTailConst : 0 ≤ S.amp * (96 * X.cubicCap * X.r ^ 20) := by positivity
  have hBoundF : ∀ z, ‖F z‖ ≤ 2 * (S.amp * (X.cubicCap * 2 ^ A.card)) := by
    intro z
    dsimp [F]
    have hh := signedShiftPanel_bound X.D X.ht.1 X.Q X.cubicWeights Y.screen
      (pair (none, false) (none, true)) A 0 S.p S.tree S.slots R hR hw hU hcapBound hp
      S.Ξ Y.t X.cubicRange z
    dsimp only at hh
    calc
      ‖F z‖ ≤ 2 * (W₀ * (cumulantBound A * (X.cubicCap * 2 ^ A.card))) := by
        simpa only [F, W₀] using hh
      _ = 2 * (S.amp * (X.cubicCap * 2 ^ A.card)) := by rw [hAmpEq]; ring
  have hBoundJ : ∀ z, ‖J z‖ ≤ 2 * (X.cubicCap * 2 ^ A.card) := by
    intro z
    dsimp [J]
    exact clippedShiftPanel_bound X.D X.ht.1 hb hU Y.screen hcapBound A 0 S.p S.tree R
      S.Ξ Y.t Y.lo Y.hi z
  have hAmtMeas : Measurable (fun x : Z =>
      integrateSlots (freeMeasure X.D) (fun σ => |F (x, σ)|) R.freeSlots id) :=
    cubicPanel_integrate_abs_measurable (freeMeasure X.D) R.freeSlots F hF
  have hAmtBound (x : Z) :
      ‖integrateSlots (freeMeasure X.D) (fun σ => |F (x, σ)|) R.freeSlots id‖ ≤
        (freeMeasure X.D).real univ ^ R.freeSlots.length *
        (2 * (S.amp * (X.cubicCap * 2 ^ A.card))) := by
    apply integrateSlots_norm_le (freeMeasure X.D) R.freeSlots
      (fun σ => |F (x, σ)|) (by positivity) ?_ id
    intro σ
    simpa only [Real.norm_eq_abs, abs_abs] using hBoundF (x, σ)
  have hAmtInt : Integrable (S.amount R) μ := by
    change Integrable (fun x : Z => integrateSlots (freeMeasure X.D)
      (fun σ => |F (x, σ)|) R.freeSlots id) μ
    exact Integrable.of_bound hAmtMeas.aestronglyMeasurable _ (.of_forall hAmtBound)
  let U (σ : Times) := symbolicCubicCharge X.D R.tree A (Real.sqrt X.r) σ
  have hUreg : Regular U :=
    symbolicCubicCharge_regular X.D X.ht.1 R.tree A hη
  have hUnon : ∀ σ, 0 ≤ U σ :=
    symbolicCubicCharge_nonneg X.D R.tree A hη.le
  have hNear : ∀ᵐ x ∂μ, ∀ σ,
      shiftNear R.freeSlots σ (Y.lo x) (Y.hi x) → |F (x, σ)| ≤
        (2 * (S.amp * X.cubicCap)) * U σ := by
    filter_upwards [S.motion.valid] with x hx
    intro σ _
    have h := signedShiftPanel_near X.D hn hN X.ht X.hc hν X.Q X.cubicWeights hw hU
      hη Y.screen hcapBound (pair (none, false) (none, true)) hp A hA S.panel.fresh hR
      (S.panel.route_top hR) (S.panel.route_labels hR) hFresh S.motion X.cubicRange x hx σ
    dsimp only at h
    calc
      |F (x, σ)| ≤ 2 * (W₀ * cumulantBound A * X.cubicCap) * U σ := by
        simpa only [F, U, W₀] using h
      _ = (2 * (S.amp * X.cubicCap)) * U σ := by rw [hAmpEq]
  have hFar : ∀ᵐ x ∂μ, ∀ σ,
      ¬ shiftNear R.freeSlots σ (Y.lo x) (Y.hi x) →
        |F (x, σ)| ≤ (Δ * X.cubicCap) * U σ + S.amp * |J (x, σ)| +
          S.amp * (96 * X.cubicCap * X.r ^ 20) := by
    filter_upwards [S.motion.valid] with x hx
    intro σ hAway
    have h := signedShiftPanel_far X.D hn hN X.ht X.hc hν X.Q X.cubicWeights hw hU
      hη hb hε hΔ' Y.screen hcapBound (pair (none, false) (none, true)) hp A hA
      S.panel.fresh hR (S.panel.route_top hR) (S.panel.route_labels hR) hFresh S.motion
      X.cubicRange hBudget.tail hChange x hx σ hAway
    have hC₁ : X.cubicCap * (2 * (2:ℝ) ^ A.card) * (A.card * X.r ^ 20) =
        48 * X.cubicCap * X.r ^ 20 := by
      rw [hA]
      norm_num
      ring
    dsimp only at h
    rw [hC₁] at h
    have h' : |F (x, σ)| ≤ Δ * X.cubicCap * U σ +
        W₀ * cumulantBound A * |J (x, σ)| +
          W₀ * cumulantBound A * (48 * X.cubicCap * X.r ^ 20 +
            48 * X.cubicCap * X.r ^ 20) := by
      simpa only [F, J, U, W₀, CubicStamp.tree] using h
    calc
      |F (x, σ)| ≤ Δ * X.cubicCap * U σ +
          W₀ * cumulantBound A * |J (x, σ)| +
            W₀ * cumulantBound A * (48 * X.cubicCap * X.r ^ 20 +
              48 * X.cubicCap * X.r ^ 20) := h'
      _ = Δ * X.cubicCap * U σ + S.amp * |J (x, σ)| +
          S.amp * (96 * X.cubicCap * X.r ^ 20) := by rw [← hAmpEq]; ring
  have hPint :
      integrateSlots (freeMeasure X.D) U R.freeSlots id ≤ 3 * X.cubicYoung := by
    dsimp [U, Sample.cubicYoung]
    simpa only [hA, Nat.cast_ofNat] using
      integrateSlots_symbolicCubicCharge_le X.D X.ht.1 (freeMeasure X.D) hmass
        R.freeSlots (freeSlots_unique S.panel.fresh hR) R.tree A hFresh id hη
  let E : Finset (Name (JointName Y.k)) :=
    ((Finset.univ : Finset (JointName Y.k)).filter fun o =>
      o ≠ (none, false) ∧ o ≠ (none, true)).image Sum.inl
  have hE : ∀ z ∈ E, z ∈ S.tree.labels ∧
      z ≠ (Sum.inl (none, false) : Name (JointName Y.k)) ∧
      z ≠ (Sum.inl (none, true) : Name (JointName Y.k)) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨o, ho, rfl⟩
    obtain ⟨_, ho₀, ho₁⟩ := Finset.mem_filter.mp ho
    refine ⟨?_, ?_, ?_⟩
    · rw [S.panel.names]
      exact active_original ∅ o
    · simpa using ho₀
    · simpa using ho₁
  have hG' : ∀ (x : Z) (u v : Name (JointName Y.k) → Configuration X.D.N),
      (∀ z ∈ E, u z = v z) → Y.screen x (old u) = Y.screen x (old v) := by
    intro x u v he
    apply congrArg (SKUpper.clip X.cubicCap)
    apply Y.ignore x
    intro o ho₀ ho₁
    have hmem : Sum.inl o ∈ E := Finset.mem_image.mpr ⟨o,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ho₀, ho₁⟩⟩, rfl⟩
    exact he (Sum.inl o) hmem
  have hTop : (1 : ClockLevel) ∉ S.tree.forkNodes := S.panel.top
  have hNodup :
      ((↑(S.slots.map Prod.fst) : Multiset (Name (JointName Y.k))) + S.tree.labels).Nodup := by
    change ((↑(S.slots.map Prod.fst) : Multiset (Name (JointName Y.k))) +
      (historyTree (none, false) (none, true) S.p S.bs).labels).Nodup
    rw [S.panel.label_sum]
    exact (active A).nodup
  have hClocks : (S.tree.windowForks univ).Nodup := by
    rw [comb_clocks, Multiset.add_comm, Multiset.cons_add, zero_add]
    exact S.panel.unique
  have hJprice (σ : Times) :
      (∫ x, |J (x, σ)| ∂μ) ≤
        16 * X.cubicCap * Y.e * (H * Real.sqrt X.r *
          frozenReplicaTotal X.D R.tree A σ 1 +
          Real.sqrt (frozenReplicaTotal X.D R.tree A σ 1) *
            Real.sqrt (frozenReplicaTotal X.D R.tree A σ 2)) := by
    dsimp [J]
    exact clippedShiftPanel_fixed X.D hn hN ⟨X.ht.1, X.ht.2⟩ X.hc hν 0 S.p
      (Sum.inl (none, false)) (Sum.inl (none, true))
      S.bs S.slots S.panel.fresh hNodup hClocks R hR (S.panel.route_top hR) A hA
      (S.panel.route_labels hR) hFresh Y.screen E hE hG' hb hU hcapBound μ S.Ξ Y.t Y.lo Y.hi
      S.motion σ
  have hJbudget :
      (∫ x, integrateSlots (freeMeasure X.D) (fun σ => |J (x, σ)|)
        R.freeSlots id ∂μ) ≤
        48 * X.cubicCap * Y.e * (H * Real.sqrt X.r * X.cubicMoment 1 +
          Real.sqrt (X.cubicMoment 1) * Real.sqrt (X.cubicMoment 2)) := by
    simpa only [Sample.cubicMoment] using
      integrateSlots_three_budget X.D X.ht.1 (freeMeasure X.D) hmass R.freeSlots
        (freeSlots_unique S.panel.fresh hR) R.tree A hA hFresh id hU hb S.motion.nonneg μ
        J hJ (by positivity) hBoundJ hJprice
  have hEst :
      (∫ x, integrateSlots (freeMeasure X.D) (fun σ => |F (x, σ)|)
        R.freeSlots id ∂μ) ≤
        (Y.e * (R.freeSlots.length : ℝ) * (2 * (S.amp * X.cubicCap)) +
          μ.real univ * (Δ * X.cubicCap)) * integrateSlots (freeMeasure X.D) U R.freeSlots id +
        S.amp * (∫ x, integrateSlots (freeMeasure X.D) (fun σ => |J (x, σ)|)
          R.freeSlots id ∂μ) + μ.real univ * (S.amp * (96 * X.cubicCap * X.r ^ 20)) := by
    exact integrateSlots_shift_panel_difference (freeMeasure X.D) hmass μ R.freeSlots id
      Y.lo Y.hi S.motion.lo_measurable S.motion.hi_measurable S.motion.occupation F J hF hJ
      (by positivity) (by positivity) hBoundF hBoundJ U hUreg hUnon hCnear hEfar hWnonneg
      hTailConst hNear hFar
  have he : 0 ≤ Y.e := S.motion.nonneg
  have hcoef :
      Y.e * (R.freeSlots.length : ℝ) * (2 * (S.amp * X.cubicCap)) +
        μ.real univ * (Δ * X.cubicCap) ≤
      Y.e * 6 * (2 * (K * X.cubicCap)) + Δ * X.cubicCap := by
    have hlen' : (R.freeSlots.length : ℝ) ≤ 6 := by exact_mod_cast hLen
    have hleft :
        Y.e * (R.freeSlots.length : ℝ) * (2 * (S.amp * X.cubicCap)) ≤
          Y.e * 6 * (2 * (K * X.cubicCap)) := by
      gcongr
    have hmass' := mul_le_of_le_one_left hEfar Y.mass
    nlinarith [hleft]
  have hJtail :
      S.amp * (∫ x, integrateSlots (freeMeasure X.D) (fun σ => |J (x, σ)|)
        R.freeSlots id ∂μ) + μ.real univ * (S.amp * (96 * X.cubicCap * X.r ^ 20)) ≤
      K * (48 * X.cubicCap * Y.e * (H * Real.sqrt X.r * X.cubicMoment 1 +
          Real.sqrt (X.cubicMoment 1) * Real.sqrt (X.cubicMoment 2))) +
        K * (96 * X.cubicCap * X.r ^ 20) := by
    have hMassTail := mul_le_of_le_one_left (by positivity : 0 ≤ S.amp * (96 * X.cubicCap * X.r ^ 20)) Y.mass
    have hA : S.amp * (∫ x, integrateSlots (freeMeasure X.D) (fun σ => |J (x, σ)|)
        R.freeSlots id ∂μ) ≤ S.amp *
      (48 * X.cubicCap * Y.e * (H * Real.sqrt X.r * X.cubicMoment 1 +
          Real.sqrt (X.cubicMoment 1) * Real.sqrt (X.cubicMoment 2))) :=
      mul_le_mul_of_nonneg_left hJbudget hWnonneg
    have hM1 : 0 ≤ X.cubicMoment 1 := by
      unfold Sample.cubicMoment
      exact integral_nonneg fun q => evenReplicaCharge_nonneg X.D 1 q
    have hM2 : 0 ≤ X.cubicMoment 2 := by
      unfold Sample.cubicMoment
      exact integral_nonneg fun q => evenReplicaCharge_nonneg X.D 2 q
    have hB : S.amp *
      (48 * X.cubicCap * Y.e * (H * Real.sqrt X.r * X.cubicMoment 1 +
          Real.sqrt (X.cubicMoment 1) * Real.sqrt (X.cubicMoment 2))) ≤
      K * (48 * X.cubicCap * Y.e * (H * Real.sqrt X.r * X.cubicMoment 1 +
          Real.sqrt (X.cubicMoment 1) * Real.sqrt (X.cubicMoment 2))) := by
      exact mul_le_mul_of_nonneg_right hAmp (by positivity [hM1, hM2])
    have hC : S.amp * (96 * X.cubicCap * X.r ^ 20) ≤ K * (96 * X.cubicCap * X.r ^ 20) := by
      gcongr
    nlinarith [hA, hB, hC, hMassTail]
  have hPnon : 0 ≤ integrateSlots (freeMeasure X.D) U R.freeSlots id :=
    integrateSlots_nonneg _ _ _ hUnon _
  have hKnonneg : 0 ≤ K := hWnonneg.trans hAmp
  have hCoeffNon : 0 ≤ Y.e * 6 * (2 * (K * X.cubicCap)) + Δ * X.cubicCap := by
    positivity
  have hPterm :
      (Y.e * (R.freeSlots.length : ℝ) * (2 * (S.amp * X.cubicCap)) +
          μ.real univ * (Δ * X.cubicCap)) * integrateSlots (freeMeasure X.D) U R.freeSlots id ≤
        (Y.e * 6 * (2 * (K * X.cubicCap)) + Δ * X.cubicCap) * (3 * X.cubicYoung) := by
    exact mul_le_mul hcoef hPint hPnon hCoeffNon
  have hFinal :
      (∫ x, integrateSlots (freeMeasure X.D) (fun σ => |F (x, σ)|)
        R.freeSlots id ∂μ) ≤
      (Y.e * 6 * (2 * (K * X.cubicCap)) + Δ * X.cubicCap) * (3 * X.cubicYoung) +
        K * (48 * X.cubicCap * Y.e * (H * Real.sqrt X.r * X.cubicMoment 1 +
          Real.sqrt (X.cubicMoment 1) * Real.sqrt (X.cubicMoment 2))) +
        K * (96 * X.cubicCap * X.r ^ 20) := by
    exact hEst.trans (by nlinarith [hPterm, hJtail])
  have hAmtAbs (x : Z) : |S.amount R x| =
      integrateSlots (freeMeasure X.D) (fun σ => |F (x, σ)|) R.freeSlots id := by
    unfold CubicStamp.amount
    rw [abs_of_nonneg (integrateSlots_nonneg _ _ _ (fun _ => abs_nonneg _) _)]
  have hL1 : (∫ x, |S.amount R x| ∂μ) ≤
      (Y.e * 6 * (2 * (K * X.cubicCap)) + Δ * X.cubicCap) * (3 * X.cubicYoung) +
        K * (48 * X.cubicCap * Y.e * (H * Real.sqrt X.r * X.cubicMoment 1 +
          Real.sqrt (X.cubicMoment 1) * Real.sqrt (X.cubicMoment 2))) +
        K * (96 * X.cubicCap * X.r ^ 20) := by
    calc
      _ = ∫ x, integrateSlots (freeMeasure X.D) (fun σ => |F (x, σ)|)
          R.freeSlots id ∂μ := integral_congr_ae (.of_forall hAmtAbs)
      _ ≤ _ := hFinal
  unfold Bill
  exact ⟨hAmtInt, by simpa [Sample.cubicCost] using hL1⟩

end SKSharp.Lower.Proofs
