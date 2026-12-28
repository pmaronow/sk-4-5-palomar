module
public import SX.Short.Statements.GrowthTransfer
import EnergyDrawThermalLaw
import EnergyThermalSpineSlot
import EnergyThermalRankResidual

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open UpperFlank BudgetScale Heat Heat.CompactRow Heat.Spine Heat.Sites Heat.MarkedNames Cavity
open SKSharp.Energy SKSharp.Path Heat.CompactShape
open scoped Classical ENNReal Topology

private theorem clip_lipschitz_aux (H : ℝ) :
    LipschitzWith 1 (fun u : ℝ => SKUpper.clip H u) := by
  have h1 : LipschitzWith 0 (fun _ : ℝ => -H) := LipschitzWith.const _
  have h2 : LipschitzWith 0 (fun _ : ℝ => H) := LipschitzWith.const _
  have h3 : LipschitzWith 1 (fun u : ℝ => u) := LipschitzWith.id
  exact (h1.max (h2.min h3)).weaken (by norm_num)

private theorem shortGrowthSlot_diff_sq
    (D : Trial) {H W : ℝ} (hH : 0 < H) (hHW : H ≤ W)
    (b : Bool) (q : Level) (u v : ℝ) :
    (SKSharp.shortGrowthSlot D H W b q u - SKSharp.shortGrowthSlot D H W b q v)^2 ≤
      (u-v)^2/H^2 := by
  have hW : 0 < W := hH.trans_le hHW
  have habs : |SKSharp.shortGrowthSlot D H W b q u - SKSharp.shortGrowthSlot D H W b q v| ≤
      |u-v|/H := by
    cases b
    · simp only [SKSharp.shortGrowthSlot, Bool.false_eq_true, ↓reduceIte]
      rw [show u/W-v/W=(u-v)/W by ring, abs_div, abs_of_pos hW]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hH hHW
    · simp only [SKSharp.shortGrowthSlot, ↓reduceIte]
      rw [show (SKUpper.clip H u-clipMeanAt D H q)/H -
        (SKUpper.clip H v-clipMeanAt D H q)/H = (SKUpper.clip H u-SKUpper.clip H v)/H by ring,
        abs_div, abs_of_pos hH]
      have hc := (clip_lipschitz_aux H).dist_le_mul u v
      have hc' : |SKUpper.clip H u - SKUpper.clip H v| ≤ |u-v| := by
        simpa [Real.dist_eq] using hc
      exact div_le_div_of_nonneg_right hc' hH.le
  calc
    _ = |SKSharp.shortGrowthSlot D H W b q u - SKSharp.shortGrowthSlot D H W b q v|^2 :=
      (sq_abs _).symm
    _ ≤ (|u-v|/H)^2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = (u-v)^2/H^2 := by rw [div_pow, sq_abs]

private theorem shortGrowthSlot_measurable (D : Trial) (H W : ℝ) (b : Bool) (q : Level) :
    Measurable (SKSharp.shortGrowthSlot D H W b q) := by
  have hc : Continuous (fun u : ℝ => SKUpper.clip H u) :=
    (clip_lipschitz_aux H).continuous
  have he : SKSharp.shortGrowthSlot D H W b q =
      fun u => if b then (SKUpper.clip H u - clipMeanAt D H q)/H else u/W := rfl
  rw [he]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact measurable_id.div_const _
  · simp only [↓reduceIte]
    exact (hc.measurable.sub_const _).div_const _

private theorem rawPlanted_meas (D : Trial) (q : Level) :
    Measurable (fun z : Sample D => rawPlanted D q z) := by
  have hm : Measurable (fun z : Sample D => (q, z)) := measurable_const.prodMk measurable_id
  have h := (rawPlanted_joint D).comp hm
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using h

private theorem pathPairRead_adapted_aux (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (q : Level) (F : PairSpin D → ℝ) :
    Measurable[Path.past D q] (Heat.pathPairRead D q F) := by
  let _ : MeasurableSpace (Path.Point D) := Path.past D q
  have hX : Measurable[Path.past D q]
      (fun ω : Path.Point D => Thermal.vectorTrialObservation D q ω.1) := by
    change Measurable[Path.past D q] (fun ω =>
      vectorMeasureJointState D.profile.val D.β (oldTime D) (oldTimeBound D) (q:ℝ).toNNReal ω.1)
    exact Path.state_known hN hρ q
  have he : Heat.pathPairRead D q F = fun ω =>
      Heat.statePairRead D q F (Thermal.vectorTrialObservation D q ω.1) :=
    funext (Heat.pathPairRead_state D q F)
  rw [he]
  exact (Heat.statePairRead_measurable D q F).comp hX

private theorem sidePair_kernel_eq_draw_aux
    (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {X : Type} {p q : Level} {S : Spine X}
    (c : SidePairSlot p q S) (hqp : q ≤ p)
    (hS : (forestShapeLabels S.sideShape).Nodup) :
    ∀ᵐ ω ∂Path.law D,
      (S.trialSideKernel D ω).map
        (fun y => (readSideName D S y c.leftName, readSideName D S y c.rightName)) =
          (Path.draw D q ω).prod (Path.draw D q ω) := by
  let readPair := fun y : SideOutcome D.N S =>
    (readSideName D S y c.leftName, readSideName D S y c.rightName)
  let P := forestShapeOf c.forest
  let K := trialPathForest D q P.1 P.2
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration D.N) P.1
  let _ : IsMarkovKernel (S.trialSideKernel D) := S.trialSideKernel_markov D
  let _ := trialPathForest_markov D q P.1 P.2
  have hmRead : Measurable readPair := measurable_of_finite _
  have hLeftCount : (forestShapeLabels P.1).count c.leftName = 1 := by
    exact c.count c.leftName (by simp)
  have hRightCount : (forestShapeLabels P.1).count c.rightName = 1 := by
    exact c.count c.rightName (by simp)
  have hLeftMem : c.leftName ∈ forestShapeLabels P.1 :=
    Multiset.count_pos.mp (by rw [hLeftCount]; decide)
  have hRightMem : c.rightName ∈ forestShapeLabels P.1 :=
    Multiset.count_pos.mp (by rw [hRightCount]; decide)
  have hLeft (y : SideOutcome D.N S) :
      readSideName D S y c.leftName = forestReadName (Configuration D.N) P.1 c.leftName
        (c.slot.project D.N y) :=
    c.slot.readSideName_eq D y c.leftName hLeftMem
      (Multiset.nodup_iff_count_le_one.mp hS c.leftName)
  have hRight (y : SideOutcome D.N S) :
      readSideName D S y c.rightName = forestReadName (Configuration D.N) P.1 c.rightName
        (c.slot.project D.N y) :=
    c.slot.readSideName_eq D y c.rightName hRightMem
      (Multiset.nodup_iff_count_le_one.mp hS c.rightName)
  have hMapRead (F : PairSpin D → ℝ) :
      (fun ω : Path.Point D => ∫ y, F (readPair y) ∂S.trialSideKernel D ω) =ᵐ[Path.law D]
        (fun ω : Path.Point D => (Path.law D)[Heat.pathPairRead D q F | Path.past D q] ω) := by
    have hdet := Energy.detachedSide_average D hN hρ (min_le_right p q)
      c.forest c.ordered c.leftName c.rightName c.distinct c.count c.trim F
    simp only [min_eq_right hqp] at hdet
    have hside : (fun ω : Path.Point D => ∫ y, F (readPair y) ∂S.trialSideKernel D ω) =
        fun ω => ∫ v, F (forestReadName (Configuration D.N) P.1 c.leftName v,
          forestReadName (Configuration D.N) P.1 c.rightName v) ∂K ω := by
      funext ω
      rw [show (fun y => F (readPair y)) = fun y =>
        F (forestReadName (Configuration D.N) P.1 c.leftName (c.slot.project D.N y),
          forestReadName (Configuration D.N) P.1 c.rightName (c.slot.project D.N y)) by
          funext y
          dsimp only [readPair]
          rw [hLeft, hRight]]
      simpa only [min_eq_right hqp, K] using c.slot.trialSideKernel_integral D ω (fun v =>
        F (forestReadName (Configuration D.N) P.1 c.leftName v,
          forestReadName (Configuration D.N) P.1 c.rightName v))
    exact (Filter.EventuallyEq.of_eq hside).trans hdet
  have hMass (a b : Configuration D.N) :
      ∀ᵐ ω : Path.Point D ∂Path.law D,
        ((S.trialSideKernel D ω).map readPair) {(a,b)} =
          ((Path.draw D q ω).prod (Path.draw D q ω)) {(a,b)} := by
    let F : PairSpin D → ℝ := fun z => ({(a,b)} : Set (PairSpin D)).indicator (fun _ => (1:ℝ)) z
    let _ : IsMarkovKernel (Path.draw D q) := Path.drawMarkov D q
    have hFadapt := pathPairRead_adapted_aux D hN hρ q F
    have hFbound : ∀ ω, ‖Heat.pathPairRead D q F ω‖ ≤ 1 := by
      intro ω
      rw [Heat.pathPairRead_state]
      exact Heat.statePairRead_bound D q F (by
        intro z
        by_cases hz : z = (a,b) <;> simp [F, hz]) _
    have hFi : Integrable (Heat.pathPairRead D q F) (Path.law D) :=
      Integrable.of_bound (hFadapt.mono (Path.pastLe hN hρ q) le_rfl).aestronglyMeasurable
        1 (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hFbound ω)
    have hce : (Path.law D)[Heat.pathPairRead D q F | Path.past D q] =ᵐ[Path.law D]
        Heat.pathPairRead D q F := by
      have hceEq := condExp_of_stronglyMeasurable (Path.pastLe hN hρ q)
        hFadapt.stronglyMeasurable hFi
      exact Filter.Eventually.of_forall fun ω => congrFun hceEq ω
    filter_upwards [hMapRead F, hce] with ω hω hceω
    let _ : IsMarkovKernel (Path.draw D q) := Path.drawMarkov D q
    let _ : IsProbabilityMeasure (Path.draw D q ω) := by infer_instance
    let _ : IsProbabilityMeasure ((Path.draw D q ω).prod (Path.draw D q ω)) := by
      infer_instance
    let _ : IsProbabilityMeasure (S.trialSideKernel D ω) :=
      (S.trialSideKernel_markov D).isProbabilityMeasure ω
    let _ : IsFiniteMeasure ((S.trialSideKernel D ω).map readPair) :=
      Measure.isFiniteMeasure_map _ _
    have hreal : (((S.trialSideKernel D ω).map readPair).real {(a,b)}) =
        (((Path.draw D q ω).prod (Path.draw D q ω)).real {(a,b)}) := by
      have hFcomp : (fun y => F (readPair y)) =
          (readPair ⁻¹' {(a,b)}).indicator (fun _ => (1:ℝ)) := by
        funext y
        by_cases hz : readPair y = (a,b) <;> simp [F, hz]
      calc
        _ = ∫ y, F (readPair y) ∂S.trialSideKernel D ω := by
          rw [measureReal_def, Measure.map_apply hmRead (measurableSet_singleton _)]
          rw [hFcomp]
          exact (integral_indicator_one
            (measurableSet_preimage hmRead (measurableSet_singleton _))).symm
        _ = Heat.pathPairRead D q F ω := hω.trans hceω
        _ = ∫ z, F z ∂(Path.draw D q ω).prod (Path.draw D q ω) := rfl
        _ = _ := by
          change ∫ z, ({(a,b)} : Set (PairSpin D)).indicator (fun _ => (1:ℝ)) z
              ∂(Path.draw D q ω).prod (Path.draw D q ω) =
            (((Path.draw D q ω).prod (Path.draw D q ω)) {(a,b)}).toReal
          exact integral_indicator_one (measurableSet_singleton _)
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact hreal
  filter_upwards [ae_all_iff.mpr (fun ab : PairSpin D => hMass ab.1 ab.2)] with ω hω
  exact Measure.ext_of_singleton hω

private theorem lift_measurable (D : Trial) :
    @Measurable (Path.Point D) (Sample D) _ _ (fun ω => ω) :=
  fun _ h => h.nullMeasurableSet

private theorem centeredScore_measurable (D : Trial) (q : Level) :
    Measurable (fun z : Sample D => centeredScore D q z) := by
  have hrp : Measurable (fun z : Sample D => rawPlanted D q z) := rawPlanted_meas D q
  have hs : Measurable (fun z : Sample D => selfOverlap D q z) :=
    measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q
  have he : (fun z : Sample D => centeredScore D q z) =
      fun z => (rawPlanted D q z - (selfOverlap D q z - expectedSelfOverlap D q))/2 := by
    funext z
    have h := rawPlanted_minus_prefix D q z
    unfold centeredSelf at h
    linarith
  rw [he]
  exact (hrp.sub (hs.sub_const _)).div_const 2

private theorem centeredScore_abs_le (D : Trial) (q : Level) (z : Sample D) :
    |centeredScore D q z| ≤ 5/2 := by
  have h := rawPlanted_minus_prefix D q z
  have h1 := abs_le.mp (rawPlanted_bound D q z)
  have h2 := abs_le.mp (actualCenteredSelf_abs_le D q z)
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

private theorem pointwise_aux (D : Trial) {H W : ℝ} (hH : 0 < H) (hHW : H ≤ W)
    (b : Bool) (q : Level) (z : Sample D) (o : ℝ) :
    (SKSharp.shortGrowthSlot D H W b q (o - expectedSelfOverlap D q) -
      SKSharp.shortGrowthSlot D H W b q (rawPlanted D q z))^2 ≤
      (2*(o - selfOverlap D q z)^2 + 8*(centeredScore D q z)^2)/H^2 := by
  refine (shortGrowthSlot_diff_sq D hH hHW b q _ _).trans ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg H)
  have h := rawPlanted_minus_prefix D q z
  unfold centeredSelf at h
  have he : o - expectedSelfOverlap D q - rawPlanted D q z =
      (o - selfOverlap D q z) - 2*centeredScore D q z := by linarith
  rw [he]
  nlinarith [sq_nonneg (o - selfOverlap D q z + 2*centeredScore D q z)]

private theorem core (hJS : JointSlotsStatement) (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {j : ℕ} (x : JointTimes j) (hx : x ∈ jointDomain D j (· ≤ ·)) (i : Fin j)
    {H W : ℝ} (hH : 0 < H) (hHW : H ≤ W) (b : Bool) {q : Level} (hq : x.1 i = q) :
    let f := fun ω : Path.Point D => jointSideAverage D x (fun t =>
      (SKSharp.shortGrowthSlot D H W b q
          (overlap D.N (t (some i,false)) (t (some i,true)) - expectedSelfOverlap D q) -
        SKSharp.shortGrowthSlot D H W b q (rawPlanted D q ω))^2) ω
    Integrable f (Path.law D) ∧
    (∫ ω, f ω ∂Path.law D) ≤
      16*((∫ ω, Energy.V D q ω ∂Path.law D) + SKUpper.longitudinal D q)/H^2 := by
  intro f
  obtain ⟨hnd, hsl⟩ := hJS D j x hx
  obtain ⟨c, hl, hr, -⟩ := hsl i
  have hqp : x.1 i ≤ x.2 := by
    have h := (List.pairwise_append.mp hx.1).2.2
    exact h (x.1 i) (by simp) x.2 (by simp)
  have hK := sidePair_kernel_eq_draw_aux D hN hρ c hqp hnd
  rw [hl, hr, hq] at hK
  let S := Placement.comb (jointPast x.1)
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ : IsMarkovKernel (S.trialSideKernel D) := S.trialSideKernel_markov D
  let _ : IsMarkovKernel (Path.draw D q) := Path.drawMarkov D q
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let Sl := SKSharp.shortGrowthSlot D H W b q
  let readPair := fun y : SideOutcome D.N S =>
    (readSideName D S y (.inl (some i,false)), readSideName D S y (.inl (some i,true)))
  have hmRead : Measurable readPair := measurable_of_finite _
  let G := fun ω : Path.Point D =>
    (2*drawThermal D q ω + 8*(centeredScore D q ω)^2)/H^2

  have hrp : Measurable (fun z : Sample D => rawPlanted D q z) := rawPlanted_meas D q
  let F := fun s : Sample D × SideOutcome D.N S =>
    (Sl (overlap D.N (readPair s.2).1 (readPair s.2).2 - expectedSelfOverlap D q) -
      Sl (rawPlanted D q s.1))^2
  have hF : Measurable F :=
    (((measurable_of_finite (fun y : SideOutcome D.N S =>
      Sl (overlap D.N (readPair y).1 (readPair y).2 - expectedSelfOverlap D q))).comp
        measurable_snd).sub
      ((shortGrowthSlot_measurable D H W b q).comp (hrp.comp measurable_fst))).pow_const 2
  have hFS : Measurable (fun s : Sample D => ∫ y, F (s,y) ∂S.trialSideKernel D s) :=
    (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := S.trialSideKernel D)).measurable
  have hfm : Measurable f := hFS.comp (lift_measurable D)
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => integral_nonneg fun _ => sq_nonneg _

  have hle : ∀ᵐ ω ∂Path.law D, f ω ≤ G ω := by
    filter_upwards [hK] with ω hω
    have hfe : f ω = ∫ z, (Sl (overlap D.N z.1 z.2 - expectedSelfOverlap D q) -
        Sl (rawPlanted D q ω))^2 ∂(Path.draw D q ω).prod (Path.draw D q ω) := by
      rw [← hω, integral_map hmRead.aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
      rfl
    rw [hfe]
    have hb := integral_mono (μ := (Path.draw D q ω).prod (Path.draw D q ω))
      (Integrable.of_finite) (Integrable.of_finite)
      (fun z => pointwise_aux D hH hHW b q ω (overlap D.N z.1 z.2))
    refine hb.trans (le_of_eq ?_)
    rw [integral_div, integral_add (Integrable.of_finite) (Integrable.of_finite),
      integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul, G, drawThermal]

  have hDT : Integrable (drawThermal D q) (Path.law D) :=
    integrable_condExp.congr (drawThermal_redraw D hN hρ q).symm
  have hcsm : Measurable (fun ω : Path.Point D => (centeredScore D q ω)^2) :=
    ((centeredScore_measurable D q).pow_const 2).comp (lift_measurable D)
  have hcs : Integrable (fun ω : Path.Point D => (centeredScore D q ω)^2) (Path.law D) := by
    refine Integrable.of_bound hcsm.aestronglyMeasurable 7 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have := centeredScore_abs_le D q ω
    nlinarith [abs_nonneg (centeredScore D q ω)]
  have hG : Integrable G (Path.law D) :=
    ((hDT.const_mul 2).add (hcs.const_mul 8)).div_const _
  have hfi : Integrable f (Path.law D) := hG.mono' hfm.aestronglyMeasurable
    (hle.mono fun ω h => by rw [Real.norm_of_nonneg (hf0 ω)]; exact h)
  refine ⟨hfi, (integral_mono_ae hfi hG hle).trans ?_⟩
  have hL : (∫ ω, (centeredScore D q ω)^2 ∂Path.law D) = SKUpper.longitudinal D q :=
    Thermal.integralCompletion _ ((centeredScore_measurable D q).pow_const 2)
  have hGi : (∫ ω, G ω ∂Path.law D) =
      (2*physicalThermalSquare D q + 8*SKUpper.longitudinal D q)/H^2 := by
    simp only [G]
    rw [integral_div, integral_add (hDT.const_mul 2) (hcs.const_mul 8),
      integral_const_mul, integral_const_mul, drawThermal_integral_eq, hL]
  rw [hGi, Thermal.meanV_eq_trace, (native.thermal.1 D hN hρ).2 q]
  apply div_le_div_of_nonneg_right _ (sq_nonneg H)
  have h0 := (Thermal.traceChain D hN hρ q).2.1
  have hL0 : 0 ≤ SKUpper.longitudinal D q := integral_nonneg fun _ => sq_nonneg _
  linarith

public theorem GrowthSlotLoss : SKSharp.GrowthSlotLossStatement := by
  intro hJS p j
  refine Filter.Eventually.of_forall (fun k => Filter.Eventually.of_forall (fun N => ?_))
  intro R hB w z hz i
  have hS := hB.1.1
  have hN : 2 ≤ R.D.N := by have h1 := hS.1; have h2 := hS.2.1; omega
  have hH : 0 < R.H := hS.2.2.2.2.2.2.2.2.2.1
  have hHW : R.H ≤ R.W := hS.2.2.2.2.2.2.2.2.2.2.1
  exact core hJS R.D hN w.ht.1 (w.times z) hz i hH hHW (w.flag i) rfl

end SKSharp.Short.Proofs
