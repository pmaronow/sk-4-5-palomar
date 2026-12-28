module
public import SX.Short.Statements.OrderedCurrent
import UNearMaskReceipts
import UShortClip

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup UpperFlank
open scoped Classical Topology BigOperators

noncomputable section

open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c
  (P_prob w_nonneg w_sum abs_wsum_le mc c_abs clip_cont mG ov_S_sq thermal_eq)

private theorem mean_continuous (D : Trial) : Continuous (expectedSelfOverlap D) :=
  continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem self_continuous (D : Trial) (ω : Sample D) :
    Continuous (fun q => selfOverlap D q ω) :=
  ((continuous_vectorMeasureSpinMean_path D.profile.val D.β (oldTime D) (oldTimeBound D)
    ω.1).norm.pow 2).div_const _

private theorem weight_continuous (D : Trial) (hρ : 0 < D.ρ) (ω : Sample D)
    (σ : Configuration D.N) : Continuous (fun q => jointSpinWeight D q ω σ) :=
  shiftedRestartSpinContinuity_of_deps D hρ ω.1 σ

private theorem clip_test_continuous (D : Trial) (hρ : 0 < D.ρ) {H : ℝ} (hH : 0 ≤ H) :
    Continuous (shortTieClip D H) := by
  let _ := P_prob D
  have hclip (σ τ : Configuration D.N) :
      Continuous (fun q => SKUpper.clip H (overlap D.N σ τ - expectedSelfOverlap D q)) :=
    (clip_cont H).comp (continuous_const.sub (mean_continuous D))
  have hmean : Continuous (clipMeanAt D H) := by
    refine continuous_of_dominated (F := pairClipAt D H) (bound := fun _ => H)
      ?_ ?_ (integrable_const H) ?_
    · intro q
      exact ((pairClipAt_joint D hρ H).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact fun q => .of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact pairClipAt_abs_le D hH q ω
    · refine .of_forall fun ω => ?_
      unfold pairClipAt
      exact continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun τ _ =>
        ((weight_continuous D hρ ω σ).mul (weight_continuous D hρ ω τ)).mul (hclip σ τ)
  exact continuous_pi fun w => (hclip (w (some 0, false)) (w (some 0, true))).sub hmean

private theorem thermal_continuous (D : Trial) (hρ : 0 < D.ρ) :
    Continuous (physicalThermalSquare D) := by
  let _ := P_prob D
  rw [funext (thermal_eq D)]
  refine continuous_of_dominated (bound := fun _ => (4 : ℝ)) ?_ ?_ (integrable_const 4) ?_
  · intro q
    exact ((mG D jointSpinVersion hρ).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact fun q => .of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_wsum_le _ (w_nonneg D q ω) (w_sum D q ω) _ _ (ov_S_sq D q ω)
  · refine .of_forall fun ω => continuous_finsetSum _ fun σ _ =>
      continuous_finsetSum _ fun τ _ => ?_
    exact ((weight_continuous D hρ ω σ).mul (weight_continuous D hρ ω τ)).mul
      ((continuous_const.sub (self_continuous D ω)).pow 2)

private theorem variance_continuous (D : Trial) :
    Continuous (fun q => ∫ ω, centeredSelf D q ω ^ 2 ∂physicalLaw D) := by
  let _ := P_prob D
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro q
    exact (((mc D).comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
  · exact fun q => .of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (c_abs D q ω)
  · exact .of_forall fun ω => ((self_continuous D ω).sub (mean_continuous D)).pow 2

private def supported (D : Trial) : Set Level :=
  Ioo (0 : Level) 1 ∩ freeSupport D

private def weakPairs (D : Trial) : Set ShortOrderedZ :=
  {z | z.2 ∈ supported D ∧ z.1 ∈ supported D ∧ z.2 ≤ z.1}

private theorem weakPairs_measurable (D : Trial) : MeasurableSet (weakPairs D) := by
  have h : MeasurableSet (supported D) :=
    measurableSet_Ioo.inter (Measure.isClosed_support (μ := freeMeasure D)).measurableSet
  have hle : MeasurableSet {z : ShortOrderedZ | z.2 ≤ z.1} :=
    measurableSet_le (f := Prod.snd) (g := Prod.fst) measurable_snd measurable_fst
  exact (h.preimage measurable_snd).inter
    ((h.preimage measurable_fst).inter hle)

private theorem single_mem_domain {D : Trial} {rel : Level → Level → Prop} {q p : Level}
    (hq : q ∈ supported D) (hp : p ∈ supported D) (hqp : rel q p) :
    ((![q], p) : JointTimes 1) ∈ jointDomain D 1 rel := by
  refine ⟨by simp [List.ofFn_succ, hqp], ?_⟩
  intro x hx
  have hx' : x = q ∨ x = p := by simpa [List.ofFn_succ] using hx
  rcases hx' with rfl | rfl
  · exact hq
  · exact hp

private theorem rank_width_nonneg {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) :
    0 ≤ d.H :=
  mul_nonneg (radius_pos d.D.positiveSize).le
    (Real.rpow_nonneg (zero_le_one.trans d.x.one) _)

private theorem trace_continuousOn {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) :
    ContinuousOn (d.gate true) (weakPairs d.D) ∧
    ContinuousOn (d.R 5 true) (weakPairs d.D) := by
  have htime : Continuous (ShortOrderedData.time true) := by
    refine (continuous_pi fun i => ?_).prodMk continuous_fst
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact continuous_snd
  have hy : Continuous (d.y true) :=
    htime.prodMk ((clip_test_continuous d.D d.f.ht.1 (rank_width_nonneg d)).comp continuous_snd)
  have hmaps : MapsTo (d.y true) (weakPairs d.D) (jointDomain d.D 1 (· ≤ ·) ×ˢ univ) :=
    fun _ hz => ⟨single_mem_domain hz.1 hz.2.1 hz.2.2, mem_univ _⟩
  obtain ⟨_, hterms, hmixed, _⟩ := d.f.ready 0
  have hterms' : ContinuousOn (d.f.T.terms 1 ∘ d.y true) (weakPairs d.D) :=
    hterms.comp hy.continuousOn hmaps
  have hmixed' : ContinuousOn (d.f.T.mixed 1 ∘ d.y true) (weakPairs d.D) :=
    hmixed.comp hy.continuousOn hmaps
  exact ⟨((continuous_apply (4 : Fin 8)).comp_continuousOn hterms').sub
      (continuousOn_const.mul hmixed'),
    (continuous_apply (5 : Fin 8)).comp_continuousOn hterms'⟩

private theorem endpoint_continuous (b : Bool) : Continuous (shortOrderedEnd b) := by
  cases b
  · exact continuous_snd
  · exact continuous_fst

private theorem trace_aestronglyMeasurable {D : Trial} {χ : Measure ShortOrderedZ}
    (b : Bool) {f : ShortOrderedZ → ℝ} (hf : ContinuousOn f (weakPairs D))
    (h : ∀ᵐ z ∂χ, (shortOrderedEnd b z, z.2) ∈ weakPairs D) :
    AEStronglyMeasurable (fun z => f (shortOrderedEnd b z, z.2)) χ := by
  have hm : Measurable ((weakPairs D).piecewise f (fun _ => 0)) :=
    hf.measurable_piecewise continuousOn_const (weakPairs_measurable D)
  have hcomp := hm.comp ((endpoint_continuous b).prodMk continuous_snd).measurable
  refine hcomp.aestronglyMeasurable.congr ?_
  filter_upwards [h] with z hz
  exact piecewise_eq_of_mem _ _ _ hz

private def retained {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (k : ℕ) : Set Level :=
  {q | q ∈ supported d.D ∧
    (d.u k ≤ (q : ℝ) ∧ d.u k ≤ cdf d.D ((q : ℝ) / 2)) ∧ d.x.v ≤ cdf d.D q ∧
    cdf d.D q + (varianceMap d.D q : ℝ) ≤ k * d.x.v ∧
    |rightCurvature d.D (varianceMap d.D q)| ≤ 3 * d.x.b₀}

private theorem retained_ae {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (k : ℕ)
    (hg : d.Geometry k) : ∀ᵐ q ∂d.x.η, q ∈ retained d k := by
  filter_upwards [hg.carrier] with q hq
  rcases hq with ⟨hs, hpin, hmid, hhalf, hcap, hcurv, _⟩
  exact ⟨hs, ⟨hmid, hhalf⟩, hpin.2.2, hcap, hcurv⟩

private theorem retained_right_ae {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (k : ℕ)
    (hg : d.Geometry k) :
    ∀ᵐ q ∂d.x.η, q ∈ retained d k ∧ NeBot (𝓝[retained d k ∩ Ioi q] q) := by
  let _ : NullSingletonClass d.x.η :=
    ⟨fun q => le_antisymm
      ((hg.νdom {q}).trans_eq (actualFree_atomless d.x.geometry.2.1 d.x.geometry.2.2.1 q))
      bot_le⟩
  have hc : {q ∈ retained d k | 𝓝[retained d k ∩ Ioi q] q = ⊥}.Countable :=
    countable_setOfPred_isolated_right_within
  filter_upwards [retained_ae d k hg, hc.ae_notMem d.x.η] with q hq hnot
  exact ⟨hq, ⟨fun hz => hnot ⟨hq, hz⟩⟩⟩

private theorem ae_endpoint {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) {k : ℕ}
    (hg : d.Geometry k) (b : Bool) {P : Level → Prop} (h : ∀ᵐ q ∂d.x.η, P q) :
    ∀ᵐ z ∂d.χ, P (shortOrderedEnd b z) :=
  ae_of_ae_map (endpoint_continuous b).measurable.aemeasurable ((ae_mono (hg.dom b)) h)

private theorem local_of_retained {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (k : ℕ)
    {q p : Level} (hq : q ∈ retained d k) (hp : p ∈ retained d k) (hqp : q < p) :
    d.Local k q p := by
  have hv : 0 ≤ d.x.v :=
    mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) d.D.floorRange.1.le
  have hb : 0 ≤ d.x.b₀ := mul_nonneg (radius_pos d.D.positiveSize).le
    (Real.rpow_nonneg (zero_le_one.trans d.x.one) _)
  refine ⟨single_mem_domain hq.1 hp.1 hqp, hq.2.1, hq.2.2.1, ?_, ?_⟩
  · refine hp.2.2.2.1.trans ?_
    simpa only [mul_assoc] using le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg k) hv)
      (by norm_num : (1 : ℝ) ≤ 2)
  · exact hp.2.2.2.2.trans (by linarith only [hb])

private theorem diagonal_bounds {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (k : ℕ)
    (hm : d.MixedPoint k) (ht : d.TwoPoint k)
    (hgate : ContinuousOn (d.gate true) (weakPairs d.D))
    (hterm : ContinuousOn (d.R 5 true) (weakPairs d.D))
    {q : Level} (hq : q ∈ retained d k) (hright : NeBot (𝓝[retained d k ∩ Ioi q] q)) :
    |d.gate false (q, q)| ≤ (k : ℝ)^12 * d.mCap k q q ∧
    |d.R 5 false (q, q)| ≤ (k : ℝ)^4 * d.H * (d.x.b₀ * d.V q + d.x.v * d.T q) := by
  let F := 𝓝[retained d k ∩ Ioi q] q
  let _ : NeBot F := hright
  have hev : ∀ᶠ p in F, p ∈ retained d k ∧ q < p := eventually_mem_nhdsWithin
  have hpairs : Tendsto (fun p : Level => (p, q)) F (𝓝[weakPairs d.D] (q, q)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_id.prodMk continuous_const).continuousWithinAt,
        hev.mono fun _ hp => ⟨hq.1, hp.1.1, hp.2.le⟩⟩
  have hdiag : (q, q) ∈ weakPairs d.D := ⟨hq.1, hq.1, le_rfl⟩
  have hT : Continuous d.T := thermal_continuous d.D d.f.ht.1
  have hV : Continuous d.V := variance_continuous d.D
  have hM : Continuous (fun p => (k : ℝ)^12 * d.mCap k q p) :=
    continuous_const.mul (continuous_const.mul
      ((continuous_const.mul (continuous_const.add hT)).add
        ((Real.continuous_sqrt.comp hT).mul continuous_const)))
  have hP : Continuous (fun p => (k : ℝ)^4 * d.H * (d.x.b₀ * d.V p + d.x.v * d.T p)) :=
    continuous_const.mul ((continuous_const.mul hV).add (continuous_const.mul hT))
  constructor
  · exact le_of_tendsto_of_tendsto ((hgate (q, q) hdiag).tendsto.comp hpairs).abs
      hM.continuousWithinAt (hev.mono fun p hp => hm q p (local_of_retained d k hq hp.1 hp.2))
  · exact le_of_tendsto_of_tendsto ((hterm (q, q) hdiag).tendsto.comp hpairs).abs
      hP.continuousWithinAt (hev.mono fun p hp => ht q p (local_of_retained d k hq hp.1 hp.2))

public theorem ShortOrderedDiagonal : SKSharp.ShortOrderedDiagonalStatement := by
  intro s n d k hgood hm ht b
  have hEnds (e : Bool) : ∀ᵐ z ∂d.χ, shortOrderedEnd e z ∈ retained d k :=
    ae_endpoint d hgood.geom e (retained_ae d k hgood.geom)
  have hOrd : ∀ᵐ z ∂d.χ, z.2 < z.1 := by
    have hle : d.χ ≤ d.π := selectedPairList_le _ _ _ _ _ _
    exact ae_mono hle (d.pair.actual.pair.mono fun _ hz => hz.1)
  obtain ⟨hgate, hterm⟩ := trace_continuousOn d
  have hweak : ∀ᵐ z ∂d.χ, (shortOrderedEnd b z, z.2) ∈ weakPairs d.D := by
    filter_upwards [hEnds false, hEnds b, hOrd] with z hq hp hqp
    refine ⟨hq.1, hp.1, ?_⟩
    cases b
    · exact le_rfl
    · exact hqp.le
  refine ⟨trace_aestronglyMeasurable b hgate hweak, trace_aestronglyMeasurable b hterm hweak, ?_⟩
  cases b
  · have hq := ae_endpoint d hgood.geom false (retained_right_ae d k hgood.geom)
    filter_upwards [hq] with z hz
    exact diagonal_bounds d k hm ht hgate hterm hz.1 hz.2
  · filter_upwards [hEnds false, hEnds true, hOrd] with z hq hp hqp
    have hlocal := local_of_retained d k hq hp hqp
    exact ⟨hm _ _ hlocal, ht _ _ hlocal⟩

end
end SKSharp.Short.Proofs
