module
public import ScorePower
public import FourPapersCommon.BoundedContinuousApproximation

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open Set Filter FourPapersCommon SpinGlass SpinGlass.Targets
open scoped InnerProductSpace NNReal Topology ContDiff
namespace SKSharp.Planted
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

namespace Test
variable (T : Test)

def round (i : ℕ) := Paper.parisiGridRound (vectorDyadicIndex i)

lemma round_meas (i : ℕ) : Measurable (round i) := Paper.measurable_parisiGridRound _

lemma slow {P : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ i in atTop, P j i) :
    ∃ J : ℕ → ℕ, Tendsto J atTop atTop ∧ ∀ᶠ i in atTop, P (J i) i := by
  classical
  refine ⟨fun i => Nat.findGreatest (fun j => P j i) i, tendsto_atTop.mpr fun j => ?_,?_⟩
  · filter_upwards [eventually_ge_atTop j,h j] with i hi hu
    exact Nat.le_findGreatest (P := fun j => P j i) hi hu
  filter_upwards [h 0] with i hi
  exact Nat.findGreatest_spec (P := fun j => P j i) (Nat.zero_le _) hi

theorem approximate (ν : Measure Paper.Overlap) [IsFiniteMeasure ν]
    (f : Paper.Overlap → ℝ) (hf : Measurable f) (K : ℝ) (hk : 0 ≤ K)
    (hb : ∀ q, |f q| ≤ K) :
    ∃ g : ℕ → Paper.Overlap → ℝ, (∀ i, Measurable (g i)) ∧ (∀ i q, |g i q| ≤ K) ∧
      ∀ᵐ q ∂ν, Tendsto (fun i => g i (round i q)) atTop (𝓝 (f q)) := by
  obtain ⟨u,hc,hB,hu⟩ := exists_continuous_bounded_ae_approximation ν f hf K hk hb
  have he (j : ℕ) : ∀ᶠ i in atTop, ∀ q,
      dist (u j (round i q)) (u j q) < 1/((j:ℝ)+1) := by
    obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (hc j)) (1/((j:ℝ)+1)) (by positivity)
    have hlim : Tendsto (fun i => 1/((vectorDyadicIndex i+1:ℕ):ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp tendsto_vectorDyadicIndex
    filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with i hi q
    apply hU
    rw [round,Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (Paper.le_parisiGridRound _ q))]
    exact (Paper.parisiGridRound_sub_lt_mesh _ q).trans hi
  obtain ⟨J,hJ,hstep⟩ := slow he
  refine ⟨fun i => u (J i),fun i => (hc _).measurable,fun i => hB _,?_⟩
  filter_upwards [hu] with q hq
  have hz : Tendsto (fun i => u (J i) (round i q) - u (J i) q) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq,sub_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      _ ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hJ)
    filter_upwards [hstep] with i hi
    exact (show |u (J i) (round i q) - u (J i) q| < 1/((J i:ℝ)+1) from by
      rw [← Real.dist_eq]; exact hi q).le
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hz.add (hq.comp hJ)

structure Regular (K B : ℝ) : Prop where
  kernel : Measurable T.κ
  center : Measurable T.b
  size₁ : 0 ≤ K
  size₂ : 0 ≤ B
  bounded₁ : ∀ q, |T.κ q| ≤ K
  bounded₂ : ∀ q, |T.b q| ≤ B

theorem rounded {K B : ℝ} (h : T.Regular K B) (ν : Measure Paper.Overlap) [IsFiniteMeasure ν] :
    ∃ S : ℕ → Test, (∀ i, (S i).Regular K B) ∧ (∀ i, (S i).j = T.j) ∧
      ∀ᵐ q ∂ν, Tendsto (fun i => (S i).κ (round i q)) atTop (𝓝 (T.κ q)) ∧
        Tendsto (fun i => (S i).b (round i q)) atTop (𝓝 (T.b q)) := by
  obtain ⟨u,hu,hb,hl⟩ := approximate ν T.κ h.kernel K h.size₁ h.bounded₁
  obtain ⟨v,hv,hc,hm⟩ := approximate ν T.b h.center B h.size₂ h.bounded₂
  exact ⟨fun i => ⟨u i,v i,T.j⟩,fun i => ⟨hu i,hv i,h.size₁,h.size₂,hb i,hc i⟩,
    fun _ => rfl,hl.and hm⟩

end Test

end
end SKSharp.Planted
