module

public import SX.Short.Statements.GrowthCut

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology
open SKSharp
open UpperFlank BudgetScale Heat Heat.CompactRow Heat.Spine Heat.Sites Heat.MarkedNames Cavity

private theorem price_mono_aux (d : ℕ) {j k : ℕ} (h : j ≤ k) :
    Sides.price d j ≤ Sides.price d k := by
  unfold Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private theorem strict_sub_weak (D : Trial) (h : ℕ) :
    jointDomain D h (· < ·) ⊆ jointDomain D h (· ≤ ·) := by
  intro t ht
  simp only [jointDomain, Set.mem_ofPred_eq] at ht ⊢
  exact ⟨ht.1.imp fun hab => hab.le, ht.2⟩

private theorem slice_cont {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {F : α × β → γ} {V : Set α} {S : Set β} {c : β}
    (hF : ContinuousOn F (V ×ˢ S)) (hc : c ∈ S) :
    ContinuousOn (fun y => F (y, c)) V :=
  hF.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hy => Set.mk_mem_prod hy hc)

private theorem abs_bound_of_closure {α : Type*} [TopologicalSpace α] {V U : Set α}
    {f : α → ℝ} {x : α} {B : ℝ} (hxV : x ∈ V) (hUV : U ⊆ V) (hxcl : x ∈ closure U)
    (hfc : ContinuousOn f V) (hev : ∀ᶠ y in 𝓝[U] x, |f y| ≤ B) : |f x| ≤ B := by
  have : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxcl
  have hT0 : Tendsto f (𝓝[V] x) (𝓝 (f x)) := hfc x hxV
  have hT : Tendsto f (𝓝[U] x) (𝓝 (f x)) := hT0.mono_left (nhdsWithin_mono x hUV)
  exact le_of_tendsto ((continuous_abs.tendsto (f x)).comp hT) hev

public theorem GrowthCutTrace : SKSharp.GrowthCutTraceStatement := by
  intro hS hO p j
  refine (Filter.eventually_ge_atTop j).mono fun k hjk => ?_
  refine Filter.Eventually.of_forall fun N => ?_
  intro R hR
  obtain ⟨⟨hBase, hBlocks⟩, hSN, hFN⟩ := hR
  obtain ⟨⟨hSc, -⟩, -⟩ := hBase
  obtain ⟨-, -, -, -, -, hr0, -, -, -, -, -, hM0, -, -, -, hV, -, -, -⟩ := hSc
  obtain ⟨⟨-, -⟩, hInv, -, hCoef⟩ := hBlocks
  unfold growthCut
  intro w
  filter_upwards [hCoef w, hSN w, hFN w, w.domain] with z hcoef hsn hfn hdz
  obtain ⟨hcast, hinv, hign, -⟩ := hInv w z
  have hxV : w.times z ∈ jointDomain R.D w.h (· ≤ ·) := hdz
  unfold ShortGrowthCutAt
  dsimp only
  refine ⟨hcast, hinv, hign, ?_, ?_, ?_⟩
  · exact le_trans hcoef.2.1 (price_mono_aux R.m hjk)
  · intro hxU
    have hsB := hsn.self_of_nhdsWithin hxU
    have hfB := hfn.self_of_nhdsWithin hxU
    refine ⟨?_, ?_⟩
    · exact le_trans hsB (mul_le_mul_of_nonneg_right (price_mono_aux R.m hjk) (pow_nonneg hr0.le 4))
    · exact le_trans hfB (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (price_mono_aux R.m hjk) (Real.rpow_nonneg hr0.le _)) hM0.le)
  · intro P hPc hPU
    obtain ⟨hVU, hXc0, -⟩ := hO R.D w.n w.hn w.hN w.ht w.hc hV w.h 4 (Finset.range 5)
      (by norm_num) (by simp)
    have hUV := strict_sub_weak R.D w.h
    have hXc := slice_cont hXc0
      (Set.mem_univ (timesOverlap (w.full z) (none, false) (none, true)))
    have hPy := slice_cont hPc (Set.mem_univ (w.full z))
    have hPs : ContinuousOn (fun y => ∑ i, P (y, w.full z) i) (jointDomain R.D w.h (· ≤ ·)) :=
      continuousOn_finsetSum Finset.univ fun i _ => continuousOn_pi.mp hPy i
    have hfc : ContinuousOn (fun y : JointTimes w.h =>
        jointExpect R.D w.ht.1 (jointTree y) (timesOverlap (w.full z) (none, false) (none, true))
          - ∑ i, P (y, w.full z) i) (jointDomain R.D w.h (· ≤ ·)) :=
      hXc.fun_sub hPs
    have hxcl : w.times z ∈ closure (jointDomain R.D w.h (· < ·)) := hVU hxV
    have hev : ∀ᶠ y in 𝓝[jointDomain R.D w.h (· < ·)] (w.times z),
        |jointExpect R.D w.ht.1 (jointTree y) (timesOverlap (w.full z) (none, false) (none, true))
          - ∑ i, P (y, w.full z) i| ≤
          R.price k * R.r ^ (1/50 : ℝ) / R.M + R.price k * R.r ^ 4 := by
      filter_upwards [hsn, hfn, eventually_mem_nhdsWithin] with y h1 h2 hyU
      obtain ⟨-, -, -, -, -, -, -, hXE, hEb⟩ :=
        hS R.D w.n w.hn w.hN w.ht w.hc hV w.h 4 (Finset.range 5) (by norm_num) (by simp)
          y hyU (w.cut z) (w.castFull z) (w.full z) hcast hinv hign
      simp only [Nat.reduceAdd] at hEb
      have hb1 : w.payment z y ≤ R.price k * R.r ^ 4 :=
        le_trans h1 (mul_le_mul_of_nonneg_right (price_mono_aux R.m hjk) (pow_nonneg hr0.le 4))
      have hb2 : w.fifth z y ≤ R.price k * R.r ^ (1/50 : ℝ) / R.M :=
        le_trans h2 (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (price_mono_aux R.m hjk) (Real.rpow_nonneg hr0.le _)) hM0.le)
      unfold GrowthInput.payment at hb1
      unfold GrowthInput.fifth at hb2
      rw [hPU y hyU (w.full z)]
      have hEabs := abs_le.mp hEb
      rw [abs_le]
      constructor <;> linarith [hEabs.1, hEabs.2, hXE, hb1, hb2]
    exact abs_bound_of_closure (f := fun y : JointTimes w.h =>
        jointExpect R.D w.ht.1 (jointTree y) (timesOverlap (w.full z) (none, false) (none, true))
          - ∑ i, P (y, w.full z) i) (x := w.times z) hxV hUV hxcl hfc hev

end SKSharp.Short.Proofs
