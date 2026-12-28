module
public import SX.Lower.Statements.Growth

namespace SKSharp.Lower.Proofs

open Filter Topology Set
open SKUpper

private theorem past_last {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) (x : ℝ) :
    X.past (e :: s) x (Fin.last s.length) = X.mark s e x := by
  simp [SKSharp.Low.Sample.past, SKSharp.Low.Sample.offsets, SKSharp.Low.Sample.mark]

private theorem translatedMark_continuous (u : ℝ) :
    Continuous (fun x : ℝ => SKSharp.LowerFork.translatedMark u x) :=
  continuous_projIcc.comp (continuous_id.add continuous_const)

private theorem chart_order {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (hX : X.Charts) (s : History.Word) (hs : s.length ≤ X.d) (e : Bool) (x : ℝ)
    (hx : x ∈ X.region) :
    (List.ofFn (X.past (e :: s) x)).Pairwise (· < ·) ∧
    (∀ q ∈ List.ofFn (X.past (e :: s) x), q ∈ Ioo (0 : Level) 1 ∩ freeSupport X.D) ∧
    X.mark s e x < X.mark (e :: s) false x ∧ X.mark (e :: s) false x < 1 := by
  have hdep : SKSharp.Low.depth (e :: s) ≤ X.d := by
    simpa [SKSharp.Low.depth] using hs
  obtain ⟨hpair, hmem⟩ := hX.strict (e :: s) hdep false x hx
  have hpair' : (List.ofFn (X.past (e :: s) x) ++ [X.mark (e :: s) false x]).Pairwise (· < ·) :=
    hpair
  have hmem' : ∀ q ∈ List.ofFn (X.past (e :: s) x) ++ [X.mark (e :: s) false x],
      q ∈ Ioo (0 : Level) 1 ∩ freeSupport X.D := hmem
  have hsplit := List.pairwise_append.1 hpair'
  have hlast : X.past (e :: s) x (Fin.last s.length) ∈ List.ofFn (X.past (e :: s) x) := by
    simp only [List.mem_ofFn]
    exact ⟨_, rfl⟩
  have hT : X.mark (e :: s) false x ∈ [X.mark (e :: s) false x] := List.mem_singleton_self _
  have hlt := hsplit.2.2 _ hlast _ hT
  rw [past_last] at hlt
  refine ⟨hsplit.1, fun q hq => hmem' q (List.mem_append_left _ hq), hlt, ?_⟩
  exact (hmem' (X.mark (e :: s) false x) (List.mem_append_right _ hT)).1.2

private theorem growth_limits_at {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (hX : X.Charts) (hW : SKSharp.WeakSplitIntegralStatement)
    (s : History.Word) (hs : s.length ≤ X.d) (e : Bool) :
    ContinuousOn (X.slope s e) X.region ∧
    ∀ x ∈ X.region, X.mark s e x < X.mark (e :: s) false x ∧
      Tendsto (X.interiorSlope s e x) (𝓝[>] (X.mark s e x)) (𝓝 (X.slope s e x)) := by
  have hn : 0 < X.n - 1 := by have := X.hn; omega
  have hN : X.D.N = X.n - 1 + 1 := by have := X.hn; rw [X.hN]; omega
  have hdep : SKSharp.Low.depth (e :: s) ≤ X.d := by
    simpa [SKSharp.Low.depth] using hs
  obtain ⟨A, Z, -, hZ, hUZ, -⟩ :=
    hW X.D (X.n - 1) hn hN X.ht X.hc X.mass s.length

  have memV : ∀ x ∈ X.region, ∀ v : Level, X.mark s e x ≤ v → v < 1 →
      (X.past (e :: s) x, v) ∈ SKSharp.jointContinuation X.D s.length (· ≤ ·) := by
    intro x hx v hv hv1
    obtain ⟨hp, hm, -, -⟩ := chart_order X hX s hs e x hx
    refine ⟨hp.imp fun h => h.le, hm, ?_, hv1⟩
    show X.past (e :: s) x (Fin.last s.length) ≤ v
    rw [past_last]
    exact hv

  have memU : ∀ x ∈ X.region, ∀ v : Level, X.mark s e x < v → v < 1 →
      (X.past (e :: s) x, v) ∈ SKSharp.jointContinuation X.D s.length (· < ·) := by
    intro x hx v hv hv1
    obtain ⟨hp, hm, -, -⟩ := chart_order X hX s hs e x hx
    refine ⟨hp, hm, ?_, hv1⟩
    show X.past (e :: s) x (Fin.last s.length) ≤ v
    rw [past_last]
    exact hv.le

  have hF : ContinuousOn (fun x => Z ((X.past (e :: s) x, X.mark s e x), X.test (e :: s) x))
      X.region := by
    have hφ : ContinuousOn (fun x => ((X.past (e :: s) x, X.mark s e x), X.test (e :: s) x))
        X.region :=
      ((continuousOn_pi.2 fun i => (translatedMark_continuous _).continuousOn).prodMk
        (translatedMark_continuous _).continuousOn).prodMk
        (continuousOn_pi.2 fun G => hX.continuous (e :: s) hdep G)
    refine hZ.comp hφ (fun x hx => ?_)
    obtain ⟨-, -, hT, hT1⟩ := chart_order X hX s hs e x hx
    exact Set.mk_mem_prod (memV x hx (X.mark s e x) le_rfl (lt_trans hT hT1)) (Set.mem_univ _)

  have hkey : ∀ x ∈ X.region,
      X.mark s e x < X.mark (e :: s) false x ∧
      X.slope s e x = Z ((X.past (e :: s) x, X.mark s e x), X.test (e :: s) x) ∧
      Tendsto (X.interiorSlope s e x) (𝓝[>] (X.mark s e x))
        (𝓝 (Z ((X.past (e :: s) x, X.mark s e x), X.test (e :: s) x))) := by
    intro x hx
    obtain ⟨-, -, hT, hT1⟩ := chart_order X hX s hs e x hx
    have : (𝓝[>] (X.mark s e x)).NeBot := nhdsGT_neBot_of_exists_gt ⟨_, hT⟩

    have h2 : ∀ᶠ v in 𝓝 (X.mark s e x), v < X.mark (e :: s) false x := by
      have h := (continuous_subtype_val.tendsto (X.mark s e x)).eventually
        (gt_mem_nhds (Subtype.coe_lt_coe.2 hT))
      exact h.mono fun v hv => Subtype.coe_lt_coe.1 hv
    have h1 : ∀ᶠ v in 𝓝[>] (X.mark s e x), X.mark s e x < v :=
      self_mem_nhdsWithin
    have h3 : ∀ᶠ v in 𝓝[>] (X.mark s e x), v < X.mark (e :: s) false x :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds h2
    have hev := h1.and h3

    have hZv : ∀ v : Level, X.mark s e x < v → v < X.mark (e :: s) false x →
        Z ((X.past (e :: s) x, v), X.test (e :: s) x) =
          SKSharp.jointSecond X.D X.ht.1 X.Q (X.test (e :: s) x) (none, false) (none, true)
            (SKSharp.jointPast (X.past (e :: s) x)) 0 1 v := by
      intro v hv hv'
      have hv1 : v < 1 := lt_trans hv' hT1
      have hlt' : (X.past (e :: s) x, v).1 (Fin.last s.length) < (X.past (e :: s) x, v).2 := by
        show X.past (e :: s) x (Fin.last s.length) < v
        rw [past_last]
        exact hv
      exact (hUZ _ (memU x hx v hv hv1) hlt' _ (hX.ignore (e :: s) x) 0 1
        (by norm_num)).2
    have hcont : Continuous (fun v : Level => ((X.past (e :: s) x, v), X.test (e :: s) x)) :=
      (continuous_const.prodMk continuous_id).prodMk continuous_const
    have hfinal : Tendsto (fun v : Level => Z ((X.past (e :: s) x, v), X.test (e :: s) x))
        (𝓝[>] (X.mark s e x))
        (𝓝 (Z ((X.past (e :: s) x, X.mark s e x), X.test (e :: s) x))) := by
      refine Tendsto.comp
        (hZ.continuousWithinAt (Set.mk_mem_prod
          (memV x hx (X.mark s e x) le_rfl (lt_trans hT hT1)) (Set.mem_univ _))) ?_
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (hcont.tendsto (X.mark s e x)).mono_left nhdsWithin_le_nhds
      · exact hev.mono fun v hv =>
          Set.mk_mem_prod (memV x hx v hv.1.le (lt_trans hv.2 hT1)) (Set.mem_univ _)
    have hcongr : (fun v : Level => Z ((X.past (e :: s) x, v), X.test (e :: s) x)) =ᶠ[𝓝[>] (X.mark s e x)]
        (fun v : Level => SKSharp.jointSecond X.D X.ht.1 X.Q (X.test (e :: s) x) (none, false)
          (none, true) (SKSharp.jointPast (X.past (e :: s) x)) 0 1 v) :=
      hev.mono fun v hv => hZv v hv.1 hv.2
    have hT2 : Tendsto (X.interiorSlope s e x) (𝓝[>] (X.mark s e x))
        (𝓝 (Z ((X.past (e :: s) x, X.mark s e x), X.test (e :: s) x))) :=
      Tendsto.congr' hcongr hfinal
    exact ⟨hT, hT2.limUnder_eq, hT2⟩
  refine ⟨hF.congr (fun x hx => (hkey x hx).2.1), fun x hx => ⟨(hkey x hx).1, ?_⟩⟩
  rw [(hkey x hx).2.1]
  exact (hkey x hx).2.2

public theorem GrowthLimits : SKSharp.Low.GrowthLimitsStatement := by
  intro _ hW P X hX
  exact fun s hs e => growth_limits_at X hX hW s hs e

end SKSharp.Lower.Proofs
