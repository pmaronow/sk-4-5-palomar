module
public import KClockGateTests

@[expose] public section

open MeasureTheory Filter Set
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape

variable {X : Type}

theorem CompactTree.clockGate_error (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m C : ℝ} (hw : w.Bounded b m) (hC : 0 ≤ C)
    (hL : Measurable w.left) (hR : Measurable w.right) (a q : ClockLevel)
    (J : Set ClockLevel) (hJ : MeasurableSet J) (hq : q∈J) (h1 : (1:ClockLevel)∉J)
    (xs : List X) (T : CompactTree X) (hT : ∀ p ∈ T.forkNodes, p∈J → p=q)
    (gs : List (ClockGate X)) (f : CompactTree X → ℝ) (hf : TreeTestMeasurable (fun _ : Unit => f))
    (hBf : ∀ U, ‖f U‖ ≤ C) (B : ClockLevel → ℝ) (hB : Measurable B)
    (hRange : ∀ r, B r ∈ Icc (0:ℝ) 1) (hBq : B q=1) (hB0 : ∀ p∉J, B p=0) :
    ‖T.run w a xs (fun U => clockGateProduct (hardClockGate q) gs U * f U)-
      T.run w a xs (fun U => clockGateProduct B gs U * f U)‖ ≤
      compactRunSparseEnvelope (1+b+m) (2*C) xs.length T.size*w.free.real J := by
  have hm (G : ClockLevel → ℝ) (hG : Measurable G) :
      TreeTestMeasurable (fun (_ : Unit) U => clockGateProduct G gs U * f U) :=
    fun S => ((measurable_clockGateProduct hG gs S).comp measurable_snd).mul (hf S)
  have hb (G : ClockLevel → ℝ) (hG : ∀ r, G r ∈ Icc (0:ℝ) 1) (U : CompactTree X) :
      ‖clockGateProduct G gs U*f U‖ ≤ C := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_clockGateProduct_le_one hG gs U)).trans (hBf U)
  rw [← T.run_static_sub w hw hC hL hR a xs _ _ (hm _ (measurable_hardClockGate q)) (hm B hB)
    (hb _ (hardClockGate_range q)) (hb B hRange)]
  refine T.run_window_sparse_bound w hw (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hC) a J hJ xs _ (fun U => ?_)
    (fun U hU => ?_) T.size le_rfl
  · exact ((norm_sub_le _ _).trans (add_le_add (hb _ (hardClockGate_range q) U) (hb B hRange U))).trans_eq (by ring)
  · rw [clockGateProduct_eq_of_window q hq h1 hBq hB0 gs T U hT hU,sub_self]

variable {K : Type*} {l : Filter K} [l.IsCountablyGenerated]

theorem tendsto_freeMass_Ioo {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    (hν : ∀ r, ν {r}=0) (round : K → ClockLevel → ClockLevel)
    (hr : ∀ k, Measurable (round k)) (hrlim : ∀ r, Tendsto (fun k => round k r) l (𝓝 r))
    (a b : ClockLevel) :
    Tendsto (fun k => (ν.map (round k)).real (Ioo a b)) l (𝓝 (ν.real (Ioo a b))) := by
  have hi (μ : Measure ClockLevel) : (∫ _z in Ioo a b,(1:ℝ) ∂μ) = μ.real (Ioo a b) :=
    by rw [setIntegral_const,smul_eq_mul,mul_one]
  have he := tendsto_birthWindow hν round hr hrlim false
    (tendsto_const_nhds (x := a)) (tendsto_const_nhds (x := b))
    (fun _ _ => (1:ℝ)) (fun _ => (1:ℝ)) (fun _ => measurable_const) 1 zero_le_one
    (fun _ _ _ => norm_one.le) (.of_forall fun _ _ => tendsto_const_nhds)
  simpa only [birthWindow,Bool.false_eq_true,ite_false,hi] using he

set_option maxHeartbeats 1800000 in

theorem TreeTests.run_clockGate_converge (F : TreeTests l X) {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    (hν : ∀ r, ν {r}=0) (round : K → ClockLevel → ClockLevel)
    (hr : ∀ k, Measurable (round k)) (hrlim : ∀ r, Tendsto (fun k => round k r) l (𝓝 r))
    (s : ℝ) (a q : ClockLevel) (hq₀ : 0 < q) (hq₁ : q < 1)
    (xs : List X) (gs : List (ClockGate X)) (T : CompactTree X)
    {C : ℝ} (hC : 0 ≤ C) (hF : ∀ k U, ‖F.grid k U‖ ≤ C) (hFlim : ∀ U, ‖F.limit U‖ ≤ C)
    (hm : TreeTestMeasurable (fun _ : Unit => F.limit)) :
    Tendsto (fun k => T.run (.ofFree s (ν.map (round k))) a xs
      (fun U => clockGateProduct (hardClockGate q) gs U*F.grid k U)) l
      (𝓝 (T.run (.ofFree s ν) a xs (fun U => clockGateProduct (hardClockGate q) gs U*F.limit U))) := by
  let D := compactRunSparseEnvelope (1+(‖s‖+ν.real univ)+ν.real univ) (2*C) xs.length T.size
  have hD : 0 ≤ D := compactRunSparseEnvelope_nonneg
    (by linarith only [norm_nonneg s,measureReal_nonneg (μ:=ν) (s:=univ)]) (by positivity) _ _
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let τ := δ/(3*(D+1))
  have hτ : 0 < τ := div_pos hδ (by positivity)
  obtain ⟨v,w,hqJ,h1J,hTJ,hνJ⟩ := exists_small_clockGate_window hq₀ hq₁ (hν q) T hτ
  let J := Ioo v w
  let ε := min ((q:ℝ)-v) ((w:ℝ)-q)
  let B := clockGateBump q ε
  have hε : 0 < ε := lt_min (sub_pos.mpr hqJ.1) (sub_pos.mpr hqJ.2)
  have hB := continuous_clockGateBump q ε
  have hBr := clockGateBump_range q hε
  have hB0 (p : ClockLevel) (hp : p∉J) : B p=0 := by
    apply clockGateBump_zero q hε p
    by_cases h : p≤v
    · have h' : (p:ℝ) ≤ q := h.trans hqJ.1.le
      rw [abs_of_nonpos (sub_nonpos.mpr h')]
      exact (min_le_left _ _).trans (by linarith only [show (p:ℝ) ≤ v from h])
    · have h' : w≤p := le_of_not_gt fun hlt => hp ⟨lt_of_not_ge h,hlt⟩
      rw [abs_of_nonneg (sub_nonneg.mpr (show (q:ℝ) ≤ p from hqJ.2.le.trans h'))]
      exact (min_le_right _ _).trans (sub_le_sub_right (show (w:ℝ) ≤ p from h') _)
  have hqF : clockTendsto l (shapeOf T).1 (fun _ => (shapeOf T).2) (shapeOf T).2 :=
    (clockTendsto_iff _ _ _).mpr tendsto_const_nhds
  let G := F.withClockGates B hB hBr gs
  have hg' := G.run_converge hν round hr hrlim s a xs (shapeOf T).1 hqF
  have hg : Tendsto (fun k => T.run (.ofFree s (ν.map (round k))) a xs
        (fun U => clockGateProduct B gs U*F.grid k U)) l
      (𝓝 (T.run (.ofFree s ν) a xs (fun U => clockGateProduct B gs U*F.limit U))) := by
    simpa only [G,TreeTests.withClockGates,realize_shapeOf] using hg'
  have hPrice (c : ℝ) (hc : c < τ) : D*c < δ/3 := by
    by_cases hc₀ : 0 ≤ c
    · have he : (D+1)*c < δ/3 := by
        have h := (lt_div_iff₀ (show 0 < 3*(D+1) by positivity)).mp hc
        linarith only [h]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hc₀).trans_lt he
    · exact ((mul_nonpos_of_nonneg_of_nonpos hD (le_of_not_ge hc₀)).trans_lt (by positivity))
  let _ : IsFiniteMeasure (CompactWeights.ofFree s ν).free := inferInstanceAs (IsFiniteMeasure ν)
  have hlimit := T.clockGate_error (.ofFree s ν) (CompactWeights.ofFree_bounded s ν) hC
    (CompactWeights.ofFree_left_measurable s ν) (CompactWeights.ofFree_right_measurable s ν)
    a q J measurableSet_Ioo hqJ h1J xs hTJ gs F.limit hm hFlim B hB.measurable hBr
    (clockGateBump_center q ε) hB0
  have hlPrice : ‖T.run (.ofFree s ν) a xs (fun U => clockGateProduct B gs U * F.limit U) -
      T.run (.ofFree s ν) a xs (fun U => clockGateProduct (hardClockGate q) gs U * F.limit U)‖ < δ/3 := by
    rw [norm_sub_rev]
    exact hlimit.trans_lt (hPrice _ hνJ)
  filter_upwards [(Metric.tendsto_nhds.mp hg) (δ/3) (by positivity),
    (tendsto_freeMass_Ioo hν round hr hrlim v w).eventually_lt_const hνJ] with k hk hkν
  let νk := ν.map (round k)
  let _ : IsFiniteMeasure νk := Measure.isFiniteMeasure_map ν (round k)
  have hUniv : νk.real univ = ν.real univ := by
    unfold νk
    rw [map_measureReal_apply (hr k) MeasurableSet.univ,preimage_univ]
  have hmk : TreeTestMeasurable (fun (_ : Unit) => F.grid k) :=
    fun S => (F.measurable k S).comp measurable_snd
  let _ : IsFiniteMeasure (CompactWeights.ofFree s νk).free := inferInstanceAs (IsFiniteMeasure νk)
  have hkPrice := T.clockGate_error (.ofFree s νk) (CompactWeights.ofFree_bounded s νk) hC
    (CompactWeights.ofFree_left_measurable s νk) (CompactWeights.ofFree_right_measurable s νk)
    a q J measurableSet_Ioo hqJ h1J xs hTJ gs (F.grid k) hmk (hF k) B hB.measurable hBr
    (clockGateBump_center q ε) hB0
  have hkPrice' : ‖T.run (.ofFree s νk) a xs (fun U => clockGateProduct (hardClockGate q) gs U*F.grid k U) -
      T.run (.ofFree s νk) a xs (fun U => clockGateProduct B gs U*F.grid k U)‖ < δ/3 :=
    (by simpa only [D,hUniv,CompactWeights.ofFree] using hkPrice : _ ≤ D*νk.real J).trans_lt (hPrice _ hkν)
  rw [dist_eq_norm] at hk ⊢
  have h := norm_sub_le_norm_sub_add_norm_sub
    (T.run (.ofFree s νk) a xs (fun U => clockGateProduct (hardClockGate q) gs U*F.grid k U))
    (T.run (.ofFree s νk) a xs (fun U => clockGateProduct B gs U*F.grid k U))
    (T.run (.ofFree s ν) a xs (fun U => clockGateProduct (hardClockGate q) gs U*F.limit U))
  have h' := norm_sub_le_norm_sub_add_norm_sub
    (T.run (.ofFree s νk) a xs (fun U => clockGateProduct B gs U*F.grid k U))
    (T.run (.ofFree s ν) a xs (fun U => clockGateProduct B gs U*F.limit U))
    (T.run (.ofFree s ν) a xs (fun U => clockGateProduct (hardClockGate q) gs U*F.limit U))
  linarith only [h,h',hkPrice',hk,hlPrice]

end
end SKSharp.Heat
