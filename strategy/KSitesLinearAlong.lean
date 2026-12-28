module
public import WeakClock
public import KSitesLinearLimit
public import KGridMovingContinuity

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat

open CompactShape SKSharp.Scalar

noncomputable section

variable {X E : Type} [MeasurableSpace E]

theorem measurable_movingClockGateFactor (q : E → ClockLevel) (hq : Measurable q)
    (g : ClockGate X) (U : CompactShape X) :
    Measurable (fun p : E×clocks U => clockGateFactor (hardClockGate (q p.1)) g (CompactShape.realize U p.2)) := by
  let _ : BorelSpace (clocks U) := clockBorel U
  have hs := (continuous_sharedLevel g.1 g.2.1 U).measurable.comp
    (measurable_snd : Measurable (fun p : E×clocks U => p.2))
  have he : MeasurableSet {p : E×clocks U |
      (CompactShape.realize U p.2).sharedLevel g.1 g.2.1=q p.1} :=
    measurableSet_eq_fun hs (hq.comp measurable_fst)
  unfold clockGateFactor
  simp only [shareLeaf_realize]
  by_cases h : coincide g.1 g.2.1 U
  · simp [h]
  · simp only [h,ite_false,hardClockGate]
    have hb : Measurable (fun p : E×clocks U =>
        if (CompactShape.realize U p.2).sharedLevel g.1 g.2.1=q p.1 then (1:ℝ) else 0) :=
      measurable_const.ite he measurable_const
    cases hg : g.2.2
    · simp only [Bool.false_eq_true,ite_false]
      convert (measurable_const (a := (1:ℝ))).sub hb using 1
    · simpa only [hg,ite_true] using hb

theorem TreeTestMeasurable.movingClockGates {f : E → CompactTree X → ℝ}
    (hf : TreeTestMeasurable f) (q : E → ClockLevel) (hq : Measurable q) (gs : List (ClockGate X)) :
    TreeTestMeasurable (fun e U => clockGateProduct (hardClockGate (q e)) gs U*f e U) := by
  intro S
  have hg : Measurable (fun p : E×clocks S => clockGateProduct (hardClockGate (q p.1)) gs
      (CompactShape.realize S p.2)) := by
    induction gs with
    | nil => simp [clockGateProduct]
    | cons g gs ih =>
      simp only [clockGateProduct,List.map_cons,List.prod_cons]
      convert (measurable_movingClockGateFactor q hq g S).mul ih using 1
      rfl
  exact hg.mul (hf S)

theorem TreeTestMeasurable.eval_retimeWindow {f : ℝ → CompactTree X → ℝ} (hf : TreeTestMeasurable f)
    (q : ClockLevel) (T : CompactTree X) : Measurable (fun r => f r (retimeWindow q r T)) := by
  let U := (shapeOf T).1
  let p := (shapeOf T).2
  let _ : BorelSpace (clocks U) := clockBorel U
  let g (r : ℝ) := Function.update id q (kernelLevel r)
  have hg := continuous_mapClocks_at_fixed g (continuous_windowClock_at q) U p
  have h := (hf U).comp (measurable_id.prodMk hg.measurable)
  simpa only [Function.comp_def,id_eq,realize_mapClocks_retime,U,p,realize_shapeOf,g,retimeWindow] using h

namespace Sites

open MarkedNames

variable {O : Type} [Fintype O]

def scalarLinearAlong (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (S : Spine (Name O)) (r : ℝ) : ℝ :=
  scalarLinearFull D clock ht G a b i μ (S.pairChart (.inl a) (.inl b) (kernelLevel r)) -
    scalarLinearTieValue D clock ht G i μ S (kernelLevel r)

def scalarDerivativeAlong (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i j : ℕ) (μ : Paper.ParisiMeasure)
    (S : Spine (Name O)) (r : ℝ) : ℝ :=
  scalarLinearDerivative D clock ht G a b i j μ (S.pairChart (.inl a) (.inl b) (kernelLevel r)) (kernelLevel r)

theorem scalarLinearTest_ready (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure) :
    Deletion.Ready (scalarLinearTest D clock ht G a b i μ) where
  stable T U e := by
    have hβ : siteScalarBeta D≠0 := (Real.sqrt_pos.mpr clock.2.2.1).ne'
    have h (k : Name O → Bool) : scalarSelected (siteScalarBeta D) μ k T =
        scalarSelected (siteScalarBeta D) μ k U :=
      maskedScalarTree_rearranged (siteScalarBeta D) hβ μ 0 k e 0
    simp only [scalarLinearTest,(scalarClockResponse_ready D clock ht G i).stable e,scalarCovariance,h]
  meas S := by
    let _ : BorelSpace (clocks S) := clockBorel S
    exact ((continuous_scalarLinearTest_shape D clock ht G a b i S).comp
      (continuous_const.prodMk continuous_snd)).measurable
  bound _ := by
    obtain ⟨C,hC,hB⟩ := scalarLinearTest_uniform D clock ht G a b i
    exact ⟨C,hC,fun U _ => hB μ U⟩

omit [Fintype O] in
theorem continuous_scalarLinearTieValue_chart (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (μ : Paper.ParisiMeasure)
    (S : Spine (Name O)) {J : Set ClockLevel} {q : ClockLevel} (hS : S.avoidsWindow J) (hq : q∈J) :
    Continuous (fun r => scalarLinearTieValue D clock ht G i μ S (kernelLevel r)) := by
  have hβ : siteScalarBeta D≠0 := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  let x : Name O := mark i false
  let y : Name O := mark i true
  have h := continuous_retimeWindow_test (scalarClockResponse D clock ht G i)
    (scalarClockResponse_continuous_shape D clock ht G i) q (S.pairChart x y q)
  have hH : Continuous (fun r => scalarClockResponse D clock ht G i (S.pairChart x y (kernelLevel r))) := by
    simpa only [S.retimeWindow_pairChart x y J q hS hq] using h
  have hΓ := (continuous_scalarGammaPrime_parameter (siteScalarBeta D) hβ).comp
    ((continuous_const (y := μ)).prodMk (continuous_projIcc : Continuous kernelLevel))
  exact hH.mul ((continuous_const.mul hΓ).div_const _)

omit [Fintype O] in
theorem measurable_scalarDerivativeAlong (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i j : ℕ) (μ : Paper.ParisiMeasure)
    (S : Spine (Name O)) {J : Set ClockLevel} {q : ClockLevel} (hS : S.avoidsWindow J) (hq : q∈J) :
    Measurable (scalarDerivativeAlong D clock ht G a b i j μ S) := by
  let f := scalarLinearDerivativeTest D clock ht G a b i j μ
  let gs : List (ClockGate (Name O)) :=
    [(mark i false,mark i true,false),(mark j false,mark j true,true)]
  let xs := marks (O := O) i ++ marks j
  let w := nativeScalarWeights μ D.s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ D.s))
  have hf : TreeTestMeasurable (fun _ : ℝ => f) := by
    intro U
    let _ : BorelSpace (clocks U) := clockBorel U
    exact ((continuous_scalarLinearDerivativeTest_shape D clock ht G a b i j U).comp
      (continuous_const.prodMk continuous_snd)).measurable
  have hm := (hf.movingClockGates kernelLevel (continuous_projIcc : Continuous kernelLevel).measurable gs).run_each w
    (nativeScalarWeights_left_measurable μ D.s) (nativeScalarWeights_right_measurable μ D.s) 0 xs
  have h := hm.eval_retimeWindow q (S.pairChart (.inl a) (.inl b) q)
  simp only [S.retimeWindow_pairChart (.inl a) (.inl b) J q hS hq] at h
  exact measurable_const.mul h

theorem scalarDerivativeAlong_uniform (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i j : ℕ)
    (S : Spine (Name O)) {J : Set ClockLevel} {q : ClockLevel} (hS : S.avoidsWindow J) (hq : q∈J) :
    ∃ C≥0, ∀ μ r, ‖scalarDerivativeAlong D clock ht G a b i j μ S r‖≤C := by
  obtain ⟨C,hC,hCbd⟩ := scalarLinearDerivativeTest_uniform D clock ht G a b i j
  let T := S.pairChart (.inl a) (.inl b)
  let xs := marks (O := O) i ++ marks j
  let gs : List (ClockGate (Name O)) :=
    [(mark i false,mark i true,false),(mark j false,mark j true,true)]
  let d := siteScalarBeta D^2/2
  let B := compactRunEnvelope 3 C xs.length (T q).size
  have hB : 0≤B := compactRunEnvelope_nonneg (by norm_num) hC _ _
  refine ⟨‖d‖*B,mul_nonneg (norm_nonneg _) hB,fun μ r => ?_⟩
  let w := nativeScalarWeights μ D.s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ D.s))
  let h (U : CompactTree (Name O)) :=
    clockGateProduct (hardClockGate (kernelLevel r)) gs U*scalarLinearDerivativeTest D clock ht G a b i j μ U
  have hh (U : CompactTree (Name O)) : ‖h U‖≤C := by
    change ‖clockGateProduct (hardClockGate (kernelLevel r)) gs U*scalarLinearDerivativeTest D clock ht G a b i j μ U‖≤C
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_clockGateProduct_le_one (hardClockGate_range _) _ _)).trans
      (hCbd _ _)
  have hs : D.s∈Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hSize : (T (kernelLevel r)).size ≤ (T q).size := by
    dsimp only [T]
    rw [← S.retimeWindow_pairChart (.inl a) (.inl b) J q hS hq r,retimeWindow,CompactTree.retimeClocks_size]
  have hb := (T (kernelLevel r)).run_bound w (nativeScalarWeights_bounded μ D.s hs) hC 0 xs h hh (T q).size hSize
  change ‖d*(T (kernelLevel r)).run w 0 xs h‖≤‖d‖*B
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [B,show (1:ℝ)+1+1=3 by norm_num] using hb) (norm_nonneg _)

end Sites
end
end SKSharp.Heat
