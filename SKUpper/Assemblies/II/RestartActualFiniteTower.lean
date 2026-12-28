module
public import SKUpper.Assemblies.II.RestartActualGridProbability
public import SKUpper.Assemblies.II.RestartNativeFreshConditional
public import SKUpper.Assemblies.II.RestartJointNativeState

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper
open scoped ENNReal NNReal Topology

namespace SKUpper

set_option maxHeartbeats 1200000

theorem actual_dyadic_restart_tower {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ) (a q r : Level) (haq : a ≤ q) (hqr : q ≤ r)
    (hX : X.IsCompatible a)
    (hInd : Indep (MeasurableSpace.comap (fun ω t => X.innovation a t ω) inferInstance)
      X.entry (X.law : Measure Ω))
    (f : Ω × Field D.N → ℝ)
    (hf : @Measurable _ _ (X.entry.prod inferInstance) inferInstance f)
    (K : ℝ) (hK : ∀ z, ‖f z‖ ≤ K)
    {A : Set Ω} (hA : MeasurableSet[restartRawPast X a q] A) :
    let G := pinRoundedTrial D restartPureDyadicMesh j
    let d := vectorMeasureDriftData G.profile.val G.β (oldTime G) (oldTimeBound G)
    let c := Real.sqrt ((1-oldTime D) * D.β^2)
    let Xq (ω : Ω) := restartFiberField (D := D) X j a q (ω, X.stoppedWiener a ω)
    let Xr (ω : Ω) := restartFiberField (D := D) X j a r (ω, X.stoppedWiener a ω)
    (∫ ω in A, (∫ V, f (ω, jointRestartNoiseState d c q
        (((X.restartEnteringState a ω).1, Xq ω),V) ((r : ℝ) - (q : ℝ))) ∂vectorWienerMeasure D.N)
          ∂(X.law : Measure Ω)) = ∫ ω in A, f (ω, Xr ω) ∂(X.law : Measure Ω) := by
  intro G d c Xq Xr
  let W := VectorWienerPath D.N
  let mW : MeasurableSpace W := inferInstance
  let mS := X.entry.prod mW
  let S := Ω × W
  let P := vectorDisorderBrownianMeasure D.N
  let u (z : S) (V : W) := jointRestartNoiseState d c q
    (((X.restartEnteringState a z.1).1, restartFiberField (D := D) X j a q z),V)
    ((r : ℝ) - (q : ℝ))
  let g (z : S) := ∫ V, f (z.1, u z V) ∂vectorWienerMeasure D.N
  let k (z : S) := f (z.1, restartFiberField (D := D) X j a r z)
  have he : Measurable[mS, X.entry] (fun z : S => z.1) := @measurable_fst Ω W X.entry mW
  have hV : Measurable[mS] (fun z : S => z.2) := @measurable_snd Ω W X.entry mW
  have hd := (measurable_restartEnteringState X a hX).comp he
  have hm (t : Level) : Measurable[mS] (restartFiberField (D := D) X j a t) :=
    (measurable_uncurry_vectorNoiseRestartStatePath d (Real.sqrt (fieldSpeed G.β G.ρ)) a).comp
      (measurable_const.prodMk (hd.prodMk hV))
  have hk : Measurable[mS] k := hf.comp (he.prodMk (hm r))
  have hg : Measurable[mS] g := by
    let : MeasurableSpace S := mS
    let f₀ (z : S × W) : ℝ × VectorNoiseInitialData D.N :=
      (((r : ℝ) - (q : ℝ)),
        (((X.restartEnteringState a z.1.1).1, restartFiberField (D := D) X j a q z.1), z.2))
    have hf₀ : Measurable f₀ := measurable_const.prodMk
      (((hd.fst.prodMk (hm q)).comp measurable_fst).prodMk measurable_snd)
    have hu₀ : Measurable ((fun y : ℝ × VectorNoiseInitialData D.N =>
        vectorNoiseRestartStatePath d c q y.2 y.1) ∘ f₀) :=
      (measurable_uncurry_vectorNoiseRestartStatePath d c q).comp hf₀
    have heq : (fun z : S × W => u z.1 z.2) = (fun y : ℝ × VectorNoiseInitialData D.N =>
        vectorNoiseRestartStatePath d c q y.2 y.1) ∘ f₀ := by
      funext z
      refine jointRestartNoiseState_eq d c q _ _ ⟨sub_nonneg.mpr hqr, ?_⟩
      rw [vectorRestartHorizon, Real.coe_toNNReal _ (sub_nonneg.mpr q.property.2)]
      exact sub_le_sub_right r.property.2 _
    have hu : Measurable (fun z : S × W => u z.1 z.2) := heq.symm ▸ hu₀
    exact ((hf.comp ((he.comp measurable_fst).prodMk hu)).stronglyMeasurable.integral_prod_right').measurable
  have hKb (z : S) : ‖g z‖ ≤ K := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := vectorWienerMeasure D.N)
        (.of_forall fun V => hK (z.1,u z V))
  refine setIntegral_actual_rawPast_eq_of_native_fiber X a q haq hX hInd g k hg hk hKb
    (fun z => hK _) (fun z B hB => ?_) hA
  let μ := Paper.parisiGridMeasure D.profile.val (vectorDyadicIndex j)
  let p := (X.restartEnteringState a z).1
  let x := (X.restartEnteringState a z).2
  let X₀ := vectorRestartState μ D.β (oldTime D) (oldTimeBound D) a p x
  let τ (t : Level) := ((t : ℝ) - (a : ℝ)).toNNReal
  let U := ((r : ℝ) - (q : ℝ)).toNNReal
  let v (w : VectorDisorderBrownianSample D.N) :=
    stopRestartWienerPath (elapsedWienerHorizon a) (vectorCanonicalBrownianPath w.2)
  have hfz : Measurable (fun y : Field D.N => f (z,y)) :=
    hf.comp (@measurable_prodMk_left Ω _ X.entry inferInstance z)
  have hState (t : Level) (hat : a ≤ t) (w : VectorDisorderBrownianSample D.N) :
      restartFiberField (D := D) X j a t (z,v w) = X₀ (τ t) w := by
    have hτ : (τ t : ℝ) = (t : ℝ) - (a : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr hat)
    have hτa : τ t ≤ vectorRestartHorizon a := Real.toNNReal_le_toNNReal (sub_le_sub_right t.property.2 _)
    unfold restartFiberField
    rw [← hτ]
    exact pureDyadicRestartState_agrees_with_native D j a p x w (τ t) hτa
  have hGc (w : VectorDisorderBrownianSample D.N) :
      g (z,v w) = ∫ z', f (z, vectorRestartState μ D.β (oldTime D) (oldTimeBound D)
        q p (X₀ (τ q) w) U z') ∂P := by
    have hU : (U : ℝ) = (r : ℝ) - (q : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr hqr)
    have hUr : U ≤ vectorRestartHorizon q := Real.toNNReal_le_toNNReal (sub_le_sub_right r.property.2 _)
    unfold g u
    simp only
    rw [hState q haq, ← hU]
    refine (integral_congr_ae (.of_forall fun V => ?_)).trans
      (integral_vectorNoiseRestartStatePath_eq_fresh d c q p (X₀ (τ q) w) U hUr
        (fun y => f (z,y)) hfz)
    exact congrArg (fun y => f (z,y))
      (jointRestartNoiseState_eq d c q _ U ⟨U.coe_nonneg, hUr⟩)
  have hMarkov := condExp_vectorRestartState_later μ D.β (oldTime D) (oldTimeBound D)
    p x haq hqr hfz K (fun y => hK _)
  dsimp only at hMarkov
  have hfi : Integrable (fun w => f (z,X₀ (τ r) w)) P :=
    (integrable_const K).mono' (hfz.comp
      (((stronglyAdapted_vectorRestartState μ D.β (oldTime D) (oldTimeBound D) a p x (τ r)).mono
        ((vectorBrownianFiltration D.N).le _)).measurable)).aestronglyMeasurable (.of_forall fun _ => hK _)
  change (∫ w in B, g (z,v w) ∂P) =
    ∫ w in B, f (z,restartFiberField (D := D) X j a r (z,v w)) ∂P
  simp_rw [hGc, hState r (haq.trans hqr)]
  refine (integral_congr_ae (ae_restrict_of_ae hMarkov.symm)).trans ?_
  exact setIntegral_condExp ((vectorBrownianFiltration D.N).le _) hfi hB

end SKUpper
