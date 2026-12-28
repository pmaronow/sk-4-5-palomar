module
public import SX.Errors.Statements.Trace

public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section

open Heat Heat.CompactShape Heat.Spine Heat.Sites Heat.Placement Heat.MarkedNames Thermal

theorem errTraceSplit_of_parts (hComb : SlotsCombLabelsStatement)
    (hJoint : SlotsJointNamesStatement) (hOrder : ErrTraceOrderStatement)
    (hNames : ErrTraceNamesStatement) : ErrTraceSplitStatement := by
  intro D ht j x hx G hG H
  let S := comb (jointPast x.1)
  let P := four (errTraceFour j)
  let F (l : Assignment (Configuration D.N) (errTraceSide j))
      (r : Assignment (Configuration D.N) (errTraceActive j)) :=
    G (errTraceFill D l) * H (errTraceGroup D r)
  have hO := hOrder D j x hx
  obtain ⟨hN,hE,hA⟩ := hNames j x (hComb _ (jointPast x.1)).1
    (hJoint j x.1 1 (fun i => (x.1 i).property.2)).1
  have hSplit := S.trialFork_namedEval_separate D ht x.2 P _ _ F hO hN hE hA
  have hEndpoint : errTraceEndpoint D ht x G H =
      (S.plug (.fork x.2 P)).namedEval (trialCompleted D ht) D.profile.val D.s
        (fun w => F (fun a => w a) (fun a => w a)) := by
    unfold errTraceEndpoint namedTrialEndpoint endpointValue
    dsimp only
    rw [mapClocks_id, CompactShape.clip_eq _ _ _ hO]
    rfl
  rw [hEndpoint,hSplit]
  apply integral_congr_ae
  filter_upwards [] with ω
  have hSide (l : SideOutcome D.N S) :
      G (errTraceFill D (readNames (errTraceSide j) (.fork S.sideShape) l)) =
      G (fun o => readSideName D S l (.inl o)) := by
    apply hG
    rintro ⟨u,b⟩ ha hb
    cases u with
    | none => cases b <;> contradiction
    | some => rfl
  unfold F
  simp_rw [integral_const_mul, integral_mul_const, hSide]
  rfl

theorem errTraceKernel_of_parts (hSplit : ErrTraceSplitStatement) (hMeas : ErrTraceMeasureStatement)
    (hDraw : ErrTraceDrawStatement) : ErrTraceKernelStatement := by
  intro D ht j x hx G hG H
  obtain ⟨hm,hi⟩ := hMeas D j x G H
  have he := (EventuallyEq.refl _ (jointSideAverage D x G)).mul
    (hDraw D ht j x.2 H)
  exact ⟨hi.congr he, (hSplit D ht j x hx G hG H).trans
    ((integralCompletion (physicalLaw D) hm).symm.trans (integral_congr_ae he))⟩

theorem errTraceMoments_of_variance (hVariance : ErrTraceVarianceStatement) :
    ErrTraceMomentsStatement := by
  intro D ht hN p
  constructor
  · filter_upwards [pathPairRead_centered D ht p] with ω hω
    unfold errTraceDrawRead errTraceXY
    dsimp only
    rw [integral_prod_mul, ← sq]
    exact congrArg (fun z : ℝ => z^2) hω
  · filter_upwards [Energy.drawCentered_mean_zero D ht p, Energy.drawThermal_eq D hN ht p]
      with ω hm hω
    exact (hVariance _ ((Path.draw D p ω).prod (Path.draw D p ω))
      (fun z => overlap D.N z.1 z.2) (selfOverlap D p ω) hm).trans hω

theorem errTraceReadout_of_parts (hKernel : ErrTraceKernelStatement)
    (hMoments : ErrTraceMomentsStatement) : ErrTraceReadoutStatement := by
  intro D ht hN j x hx G hG
  obtain ⟨hP,hT⟩ := hMoments D ht hN x.2
  have hAbs : IgnoresMovingPair (D := D) (fun z => |G z|) (none,false) (none,true) :=
    fun z z' h => congrArg abs (hG z z' h)
  constructor
  · refine Eq.symm ((hKernel D ht j x hx G hG (errTraceXY D x.2)).2.trans ?_)
    exact integral_congr_ae ((EventuallyEq.refl _ (jointSideAverage D x G)).mul hP)
  · refine Eq.symm ((hKernel D ht j x hx _ hAbs (errTraceDiff D)).2.trans ?_)
    exact integral_congr_ae ((EventuallyEq.refl _ (jointSideAverage D x (fun z => |G z|))).mul hT)

theorem errTraceEndpoint_of_shape (hShape : ErrTraceShapeStatement) :
    ErrTraceEndpointStatement := by
  intro D ht j G H hH
  obtain ⟨s,q,hq,he⟩ := hShape j
  unfold errTraceEndpoint
  simp_rw [he]
  apply namedTrialEndpoint_continuous D ht _ s q hq
  intro z
  unfold errTracePayoff
  exact continuous_const.mul ((hH _).comp continuous_snd)

theorem errTraceCurvature : ErrTraceCurvatureStatement := by
  intro D hβ hN hc hm
  have hCDF : ContinuousOn (Paper.parisiCDF (imageProfile D)) (Icc (0 : ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.mpr hm.2.2.2.2.1
  have hK : Continuous (rightCurvature D) :=
    ((actualCurvatureRightCurvatureTrace_of_deps actualCurvatureCurvatureInterval
      D.β hβ (scalarSpeed D) (speedBounds D hN) (imageProfile D)).2 hCDF).1
  have hφ := (CompactRow.trialVarianceClock_properties D hc).1
  exact ⟨hK.comp hφ, hm.2.2.2.1.add (continuous_subtype_val.comp hφ)⟩

theorem errTraceContinuous_of_parts (hReadout : ErrTraceReadoutStatement)
    (hEndpoint : ErrTraceEndpointStatement) (hCurve : ErrTraceCurvatureStatement) :
    ErrTraceContinuousStatement := by
  intro D ht hβ hN hc hm j G hG
  have hg : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hXY : ∀ z, Continuous (fun p => errTraceXY D p z) :=
    fun _ => (continuous_const.sub hg).mul (continuous_const.sub hg)
  have hP := hEndpoint D ht j G (errTraceXY D) hXY
  have hT := hEndpoint D ht j (fun z => |G z|) (fun _ => errTraceDiff D) (fun _ => continuous_const)
  have hK := (hCurve D hβ hN hc hm).1
  have hEq := fun x hx => hReadout D ht hN j x hx G hG
  have hPred : ContinuousOn (fun x => errPredictor D x G) (jointDomain D j (· ≤ ·)) :=
    hP.continuousOn.congr (fun x hx => (hEq x hx).1)
  exact ⟨(continuous_const.mul (hK.comp continuous_snd)).continuousOn.mul hPred,
    hT.continuousOn.congr (fun x hx => (hEq x hx).2)⟩

theorem errTraceClosure : ErrTraceClosureStatement := by
  intro X _ U V hUV hDense f g hf hg h x hx
  have : NeBot (𝓝[U] x) := mem_closure_iff_nhdsWithin_neBot.mp (hDense hx)
  exact le_of_tendsto_of_tendsto ((hf x hx).mono hUV) ((hg x hx).mono hUV)
    (eventually_mem_nhdsWithin.mono fun y hy => h y hy)

theorem errTraceTest_of_parts (hCont : ErrTraceContinuousStatement)
    (hClosed : ErrTraceClosureStatement) : ErrTraceTestStatement := by
  intro D ht hβ hN hc hm j G hG U V hDense R L hR hL h
  obtain ⟨hMain,hThermal⟩ := hCont D ht.1 hβ hN hc hm j G hG
  have hUV : U ⊆ V := fun _ hx => ⟨hx.1.imp (fun hlt => le_of_lt hlt), hx.2⟩
  exact hClosed _ U V hUV hDense _ _ (hR.sub hMain).abs
    ((hL.comp continuous_snd).continuousOn.mul hThermal) h

theorem errTrace_of_parts (hComb : SlotsCombLabelsStatement) (hJoint : SlotsJointNamesStatement)
    (hOrder : ErrTraceOrderStatement) (hNames : ErrTraceNamesStatement)
    (hShape : ErrTraceShapeStatement) (hMeas : ErrTraceMeasureStatement)
    (hDraw : ErrTraceDrawStatement) (hVariance : ErrTraceVarianceStatement) :
    ErrTraceTestStatement :=
  errTraceTest_of_parts
    (errTraceContinuous_of_parts
      (errTraceReadout_of_parts
        (errTraceKernel_of_parts (errTraceSplit_of_parts hComb hJoint hOrder hNames) hMeas hDraw)
        (errTraceMoments_of_variance hVariance))
      (errTraceEndpoint_of_shape hShape) errTraceCurvature)
    errTraceClosure

end
end SKSharp
