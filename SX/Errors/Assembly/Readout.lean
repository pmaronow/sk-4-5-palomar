module
public import SX.Errors.Statements.Readout
public import SX.Errors.Assembly.Current
public import SX.Errors.Assembly.Trace

public section
open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.Sites Heat.MarkedNames Heat.CompactRow Cavity Scalar

theorem errPath_of_integrable (h : ErrPathIntegrableStatement) : ErrPathStatement := by
  intro r f
  have hN : 2 ≤ r.D.N := by rw [r.hN]; have := r.hm; omega
  have hi : r.I = errPredictor r.D r.x r.G :=
    twicePrefixPredictor_path r.D r.ht.1 r.p r.S f.hSide r.G
  have hv : r.V = r.thermal := by
    unfold ErrRow.V
    rw [twicePrefixThermal_path _ _ _ _ f.hSide]
    exact integral_congr_ae ((Filter.EventuallyEq.refl _
      (jointSideAverage r.D r.x (fun z => |r.G z|))).mul (Energy.drawThermal_eq r.D hN r.ht.1 r.p))
  exact ⟨h r,hi,hv,(twicePrefixThermal_nonneg _ _ _ _ _).trans_eq hv⟩

theorem errScalarRun : ErrScalarRunStatement := by
  intro r f i l hil
  have hN : 2 ≤ r.D.N := by rw [r.hN]; have := r.hm; omega
  have hφ := trialVarianceClock_properties r.D r.hc
  have hp : varianceMap r.D r.p < 1 := (hφ.2.1 f.hp.2).trans_eq hφ.2.2.2
  have he : r.k = Scalar.curvature (scalarSpeed r.D) (imageProfile r.D) (varianceMap r.D r.p) :=
    ((actualCurvatureRightCurvatureTrace_of_deps actualCurvatureCurvatureInterval
      r.D.β r.beta (scalarSpeed r.D) (speedBounds r.D hN) (imageProfile r.D)).1 _ hp).2
  rw [he]
  exact twiceScalarRun_actual_curvature r.D r.hm r.hN r.ht r.hc r.mass r.p f.hp.1 f.hp.2
    f.atom r.S f.hClock r.a r.b (by simp [ErrRow.a,ErrRow.b]) i l hil f.ho f.names

theorem errOnePair_of_parts (p : ErrPathStatement) (s : ErrScalarRunStatement)
    (g : ErrGateStatement) (a : ErrPrefactorStatement) : ErrOnePairStatement := by
  intro r f i l hil
  obtain ⟨_,hi,hv,hv'⟩ := p r f
  have h := g r f i l hil
  rw [s r f i l hil, hi, hv] at h
  have hc : 0 ≤ errCurrentCap r.D.β := by
    unfold errCurrentCap errOddCap Thermal.scalarFieldSquareConstant
    positivity
  have hα : r.Q.alpha = incidentVariance r.D := ofTrial_alpha r.D r.hm r.hN r.ht r.hc
  have H := a r.D.β r.Q.alpha (scalarSpeed r.D) _ _ _ _ _ _
    r.beta r.Q.alpha_pos.le (alpha_le r.Q) r.hc.2.2.1 hc f.weights.gain.1 hv' h
  unfold ErrRow.prediction errMain blend
  rw [← hα]
  exact H

theorem errRowPrice_of_parts (frame : ErrFrameStatement) (path : ErrPathStatement)
    (one : ErrOnePairStatement) (pool : ErrPoolStatement) : ErrRowPriceStatement := by
  intro r
  have f := frame r
  have h := path r f
  exact ⟨h.1,h.2.2.2,f.weights.gain,fun P hP => pool P hP r.response _ _ _ (one r f)⟩

theorem errBoth_of_row (h : ErrRowPriceStatement) : ErrBothPricesStatement := by
  intro β _
  have hc : 0 ≤ errCurrentCost β := by
    unfold errCurrentCost errCurrentCap errOddCap Thermal.scalarFieldSquareConstant
    positivity
  refine ⟨⌈2*errCurrentCost β⌉₊, ?_⟩
  intro r hb pool hp B
  obtain ⟨_,ht,hg,hp'⟩ := h r
  have u := hp' pool hp
  rw [hb] at u
  have hB : 2*errCurrentCost β ≤ B :=
    (Sides.Small.fixed r.j (show 0 ≤ 2*errCurrentCost β by positivity)).2
  constructor
  · rw [mul_one]
    exact u.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hg.2 hc).trans
      (by rwa [mul_comm])) ht)
  · exact u.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hc,hB] : errCurrentCost β ≤ B) hg.1) ht)

theorem errAllParity_of_both (h : ErrBothPricesStatement) : ErrAllParityStatement := by
  intro β hβ
  obtain ⟨C,H⟩ := h β hβ
  refine ⟨C,?_⟩
  intro D m hm hN hb ht hc hmass j _ pool hp x hx G hG
  exact (H ⟨D,by rwa [hb],m,hm,hN,ht,hc,hmass,j,x,hx,G,hG⟩ hb pool hp).2

theorem errTwoCurrent_of_both (h : ErrBothPricesStatement) : TwoCurrentStatement := by
  intro β hβ
  obtain ⟨C,H⟩ := h β hβ
  refine ⟨C,?_⟩
  intro D m hm hN hb ht hc hmass j _ pool hp x hx G hG
  exact (H ⟨D,by rwa [hb],m,hm,hN,ht,hc,hmass,j,x,hx,G,hG⟩ hb pool hp).1

theorem errSeedParity_of_all (h : ErrAllParityStatement) : SeedParityStatement := by
  intro β hβ
  obtain ⟨C,H⟩ := h β hβ
  exact ⟨C,fun D m hm hN hb ht hc hmass j _ => H D m hm hN hb ht hc hmass j trivial⟩

theorem errCurrentTest_of_both (h : ErrBothPricesStatement) : ErrCurrentTestStatement :=
  ⟨errTwoCurrent_of_both h, errSeedParity_of_all (errAllParity_of_both h)⟩

theorem errOrderedPrice_of_parts (p : ErrAllParityStatement) (t : ErrTraceTestStatement)
    (x5 : OrderedTraceStatement) : ErrOrderedPriceStatement := by
  intro β hβ
  obtain ⟨C,price⟩ := p β hβ
  refine ⟨C,?_⟩
  intro D m hm hN hb ht hc mass j k pool hk hp Q V U
  obtain ⟨hdense,_,R,hR,hag⟩ := x5 D m hm hN ht hc mass j k pool hk hp
  refine ⟨R,hR,hag,?_⟩
  intro x hx G hG
  have hN' : 2 ≤ D.N := by omega
  have hβ' : 1 < D.β := by rwa [hb]
  have hcR : ContinuousOn (fun y => R (y,G)) V :=
    hR.comp (continuous_id.prodMk continuous_const).continuousOn (fun z hz => ⟨hz, mem_univ _⟩)
  have hr : ContinuousOn (fun y => R (y,G) 5) V :=
    (continuous_apply (5:Fin 8)).comp_continuousOn hcR
  have hg := (errTraceCurvature D hβ' hN' hc mass).2
  refine t D ht hβ' hN' hc mass j G hG hdense (fun y => R (y,G) 5)
    (fun q => (2:ℝ)^(C*(j+1)^2) * errGain D q) hr (continuous_const.mul hg) ?_ x hx
  intro y hy
  rw [hag y hy G]
  exact price D m hm hN hb ht hc mass j trivial pool (by omega) y hy G hG

end
end SKSharp
