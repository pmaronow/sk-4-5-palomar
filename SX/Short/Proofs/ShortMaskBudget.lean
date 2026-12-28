module
public import SX.Short.Statements.Mask

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open SKSharp SKSharp.UpperFlank

public theorem ShortMaskBudget : SKSharp.ShortMaskBudgetStatement := by
  intro s V hV
  let c₁ : ℝ := 3*(25+40*V)
  let S : ℝ := 1280*(c₁+1)^2
  have hβ : 1 ≤ s.β := le_of_lt s.beta
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hfar : 0 ≤ s.K.far := s.K.positive.2.2.1.le
  obtain ⟨B,hB,hBudget⟩ := early_cut_shell_budget hβ (c₀ := 1) (by norm_num)
    hc₁ hS hfar (Q := 2) (by norm_num)
  refine ⟨B,hB,?_⟩
  filter_upwards [hBudget] with n hn
  intro x P C k hC hk m hm hCut hClip hScales
  have hDN : x.D.N = n := x.time.1
  have hDβ : x.D.β = s.β := x.time.2.1
  have hN : 2 ≤ x.D.N := by rw [hDN]; exact x.size
  have hβD : 1 < x.D.β := by rw [hDβ]; exact s.beta
  have hMoment : MomentTrial x.D :=
    ⟨hN,hβD,x.penalty.1,(native.slope.1 x.D (trialCenter x.O) x.penalty).2⟩
  have hSpan : x.A ≤ x.r^(-(7/20:ℝ)) := by
    have hON : x.O.N = n := x.time.1
    rw [show x.r = SKSharp.radius x.O.N by rfl, hON]
    exact x.cap
  have hηbase : x.η₀ ≤ freeMeasure x.D :=
    x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self
  have hη : x.piece m ≤ freeMeasure x.D :=
    (shortMeanSelected_dom (x.slice m) x.r x.A x.d m).trans
      (Measure.restrict_le_self.trans hηbase)
  unfold SKSharp.ShortCase.Scales at hScales
  rcases hScales with ⟨hYone,hYupper,hRatio,hCountLower,hCountUpper,
    hLnonneg,hHullBound,hErrBound⟩
  have hF : 1 ≤ x.bill C k m :=
    earlyCutStationarityFactor_ge_one x.D true m hC hk
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hApos : 0 < x.A := zero_lt_one.trans_le x.one
  have hYpos : 0 < x.y m := zero_lt_one.trans_le hYone
  have hErrNonneg : 0 ≤ x.err P m := hCut.2.2.1
  have hErrRatioNonneg : 0 ≤ x.err P m/(x.ratio m)^2 :=
    div_nonneg hErrNonneg (sq_nonneg _)
  have hRatioPos : 0 < x.ratio m := by linarith
  have hτeq : x.tau m =
      (x.r^3*x.A^(499/500:ℝ)*(x.y m)^(5/2:ℝ))*(x.ratio m)^2 := by
    unfold SKSharp.ShortCase.tau
    ring
  have hτbase : 0 < x.r^3*x.A^(499/500:ℝ)*(x.y m)^(5/2:ℝ) := by positivity
  have hQuot : (x.err P m/(x.ratio m)^2)/
      (x.r^3*x.A^(499/500:ℝ)*(x.y m)^(5/2:ℝ)) = x.err P m/x.tau m := by
    rw [hτeq]
    field_simp [ne_of_gt hRatioPos, ne_of_gt hτbase]
  have hClipBudget :
      (∫ q, clippedPhysicalVarianceAt x.D (x.H^2) q ∂x.piece m) ≤
        earlyCutNoise x.v x.H x.M (x.countH V m)+
          earlyCutUniversal*(x.M*x.v)^(-(2/3:ℝ)) *
            (x.hull P V m^(2/3:ℝ)*(2*x.v)^(1/3:ℝ)+
              (s.K.far*x.v)^(2/3:ℝ)*
                ((x.err P m/(x.ratio m)^2)/
                  (x.r^3*x.A^(499/500:ℝ)*(x.y m)^(5/2:ℝ)))^(1/3:ℝ)) := by
    have h := hClip.2
    rw [← hQuot] at h
    exact h
  have hCountLower' :
      1*x.v/(x.r*x.A^(1/2:ℝ)*x.y m) ≤ x.countH V m := by
    simpa only [one_mul] using hCountLower
  have hResult := hn x.D hDN hDβ hMoment x.i x.one hSpan x.high x.band
    (x.piece m) hη (x.y m) (1/2:ℝ) (x.countH V m) (x.hull P V m)
    (x.err P m/(x.ratio m)^2) (499/500:ℝ) (x.bill C k m)
    hYone hYupper (by norm_num) (by norm_num) hLnonneg hErrRatioNonneg hF
    (by norm_num) hCountLower' hCountUpper hClipBudget hHullBound hErrBound
  simpa [SKSharp.ShortCase.Paid, SKSharp.ShortCase.pv,
    SKSharp.ShortCase.excess, SKSharp.ShortCase.bill] using hResult

end SKSharp.Short.Proofs
