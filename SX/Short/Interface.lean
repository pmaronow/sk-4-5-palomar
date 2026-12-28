module
public import ImageClock
public import UEarlyShortSelectedRows
public import UShortResponseIteration
public import UShortResponseReadout

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp
noncomputable section

open BudgetScale UpperFlank

def shortClockGap {T : Type} (D : Trial) (ζ : Measure Level) (x : T → ℝ)
    (r A : ℝ) (m : ℕ) (z : T) : ℝ :=
  let l := upperRankShift r A m
  (varianceMap D (rankMark ζ (2*l) (x z)) : ℝ) - (varianceMap D (rankMark ζ l (x z)) : ℝ)

def shortSeedConstant (C₀ : ℝ) (k : ℕ) : ℝ :=
  C₀ + 3*(2:ℝ)^(k+1) + 9*(2:ℝ)^((5*(4*(k+1))+1)^3)

def ShortSeedPrice {T : Type} [MeasurableSpace T] (D : Trial) (ζ : Measure Level)
    (x : T → ℝ) (χ : Measure T) (a : T → ℝ) (r A S Θ C₀ : ℝ) (j k d : ℕ) : Prop :=
  let δ := shortClockGap D ζ x r A
  ∃ (R : ShortResponseValues T) (E : ℝ) (L₁ L₂ E₀ E₁ E₂ E₃ E₄ : ℕ → ℝ),
    R.value [] = a ∧ 0 ≤ Θ ∧ 0 ≤ S ∧ S ≤ Θ*UpperFlank.width r A ∧ 0 ≤ E ∧ |blend D| ≤ 2 ∧
    ShortResponseEquation χ R δ (blend D) (UpperFlank.width r A) d ∧
    (∀ m ≤ d, ∀ᵐ z ∂χ, upperShift r A m ≤ δ m z) ∧
    E ≤ 3*r^3*A*(shortDyadic j)^2 ∧
    (∀ w : History.Word, w.length ≤ d+1 → Integrable (R.value w) χ) ∧
    (∀ w : History.Word, w.length ≤ d →
      ShortResponsePrice χ R w (L₁ w.length) (L₂ w.length) (E₀ w.length) (E₁ w.length)
        (E₂ w.length) (E₃ w.length) (E₄ w.length)) ∧
    S*(L₁ 0+L₂ 0) ≤ C₀*shortPolynomial j*Θ*r^3*A^(-(1/50:ℝ)) ∧
    (∀ m, 1 ≤ m → m ≤ d →
      L₁ m+L₂ m ≤ (2:ℝ)^(k*(m+1)^2)*shortEnvelope A j*r^2) ∧
    (∀ m ≤ d, 2*E₀ m+E₁ m+2*E₂ m+2*E₃ m+2*E₄ m ≤
      (2:ℝ)^(k*(m+1)^2)*shortEnvelope A j*E) ∧
    (∀ w : History.Word, w.length=d+1 → listAbs χ (R.value w) ≤ (2:ℝ)^(k*(d+2)^2))

theorem ShortSeedPrice.bound {T : Type} [MeasurableSpace T] {D : Trial} {ζ : Measure Level}
    {x : T → ℝ} {χ : Measure T} {a : T → ℝ} {r A S Θ C₀ : ℝ} {j k d : ℕ}
    (h : ShortSeedPrice D ζ x χ a r A S Θ C₀ j k d)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hA : 1 ≤ A) (hC₀ : 0 ≤ C₀)
    (hd : 1/(2:ℝ)^(d^3) ≤ r^9) :
    S*listAbs χ a ≤ shortSeedConstant C₀ k*shortPolynomial j*Θ*r^3*
      (A^(-(1/100:ℝ))+A^(-(10:ℝ))*(shortDyadic j)^2) := by
  obtain ⟨R,E,L₁,L₂,E₀,E₁,E₂,E₃,E₄,ha,hΘ,hS,hSW,hE,hκ,e,hδ,hCap,hInt,
    price,first,later,err,last⟩ := h
  rw [← ha]
  exact short_response_iteration χ R (shortClockGap D ζ x r A) hr hr₁ hA hΘ hS hSW hE hC₀ hκ
    j k d e hδ hd hCap hInt L₁ L₂ E₀ E₁ E₂ E₃ E₄ price first later err last

def ShortMeanReadout (D : Trial) (P : Level → ℝ) (ζ : Measure Level)
    (j : ℕ) (b Cm km C₀ : ℝ) (k : ℕ) : Prop :=
  let r := radius D.N
  let A := D.ρ/hardStart D.N
  let W := UpperFlank.width r A
  let d := shortResponseDepth D.N
  let θ := shortMeanSelected ζ r A d j
  ∃ (a l u c : Level → ℝ) (J : ℝ),
    ShortSeedPrice D ζ (retainedRank ζ) θ a r A W 1 C₀ j k d ∧
    Integrable l θ ∧ Integrable u θ ∧ Integrable c θ ∧
    (earlyCorrectedMean D P =ᵐ[θ] fun q => l q+u q+c q) ∧
    listAbs θ u ≤ Cm*earlyMeanLog D true j km*(b*integratedVariance D θ+earlyMeanScale D true j) ∧
    listAbs θ l+listAbs θ c ≤ J+W*listAbs θ a ∧
    J+shortSeedConstant C₀ k*shortPolynomial j*1*r^3*
      (A^(-(1/100:ℝ))+A^(-(10:ℝ))*(shortDyadic j)^2) ≤
      Cm*earlyMeanLog D true j km*earlyMeanScale D true j

theorem ShortMeanReadout.rows {D : Trial} {P : Level → ℝ} {ζ : Measure Level}
    {j : ℕ} {b Cm km C₀ : ℝ} {k : ℕ} (h : ShortMeanReadout D P ζ j b Cm km C₀ k)
    (hA : 1 ≤ D.ρ/hardStart D.N) (hC₀ : 0 ≤ C₀) :
    let θ := shortMeanSelected ζ (radius D.N) (D.ρ/hardStart D.N) (shortResponseDepth D.N) j
    ∃ l u c : Level → ℝ, EarlyNearMeanRowPrices D P θ true j b Cm km l u c := by
  obtain ⟨a,l,u,c,J,price,hl,hu,hc,hread,hq,hj,htotal⟩ := h
  have bound := price.bound (radius_pos D.positiveSize) (radius_le D.positiveSize) hA hC₀
    (shortResponseDepth_tail D.positiveSize)
  exact ⟨l,u,c,hl,hu,hc,hread,hq,hj.trans ((add_le_add le_rfl bound).trans htotal)⟩

def ShortOrderedReadout (D : Trial) (η : Measure Level) (A G₀ C₀ : ℝ)
    (k p : ℕ) (π : Measure (Level × Level)) : Prop :=
  let r := radius D.N
  let H := rankWidth r A
  let W := UpperFlank.width r A
  let d := shortResponseDepth D.N
  let χ := selectedPairList π (pairRank η) η r A d 0
  let M := clockMass D.N D.β D.ρ
  ∃ a b : Level × Level → ℝ,
    ShortSeedPrice D η (pairRank η) χ a r A H 1 C₀ 0 k d ∧
    ShortSeedPrice D η (pairRank η) χ b r A (H*W) H C₀ 0 k d ∧
    (∫ z, shortCovarianceDifference D H (multiplierGap D) z ∂χ) ≤
      H*(H*listAbs χ a)+(H*W)*listAbs χ b+
      G₀*(1+Real.log A)^p*(r^4*A^(-(3/100:ℝ))+(r*A^(49/50:ℝ))*H*integratedVariance D η+H/M)

def shortOrderedConstant (G₀ C₀ : ℝ) (k : ℕ) : ℝ :=
  G₀+2*shortSeedConstant C₀ k+2*shortSeedConstant C₀ k

theorem ShortOrderedReadout.response {D : Trial} {η : Measure Level} {A G₀ C₀ : ℝ}
    {k p : ℕ} {π : Measure (Level × Level)} (h : ShortOrderedReadout D η A G₀ C₀ k p π)
    (hA : 1 ≤ A) (hρ : 0 < D.ρ) (hG₀ : 0 ≤ G₀) (hC₀ : 0 ≤ C₀) :
    ShortSelectedResponse D η A (shortOrderedConstant G₀ C₀ k) (shortResponseDepth D.N) p π := by
  obtain ⟨a,b,ha,hb,hread⟩ := h
  have hG : 0 ≤ shortSeedConstant C₀ k := by unfold shortSeedConstant; positivity
  have hr := radius_pos D.positiveSize
  have hr₁ := radius_le D.positiveSize
  have hd := shortResponseDepth_tail D.positiveSize
  let H := rankWidth (radius D.N) A
  refine short_selected_response_of_readout D η hA hρ hG₀ hG hG (shortResponseDepth D.N) p π a b
    (S := H) (T := H*UpperFlank.width (radius D.N) A) ?_ ?_ hread
  · simpa only [shortPolynomial, shortDyadic, Nat.cast_zero, zero_add, one_pow, mul_one,
      pow_zero, mul_assoc] using ha.bound hr hr₁ hA hC₀ hd
  · simpa only [shortPolynomial, shortDyadic, Nat.cast_zero, zero_add, one_pow, mul_one,
      pow_zero, mul_assoc] using hb.bound hr hr₁ hA hC₀ hd

structure ShortBandReadout (O D : Trial) (top C : ℝ) (i : ℕ)
    (far Cv Cm km G₀ C₀ : ℝ) (k p : ℕ) (U : Finset (ℝ × ℝ)) : Prop where
  mean :
    let r := radius D.N
    let A := D.ρ/hardStart D.N
    let η := earlyLongOriginal O D top i far U
    ∃ P : Level → ℝ, Measurable P ∧ BddAbove (range fun q => |P q|) ∧ eVariationOn P univ < ⊤ ∧
      scalarPrimitiveBV P ≤ Cm*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ)) ∧
      ∀ (j : ℕ) (E : Set Level) (b : ℝ), shortMeanTestAt D i far j E → E.Nonempty →
      MeasurableSet E → 0 ≤ b → b ≤ (9/4)*r*A^(49/50:ℝ)*(2:ℝ)^j →
      (∀ᵐ q ∂η.restrict E, |rightCurvature D (varianceMap D q)| ≤ b) →
      ShortMeanReadout D P (η.restrict E) j b Cm km C₀ k
  covariance :
    let A := D.ρ/hardStart D.N
    let r := radius D.N
    let H := rankWidth r A
    let W := UpperFlank.width r A
    let d := shortResponseDepth D.N
    let S := earlyLongKeep D i far C
    let η := earlyLongBand O D top C i far U
    have _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
    have _hη : IsFiniteMeasure η := isFiniteMeasure_of_le (freeMeasure D)
      (Measure.restrict_le_self.trans (Measure.restrict_le_self.trans (coarseRetainedBand_le.trans
        (Measure.restrict_le_self.trans ((baseBand_le O D top A i).2.trans Measure.restrict_le_self)))))
    let cells := actualCurvaturePairCell D i S (3*C) far Cv H W (nativeNearHeight D)
    ∀ j < recoveryDepth A,
      let π := orderedGeneration η cells j
      ActualOrderedGeometry D η S H W (nativeNearHeight D) π →
      SelectedHistoryGeometry η π (selectedPairList π (pairRank η) η r A d 0) r A W d 0 →
      ShortOrderedReadout D η A G₀ C₀ k p π

def ShortBandGeometry (O D : Trial) (top : ℝ) (i : ℕ) (far Cv : ℝ) (U : Finset (ℝ × ℝ)) : Prop :=
  let r := radius D.N
  let A := D.ρ/hardStart D.N
  let W := UpperFlank.width r A
  let v := bandValue D.s i
  let η₀ := earlyLongOriginal O D top i far U
  let d := shortResponseDepth D.N
  16 ≤ A ∧ VarianceClockGeometry D ∧ VarianceClockMassTransport D ∧
  η₀ ≤ trimmedMeasure (baseBand O D top A i) W (W/flankFactor A v) ∧
  η₀ ≤ ENNReal.ofReal (fineDensity A v) • levelLength ∧
  η₀ ≤ (freeMeasure D).restrict (hardNear D i far ∩ physicalInterior) ∧
  (∀ᵐ q ∂η₀, q ∈ closedBand D top A v ∧ BandIntervalAxis.coordinate D .scalar q ∉ coarseDiscard U) ∧
  ∀ j : ℕ, (j:ℝ) ≤ (2*(Cv+1))*ell D.N →
    2*upperRankShift r A d ≤ v/upperGrowth A j ∧
    ∀ m ≤ d, upperTotalSpan r A j m ≤ r^(199/200:ℝ) ∧
      ∀ ζ : Measure Level, ζ ≤ η₀ →
        let l := upperRankShift r A m
        let h := upperShift r A m
        let P := upperGrowth A j*(2:ℝ)^m
        ∀ᵐ x ∂scheduledRankLaw ζ r A d j, ∀ s ∈ Icc 0 (l/2),
          let q := rankMark ζ s x
          let p := rankMark ζ l x
          let p' := rankMark ζ (2*l) x
          h ≤ fineDensity A v*((p:ℝ)-(q:ℝ)) ∧
          h ≤ (varianceMap D p':ℝ)-(varianceMap D p:ℝ) ∧
          (p':ℝ)-(q:ℝ) ≤ 2*P*l ∧
          (varianceMap D p':ℝ)-(varianceMap D q:ℝ) ≤ 8*P*l

def ShortBandFamily {β : ℝ} (K : Constants β) (B : ℕ) (top C Cw Q Cv L₀ : ℝ)
    (outcome : Trial → Trial → ℕ → Finset (ℝ × ℝ) → Prop) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
    let D := atProfile O μ
    let A := D.ρ/hardStart D.N
    let H := rankWidth (radius D.N) A
    let Δ := Cw*pressureWidth D
    CDFControls D top C Δ → Δ ≤ Q*(root n)^40 →
    L₀ ≤ A → A ≤ (radius D.N)^(-(7/20:ℝ)) → A ≤ (ell n)^B →
    ∀ i : ℕ, A^(-(501/500:ℝ)) ≤ bandValue D.s i → bandValue D.s i ≤ 1 →
    ScalarNearBandOn D i K.far Cv →
    ∀ U : Finset (ℝ × ℝ),
    let K₀ := upperSlope A (bandValue D.s i)
    (∀ x ∉ coarseDiscard U, ∀ a b : ℝ, x ∈ Icc a b →
      (((freeMeasure D).restrict (cdfBand D i)).map (BandIntervalAxis.coordinate D .scalar)).real
        (Icc a b) ≤ K₀*(b-a+H)) →
    outcome O D i U

def ShortResponseStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∀ (K : Constants β) (B : ℕ) (top C Cw Q Cv : ℝ),
    top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
    ∃ (L₀ Cm km G₀ C₀ : ℝ) (k p : ℕ),
      16 ≤ L₀ ∧ 1 ≤ Cm ∧ 0 ≤ km ∧ 0 ≤ G₀ ∧ 0 ≤ C₀ ∧
      ShortBandFamily K B top C Cw Q Cv L₀ (fun O D i U =>
        ShortBandGeometry O D top i K.far Cv U →
        ShortBandReadout O D top C i K.far Cv Cm km G₀ C₀ k p U)

end
end SKSharp
