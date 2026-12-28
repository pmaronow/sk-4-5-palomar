module
public import SX.Short.Statements.GrowthThermal
public import EnergyThermalUpperWeighted

namespace SKSharp.Short.Proofs

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Heat.Spine SKSharp.UpperFlank SKSharp.Path SKSharp.Moving
open SKSharp.Energy
open scoped NNReal ENNReal Topology
open Thermal BudgetScale LowerTruncation

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

private theorem growth_price_mono (d a b : ℕ) (hab : a ≤ b) :
    Sides.price d a ≤ Sides.price d b := by
  unfold Sides.price
  apply pow_le_pow_right₀ (by norm_num)
  exact Nat.mul_le_mul_right ((d + 1)^2) hab

public theorem GrowthPair : SKSharp.GrowthPairStatement := by
  unfold SKSharp.GrowthPairStatement
  intro hDegree
  unfold SKSharp.GrowthNext
  intro setup j
  let J : ℕ := 8*(setup.e+1)
  let P₀ : ℕ := ⌈1+6*setup.C⌉₊
  obtain ⟨W₀,κ,C₀,d₀,Q₀,S₀,K₀,hW₀,hκ,hC₀,hd₀,hQ₀,hS₀,hK₀,hGeom⟩ :=
    actualUpperWeightedData setup.hβ
  obtain ⟨Wc,Cc,hWc,hCc,hRoot⟩ := trialCenterCDFEnvelope setup.hβ
  obtain ⟨B₀,hB₀,hStem⟩ := upperStemBudget_of_cdf setup.hβ
  obtain ⟨P,hTrace⟩ := upperStageTrace (X:=setup.T)
    (Sides.upperCoeff_pos setup.top setup.C) J P₀
  obtain ⟨P₁,hBudget⟩ := trial_list_budget_at (T:=setup.T) (E₀:=4) setup.hβ setup.htop
    setup.hC setup.hQ (show (1:ℝ) ≤ 1 from le_rfl) (show (0:ℝ) ≤ 6 from by norm_num)
    setup.B 0 J
  let Kc := max 1 (3*Cc)
  let Wstar := max W₀ Wc
  have hKc : 1 ≤ Kc := le_max_left _ _
  have hWstar : 0 ≤ Wstar := hW₀.le.trans (le_max_left _ _)
  let s : UpperWeightedScales :=
    ⟨setup.β,Kc,κ,C₀,d₀,Q₀,S₀,K₀,setup.Q,setup.C,B₀,
      momentConstant setup.top setup.C,P,P₁⟩
  have hs : s.Positive :=
    ⟨zero_lt_one.trans setup.hβ,hKc,hκ,hC₀,hd₀,hQ₀,hS₀,hK₀,setup.hQ,
      setup.hC,hB₀,momentConstant_pos setup.top setup.C⟩
  obtain ⟨Kdeg,hTotalDegree⟩ := hDegree s hs J
  have hKevent : ∀ᶠ k : ℕ in atTop, max Kdeg P ≤ k :=
    eventually_ge_atTop (max Kdeg P)
  filter_upwards [hKevent] with k hk
  filter_upwards [hGeom,
    trial_history_two_bands (T:=setup.T) setup.hβ setup.hC setup.hQ setup.htop,
    trial_window_scales setup.hC setup.hQ setup.htop setup.B,
    hBudget,trialCenter_rankFourth_saved setup.hβ,
    short_weighted_scales hKc setup.hQ hWstar setup.B,
    eventually_ge_atTop (2:ℕ)]
    with N hnGeom hnBands hnScale hnBudget hnFourth hnShort hn
  intro R hBase
  rcases hBase with ⟨⟨hScales,hRanks⟩,⟨hOrders,hMoments⟩⟩
  obtain ⟨hN₀,hN,hβD,hρD,hMomentTrialRow,hrPos,hrLe,hARow,hvPos,hHPos,hHW,hMPos,
      hMassEq,hPW,hClock,hTransport,hAtom,hCdfZero,hCdfCont⟩ := hScales
  obtain ⟨hνFin,hν,hνS,hζTrim,hζFree,hPin,hχMass,hχSmall,hMarks⟩ := hRanks
  obtain ⟨hOrderTwo,hOrderEven,hOrderBound,hDegreeBound,hTailTwo,hLTwo,hRootOrder⟩ := hOrders
  intro a b ha hb p t hGap
  let D := R.D
  let A := R.A
  let W := R.W
  let M := R.M
  let r := radius N
  let z := root N
  let η := setup.Q*z^40
  let u := s.cutoff A
  let ξ := BudgetScale.threshold N
  let ν := R.ν
  let ζ := R.ζ
  let χ := R.χ
  let x := R.x
  let q := R.q
  let thisν : IsFiniteMeasure ν := hνFin
  let thisζ : IsFiniteMeasure ζ := R.ζfin
  let thisχ : IsFiniteMeasure χ := R.χfin
  have hn₀ : 0 < N := by omega
  have hr := radius_pos hn₀
  have hz := root_pos hn₀
  have hz₁ := root_le hn₀
  have hη : 0 < η := by dsimp [η]; positivity [hz,setup.hQ]
  have ht := R.pen.1
  have hM : 0 < M := Energy.clockMass_pos D ht
  have hNode := R.node
  have hND : D.N=N := hNode.1
  have hβD' : D.β=setup.β := hNode.2.1
  have hρD' : D.ρ=R.ρ := hNode.2.2.1
  have hN₂ : 2 ≤ D.N := hND.symm ▸ hn
  have hAD : D.ρ/hardStart N=A := by
    dsimp [A, GrowthRow.A]
    rw [hND]
  have hAR : A=R.ρ/hardStart N := by rw [← hAD,hρD']
  have hA : 1 ≤ A := hARow
  have hA₀ := zero_lt_one.trans_le hA
  have hAmax : A ≤ (ell N)^setup.B := by
    simpa [A, GrowthRow.A, hND] using R.short
  have hAmax' : R.ρ/hardStart N ≤ (ell N)^setup.B := by
    rw [← hAR]
    exact hAmax
  have hv := R.high
  have hv₁ : R.v ≤ 1 := R.low
  have hv' : A^(-(501/500:ℝ)) ≤ R.v := by
    have hh := R.high
    rw [hND,hρD'] at hh
    rw [← hAR] at hh
    exact hh
  have hv'' : 0 < R.v := hvPos
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv'
  let hvR := R.v
  have hvOuter : (R.ρ/hardStart N)^(-(501/500:ℝ)) ≤ hvR := by
    rw [← hAR]
    exact hv'
  have hvReq : hvR=bandValue D.s R.i := rfl
  have hu : 0 < u := s.cutoff_pos hs hA
  have hu₁ : u ≤ 1 := by
    unfold u UpperWeightedScales.cutoff
    exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hKc (one_le_pow₀ hA))
  have huV : 3*Cc*u ≤ hvR := by
    calc
      _ ≤ Kc*u := mul_le_mul_of_nonneg_right (le_max_right _ _) hu.le
      _ = (A^2)⁻¹ := by
        change Kc*(Kc*A^2)⁻¹ = _
        field_simp [(zero_lt_one.trans_le hKc).ne',hA₀.ne']
      _ ≤ _ := short_rank_floor hA hv'
  have hu_le_v : u ≤ hvR := (le_mul_of_one_le_left hu.le (by linarith only [hCc])).trans huV
  obtain ⟨hW,hWOne,hRankW,hEarly,_,_,_⟩ := hnScale A hvR hA hAmax hv' hv₁
  have hWdef : W=UpperFlank.width (radius N) A := by
    dsimp [W,GrowthRow.W,GrowthRow.r,A,GrowthRow.A]
    rw [hND]
  have hWR : W=UpperFlank.width (radius N) (R.ρ/hardStart N) := by rw [hWdef, hAR]
  have hWLower : radius N ≤ W := by rw [hWdef]; exact hW
  have hWOne' : W≤1 := by rw [hWdef]; exact hWOne
  have hw : 0 < W := hr.trans_le hWLower
  have hFl : 0 < flankFactor A hvR := by unfold flankFactor; positivity
  have hFD : 0 < fineDensity A hvR := by unfold fineDensity; positivity
  have hW' : W ≤ r*A := by
    rw [hWdef]
    change radius N*A^(89/100:ℝ) ≤ radius N*A
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hA
        (show (89/100:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one A)) hr.le
  have hShort : 2*radius N^(1/4000:ℝ) ≤ u ∧ 2*parameter N ≤ u ∧
      Wstar*η ≤ u^2 ∧ η ≤ u ∧ 2*η ≤ A^(-(13/25:ℝ)) ∧
      A ≤ z⁻¹ ∧ A*r ≤ 1 ∧ logSize N ≤ z⁻¹ ∧ r ≤ 1/2 := by
    simpa only [u,UpperWeightedScales.cutoff,s,one_div] using hnShort A hA hAmax
  obtain ⟨huCut,hδ,hScaled,hηu,hηtop,hAz,hAr,hlog,hHalfR⟩ := hShort
  have hAformula : A=R.ρ/r^2 := by
    rw [hAR]
    rfl
  have hρr : R.ρ ≤ r := by
    have he : R.ρ=(A*r)*r := by
      rw [hAformula]
      field_simp [hr.ne']
      rw [mul_div_cancel_right₀ _ hr.ne']
    rw [he]
    exact mul_le_of_le_one_left hr.le hAr
  have hρδ : R.ρ ≤ parameter N^32 := by
    rw [parameter_sqrt]
    exact hρr.trans ((Real.le_sqrt hr.le hr.le).mpr (pow_le_of_le_one hr.le
      (radius_le hn₀) (by decide : 2 ≠ 0)))
  have hPW₀ : 0 ≤ pressureWidth D := by
    unfold pressureWidth
    exact Real.rpow_nonneg (add_nonneg
      (div_nonneg (pow_nonneg (radius_pos D.positiveSize).le _) ht.le)
      (vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s D.β (oldTime D) (oldTimeBound D))) _
  have hWW : W₀*pressureWidth D ≤ u^2 :=
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hPW₀).trans
      (mul_le_mul_of_nonneg_left (hPW.trans R.small) hWstar)).trans hScaled
  obtain ⟨geom,hCDF⟩ := hnGeom R.ρ R.hρ R.half hρδ R.O hNode R.ordinary R.μ R.pen
    u huCut hu₁ hWW
  have hΔu : Wc*pressureWidth D ≤ u :=
    (((mul_le_mul_of_nonneg_right (le_max_right _ _) hPW₀).trans
      (mul_le_mul_of_nonneg_left (hPW.trans R.small) hWstar)).trans hScaled).trans
      (pow_le_of_le_one hu.le hu₁ (by decide : 2 ≠ 0))
  have hCDFenv (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
      cdf D a ≤ Cc*(a+Wc*pressureWidth D) :=
    ((hRoot N hn R.ρ R.hρ R.half R.O hNode R.ordinary R.μ R.pen).2.1 a ha).1
  have hx : Measurable x := R.list.rankMeas
  have hq : Measurable q := R.list.markMeas
  have hxχ : χ.map x ≤ volume := R.list.rankDom
  have hqχ : χ.map q ≤ ζ := R.list.markDom
  have hx₀ : ∀ᵐ y ∂χ, x y ∈ Ioo 0 (ζ.real univ) := R.list.good
  have hLink : ∀ᵐ y ∂χ, cellIndex W (q y)=cellIndex W (rankMark ζ 0 (x y)) := R.list.linked
  have hνF : ν ≤ freeMeasure D := hν.trans (fineMeasure_free R.O D hvR)
  have hζν : ζ ≤ ν := hζTrim.trans Measure.restrict_le_self
  have hνS' : ∀ᵐ y ∂ν, y ∈ closedBand D setup.top A hvR := by
    simpa [ν,A,GrowthRow.A,hvR,GrowthRow.v,hND] using hνS
  have hζTrim' : ζ ≤ trimmedMeasure ν (UpperFlank.width (radius N) A)
      (UpperFlank.width (radius N) A/flankFactor A hvR) := by
    rw [← hWdef]
    simpa [ν,ζ,A,hvR] using hζTrim
  have hkJ : 2*R.order ≤ J*(R.m+1) := by
    simpa [J,Nat.mul_assoc] using hOrderBound
  have hkDeg : R.order ≤ J*(R.m+1) := by omega
  have hdeg := hTotalDegree R.m R.order hkDeg A hA
  have hTotalRate : s.total R.m R.order A ≤ Sides.price R.m Kdeg*A^13 := by
    rw [← Real.rpow_natCast]
    exact hdeg.2
  have hTotalAtK : s.total R.m R.order A ≤ Sides.price R.m k*A^13 :=
    hTotalRate.trans (mul_le_mul_of_nonneg_right
      (growth_price_mono R.m Kdeg k (le_trans (le_max_left _ _) hk))
      (pow_nonneg hA₀.le 13))
  have hTotalAtKDiv : s.total R.m R.order A/M ≤ Sides.price R.m k*A^13/M :=
    div_le_div_of_nonneg_right hTotalAtK hM.le
  have hTraceAtK : s.trace R.m A/M ≤ Sides.price R.m k*A^6/M := by
    apply div_le_div_of_nonneg_right _ hM.le
    unfold UpperWeightedScales.trace
    exact mul_le_mul_of_nonneg_right
      (growth_price_mono R.m P k (le_trans (le_max_right _ _) hk))
      (pow_nonneg hA₀.le 6)
  have zeroMajorant : ∀ (f : setup.T → ℝ) (c : ℝ), 0 ≤ c → Majorant (0:Measure setup.T) f c :=
    fun f c hc => ⟨fun _ => 0,integrable_const _,by simpa using hc,by simp⟩
  by_cases hν₀ : ν=0
  · have hχ₀ : χ=0 := by
      have h := (hqχ.trans hζν) univ
      rw [hν₀,Measure.map_apply hq MeasurableSet.univ,preimage_univ] at h
      simpa using h
    have hχR : R.χ=0 := by simpa only [χ] using hχ₀
    rw [hχR]
    have hTN : 0 ≤ s.total R.m R.order A := hdeg.1
    have hTrN : 0 ≤ s.trace R.m A := by
      unfold UpperWeightedScales.trace
      exact mul_nonneg (Sides.price_pos _ _).le (pow_nonneg hA₀.le _)
    exact ⟨zeroMajorant _ _ (div_nonneg
        (mul_nonneg (Sides.price_pos R.m k).le (pow_nonneg hA₀.le _)) hM.le),
      zeroMajorant _ _ (div_nonneg
        (mul_nonneg (Sides.price_pos R.m k).le (pow_nonneg hA₀.le _)) hM.le)⟩
  obtain ⟨l,h,h_lh,hBand,hBound⟩ := short_closedBand_enclosure hν₀ hCDF hνS'
  have hBand' : BandCell D setup.top (R.ρ/hardStart N) hvR l h := by
    rw [← hAR]
    exact hBand
  have hpMeas : Measurable p := rankHistoryMark_measurable hx hq a
  have htMeas : Measurable t := rankHistoryMark_measurable hx hq b
  have hpζ : χ.map p ≤ ζ := rankHistory_marginal hx hxχ hqχ ha
  have htζ : χ.map t ≤ ζ := rankHistory_marginal hx hxχ hqχ hb
  have hpν := hpζ.trans hζν
  have htν := htζ.trans hζν
  have hχ₁ : χ.real univ ≤ 1 := hχMass
  have hDom (f : setup.T → Level) (hf : χ.map f ≤ ν) :
      χ.map f ≤ ENNReal.ofReal 1 • fineMeasure R.O D hvR := by
    simpa only [ENNReal.ofReal_one,one_smul] using hf.trans hν
  have hIn (f : setup.T → Level) (hf : Measurable f) (hfn : χ.map f ≤ ν) :
      ∀ᵐ y ∂χ, f y ∈ Icc l h :=
    ae_of_ae_map hf.aemeasurable (ae_mono hfn hBound)
  have hAdmit := short_history_admit hw (div_pos hw hFl) hCDF hν hνS' hζTrim
  have hAdmitT := ae_of_ae_map htMeas.aemeasurable (ae_mono htζ hAdmit)
  rw [hWdef, hAR] at hAdmitT
  have hRankCut : rankCut A ≤ hvR := by simpa only [rankCut] using hv'
  have hEarly' : R.ρ/hardStart N ≤ radius N^(-(7/20:ℝ)) := by
    rw [← hAR]
    exact hEarly
  have hRankCut' : rankCut (R.ρ/hardStart N) ≤ hvR := by
    rw [← hAR]
    exact hRankCut
  have hRankW' : rankWidth (radius N) (R.ρ/hardStart N) ≤ hvR := by
    rw [← hAR]
    exact hRankW
  have hFine := fineMeasure_density (D:=D) hn hNode R.hρ hEarly' hRankCut' hRankW' R.pen
  have hFine' : fineMeasure R.O D hvR ≤
      ENNReal.ofReal (fineDensity A hvR) • levelLength := by
    simpa only [← hAR] using hFine
  have hMarg (f : setup.T → Level) (hm : Measurable f) (hf : χ.map f ≤ ν) :
      Delay.Marginal χ (fun y => (f y:ℝ)) (fineDensity A hvR) := by
    simpa only [one_mul] using
      (list_marginal hm hχ₁ zero_le_one hFD.le hFine' (hDom f hf) (hIn f hm hf)).2.2
  have hBV : fineDensity A hvR ≤ fineDensity A 1 := by unfold fineDensity; gcongr
  have hEnd : Endpoint χ p (fineDensity A 1) :=
    Or.inr ⟨hpMeas,short_marginal_enlarge (hMarg _ hpMeas hpν) hBV⟩
  have hpBand : ∀ᵐ y ∂χ, p y ∈ closedBand D setup.top A hvR :=
    ae_of_ae_map hpMeas.aemeasurable (ae_mono hpν hνS')
  have htBand : ∀ᵐ y ∂χ, t y ∈ closedBand D setup.top A hvR :=
    ae_of_ae_map htMeas.aemeasurable (ae_mono htν hνS')
  have hpSupp : ∀ᵐ y ∂χ, p y ∈ freeSupport D :=
    ae_of_ae_map hpMeas.aemeasurable (ae_mono (hpν.trans hνF) Measure.support_mem_ae)
  have htSupp : ∀ᵐ y ∂χ, t y ∈ freeSupport D :=
    ae_of_ae_map htMeas.aemeasurable (ae_mono (htν.trans hνF) Measure.support_mem_ae)
  have hOrdBound' : ((20*R.order+2*R.tailOrder+16384:ℕ):ℝ) ≤ z⁻¹ := by
    simpa [z] using hRootOrder
  have hkBig : ((20*R.order:ℕ):ℝ) ≤ z⁻¹ := by
    have hh : 20*R.order ≤ 20*R.order+2*R.tailOrder+16384 := by omega
    have hh' : ((20*R.order:ℕ):ℝ) ≤
        ((20*R.order+2*R.tailOrder+16384:ℕ):ℝ) := by exact_mod_cast hh
    exact hh'.trans hOrdBound'
  have hk₈ : ((8*R.order:ℕ):ℝ) ≤ z⁻¹ := by
    have hh : 8*R.order ≤ 20*R.order := by omega
    have hh' : ((8*R.order:ℕ):ℝ) ≤ ((20*R.order:ℕ):ℝ) := by exact_mod_cast hh
    exact hh'.trans hkBig
  have hk₄ : ((2*(2*R.order):ℕ):ℝ) ≤ z⁻¹ := by
    have hh : 2*(2*R.order) ≤ 20*R.order := by omega
    have hh' : ((2*(2*R.order):ℕ):ℝ) ≤ ((20*R.order:ℕ):ℝ) := by exact_mod_cast hh
    exact hh'.trans hkBig
  have hkE : ((2*8:ℕ):ℝ) ≤ z⁻¹ := by
    have hh : 2*8 ≤ 20*R.order+2*R.tailOrder+16384 := by omega
    have hh' : ((2*8:ℕ):ℝ) ≤
        ((20*R.order+2*R.tailOrder+16384:ℕ):ℝ) := by exact_mod_cast hh
    exact hh'.trans hOrdBound'
  have hMomP := hMoments a ha
  have hMomT := hMoments b hb
  have hData : ∀ᵐ y ∂χ, t y ∈ freeSupport D ∧ p y ∈ freeSupport D ∧
      replicaMoment D (t y) W (2*R.order) ≤ s.side R.order ∧
      ∀ y' ∈ ({t y,p y}:Finset Level),
        replicaMoment D y' 1 8 ≤ s.eighth A/M^2 := by
    filter_upwards [htSupp,hpSupp,hMomT,hMomP] with y hts hps hmt hmp
    refine ⟨hts,hps,(hmt (2*R.order) (by omega) hk₄).1,?_⟩
    intro y' hy'
    rw [Finset.mem_insert,Finset.mem_singleton] at hy'
    rcases hy' with rfl|rfl
    · exact short_weighted_eighth D hn₀ hND hβD' hAD hA hw hW' _
        ((hmt 8 (by norm_num) hkE).1)
    · exact short_weighted_eighth D hn₀ hND hβD' hAD hA hw hW' _
        ((hmp 8 (by norm_num) hkE).1)
  have hOne : (1:ℝ) ≤ (1:ℝ)*(ell N)^0 := by simp
  have hK₁ : R.order-1+1=R.order := by omega
  have hK₂ : 2*R.order-1+1=2*R.order := by omega
  have hBudgetAt (i : ℕ) (hi : i+1 ≤ J*(R.m+1)) (hEven : Even (i+1)) :=
    hnBudget R.ρ R.hρ R.half R.O hNode R.ordinary R.μ R.pen
      (setup.Cw*pressureWidth D) R.cdf R.small hAmax' hvR hvOuter hv₁ i R.m hi hDegreeBound hEven
      htMeas hχ₁ zero_le_one hOne h_lh hBand' (hDom t htν)
      (hIn t htMeas htν) hAdmitT
  obtain ⟨b₁,d₁,hB₁,hW₁,hJ₁,_,hP₁',hE₁⟩ :=
    hBudgetAt (R.order-1) (by rwa [hK₁]) (hK₁.symm ▸ hOrderEven)
  obtain ⟨b₂,d₂,hB₂,hW₂,hJ₂,_,hP₂',hE₂⟩ :=
    hBudgetAt (2*R.order-1) (by rwa [hK₂]) (hK₂.symm ▸ even_two_mul R.order)
  have hJe₁ : b₁.j+1=R.order := (congrArg (fun i : ℕ => i+1) hJ₁).trans hK₁
  have hJe₂ : b₂.j+1=2*R.order := (congrArg (fun i : ℕ => i+1) hJ₂).trans hK₂
  have hEligible (c : Budget) (hc : c.h=√r) :
      ∀ᵐ y ∂χ, Moving.eligible c (t y) 0 (p y) := by
    have hrR : R.r=r := by simpa [GrowthRow.r,r] using congrArg radius hN
    filter_upwards [hGap] with y hy
    apply Or.inr
    have hb := abs_le.mp (show |(t y:ℝ)-(p y:ℝ)|≤√r by simpa [hrR] using hy)
    have he : level ((p y:Level):ℝ)=p y := projIcc_of_mem zero_le_one (p y).property
    exact ⟨(level_mono (by rw [hc]; linarith only [hb.2] :
        (t y:ℝ)-c.h ≤ (p y:ℝ))).trans_eq he,
      he.symm.le.trans (level_mono (by rw [hc]; linarith only [hb.1] :
        (p y:ℝ) ≤ (t y:ℝ)+c.h))⟩
  have hPair (i j' : Option ℝ) (hi : rankHistoryActive ζ x χ i)
      (hj' : rankHistoryActive ζ x χ j') :
      Sides.TwoBands D χ (rankHistoryMark ζ x q i) (rankHistoryMark ζ x q j')
        (2*R.order) (Sides.windowPrice R.order (Sides.upperCoeff setup.top setup.C)*W)
        hvR (Sides.price R.m P₀*(1+hvR/W)) := by
    obtain ⟨m,E,hm,hE,hFull,hLocal⟩ := hnBands R.ρ R.hρ R.half R.O hNode R.ordinary R.μ R.pen
      (setup.Cw*pressureWidth D) R.cdf R.small hEarly' hvR hvOuter hv₁ R.order hOrderTwo hk₈
      hν (by rw [← hAR]; exact hνS') (by rw [← hAR]; exact hζTrim') hx hq hxχ hqχ hx₀
      (by rw [← hWR]; exact hLink) hi hj'
    have hNPrice : 1+6*setup.C ≤ Sides.price R.m P₀ :=
      (Sides.Small.fixed R.m (by positivity [setup.hC] : 0 ≤ 1+6*setup.C)).2
    have hWpos : 0 ≤ UpperFlank.width (radius N) (R.ρ/hardStart N) := hWR ▸ hw.le
    rw [hWR]
    exact ⟨m, E, hm.trans (mul_le_mul_of_nonneg_right hNPrice
      (add_nonneg zero_le_one (div_nonneg hv''.le hWpos))),
      hE,hFull,hLocal⟩
  have hTr := hTrace (v:=hvR) hOrderTwo hkJ hN₂ ht hw hWOne' hA hv' hv₁
    (fun f hf => by
      rcases hf with rfl|rfl
      · exact hMarg p hpMeas hpν
      · exact hMarg t htMeas htν)
    (p:=p) (t:=t) (χ:=χ)
    (fun f hf g hg => by
      rcases hf with rfl|rfl <;> rcases hg with rfl|rfl
      · exact hPair a a ha ha
      · exact hPair a b ha hb
      · exact hPair b a hb ha
      · exact hPair b b hb hb)
  have hpLoc : ∀ᵐ y ∂χ,
      2*u ≤ (p y:ℝ) ∧ (p y:ℝ)+2*(setup.Cw*pressureWidth D) ≤ setup.top ∧ p y<1 := by
    filter_upwards [hpBand] with y hy
    have hAbove := short_weighted_cutoff_position D (zero_lt_one.trans_le hCc)
      hu huV hΔu hCDFenv (p y) hy.1.1
    have hBelow : (p y:ℝ)+A^(-(13/25:ℝ)) ≤ setup.top := hy.2
    have hΔ' : setup.Cw*pressureWidth D ≤ η := R.small
    have hTopY : (p y:ℝ)+2*(setup.Cw*pressureWidth D) ≤ setup.top := by
      linarith only [hBelow,hΔ',hηtop]
    have hApos : 0 < A^(-(13/25:ℝ)) := Real.rpow_pos_of_pos hA₀ _
    have hlt : (p y:ℝ) < 1 := by linarith only [hBelow,hApos,setup.htop.2]
    exact ⟨hAbove,hTopY,by rw [← Subtype.coe_lt_coe]; simpa using hlt⟩
  let δ := parameter N
  let rank := thermalRankTest D (parameter_pos hn₀) (parameter_le hn₀) hCDF
  have hBaseRank : ∀ᵐ y ∂χ, rankBump D δ (t y)=0 ∧ rankBump D δ (p y)=0 := by
    filter_upwards [htBand,hpBand] with y hty hpy
    exact ⟨rankBump_zero D (parameter_pos hn₀) (parameter_le hn₀)
      ((min_le_left _ _).trans (hδ.trans (hu_le_v.trans hty.1.1))),
      rankBump_zero D (parameter_pos hn₀) (parameter_le hn₀)
      ((min_le_left _ _).trans (hδ.trans (hu_le_v.trans hpy.1.1)))⟩
  have hFour : rankFourthIntegral D (rankCharge D δ) ≤ 1/M :=
    (hnFourth R.ρ R.hρ hρδ R.O hNode R.ordinary R.μ R.pen).trans
      (div_le_div_of_nonneg_right
        (Real.rpow_le_one hr.le (radius_le hn₀) (by norm_num)) hM.le)
  have hMomentTrial : MomentTrial D := ⟨hN₂,hβD'.symm ▸ setup.hβ,ht,
    (native.slope.1 D (trialCenter R.O) R.pen).2⟩
  have hStemCost : ∀ᵐ y ∂χ,
      StemBudget D (p y) (t y) W R.order
      (√(weightedJ D (p y) (t y) W R.order)*
        (s.stemPrice R.order A/√M)) := by
    filter_upwards [hpLoc,hData,hMomT] with y hpy hy hmt
    let v₀ := κ*u
    have hvb : 0 < v₀ := mul_pos hκ hu
    have hCDF₀ : v₀ ≤ cdf D ((p y:ℝ)/2) := by
      exact (mul_le_mul_of_nonneg_left (by linarith only [hpy.1]) hκ.le).trans
        (geom.cdf _ ⟨by linarith only [hpy.1,hu.le], by linarith only [(p y).property.2]⟩)
    have hSide : 0 ≤ s.side R.order := by
      unfold UpperWeightedScales.side
      positivity [hs.moments]
    have hSideHigh : 0 ≤ s.sideHigh R.order := by
      unfold UpperWeightedScales.sideHigh
      positivity [hs.moments]
    have hHigh : replicaMoment D (t y) W (10*R.order) ≤
        s.sideHigh R.order := (hmt (10*R.order) (by omega)
          (by rw [show 2*(10*R.order) = 20*R.order by ring]; exact hkBig)).1
    have hStem₀ := hStem D hMomentTrial R.cdf hβD' geom.atomless
      (p y) (t y) hpy.2.1 W R.order
      (show 1 ≤ (10:ℕ) by norm_num) hη R.small
      (hηu.trans (by linarith only [hpy.1])) hvb hCDF₀ hSide
      (by positivity : 0 < (z^40)⁻¹) hy.2.2.1 hHigh
    dsimp only at hStem₀
    obtain ⟨Z₁,hZI,hZ,hArm⟩ := hStem₀
    have hlog₀ : 0 ≤ logSize D.N := zero_le_one.trans (upperLogSize_ge_one D.N)
    have hlog' : logSize D.N ≤ z⁻¹ := by simpa [z,hND] using hlog
    have he := upperStemConstant_rate (zero_lt_one.trans setup.hβ)
      (zero_le_one.trans setup.hC) (zero_lt_one.trans_le setup.hQ) hB₀.le hSide hSideHigh
      hvb hz hz₁ hM (short_weighted_clock_root_upper D hn₀ hND hβD' hAD hAz) hlog₀ hlog'
    refine ⟨Z₁,hZI,hZ.trans ?_,hArm⟩
    exact mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)
  have hThermal := upperWeighted_apply D hn s hs hA hND hβD'
    (hρD'.symm ▸ hρr) hHalfR geom rank d₁ d₂ (by rw [hW₁, ← hWR]; exact hWLower) hJe₁
    (hW₂.trans hW₁.symm) hJe₂ (show 0 < ξ from Real.rpow_pos_of_pos hr _) hpMeas hχ₁
    ((hEligible b₁ hB₁).and (hEligible b₂ hB₂)) hBaseRank
    (hpLoc.mono fun _ hp => ⟨(by linarith only [hu.le,hp.1] : u ≤ _),hp.2.2⟩)
    hEnd (hpν.trans hνF) (by rw [hW₁, ← hWR]; exact hData)
    ⟨hP₁',hP₂',short_weighted_secondary D hn₀ hND hβD' hAD hA hAr R.m hE₁,
      short_weighted_secondary D hn₀ hND hβD' hAD hA hAr R.m hE₂⟩ hFour
    (by rw [hW₁, ← hWR]; exact hTr) (by rw [hW₁, ← hWR]; exact hStemCost)
  rw [hW₁, ← hWR] at hThermal
  exact ⟨hThermal.enlarge hTotalAtKDiv, hTr.1.enlarge hTraceAtK⟩

end SKSharp.Short.Proofs
