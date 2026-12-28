module
public import EnergyThermalUpperReceiver
public import EnergyThermalUpperHistoryData
public import EnergyThermalUpperTraces
public import UShortTrialVariance

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Heat.Spine SKSharp.UpperFlank SKSharp.Path SKSharp.Moving
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal BudgetScale LowerTruncation
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem actualUpperHistoryWeightedCosts {X : Type*} [MeasurableSpace X] {β top C Q D₀ : ℝ}
    (hβ : 1 < β) (hTop : top ∈ Ioo (0:ℝ) 1) (hC : 1 ≤ C) (hQ : 1 ≤ Q) (hD₀ : 0 ≤ D₀)
    (B J : ℕ) :
    ∃ I K : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := UpperFlank.width (radius n) A
      let M := clockMass D.N D.β D.ρ
      ∀ Δ : ℝ, CDFControls D top C Δ → pressureWidth D ≤ Δ → Δ ≤ Q*(root n)^40 →
      A ≤ (ell n)^B → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
        ∀ d k : ℕ, 2 ≤ k → Even k → 2*k ≤ J*(d+1) → (d:ℝ)+1 ≤ D₀*(ell n)^(1/3:ℝ) →
        ∀ {ν ζ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure ζ],
          ν ≤ fineMeasure O D v → (∀ᵐ p ∂ν, p ∈ closedBand D top A v) →
          ζ ≤ trimmedMeasure ν W (W/flankFactor A v) →
        ∀ {χ : Measure X} [IsFiniteMeasure χ] {x : X → ℝ} {q : X → Level},
          Measurable x → Measurable q → χ.map x ≤ volume → χ.map q ≤ ζ →
          (∀ᵐ z ∂χ, x z ∈ Ioo 0 (ζ.real univ)) →
          (∀ᵐ z ∂χ, cellIndex W (q z) = cellIndex W (rankMark ζ 0 (x z))) →
        ∀ {a b : Option ℝ}, rankHistoryActive ζ x χ a → rankHistoryActive ζ x χ b →
          let p := rankHistoryMark ζ x q a
          let t := rankHistoryMark ζ x q b
          (∀ᵐ z ∂χ, |(t z:ℝ)-(p z:ℝ)| ≤ √(radius n)) →
          Majorant χ (fun z => weightedJ D (p z) (t z) W k) (Sides.price d I*A^K/M) ∧
          Majorant χ (fun z => ∫ ω, pairProjection D (p z) (t z) W k ω*V D (p z) ω ∂Path.law D)
            (Sides.price d I*A^K/M) := by
  classical
  have hβ₀ := zero_lt_one.trans hβ
  obtain ⟨W₀,κ,C₀,d₀,Q₀,S₀,K₀,hW₀,hκ,hC₀,hd₀,hQ₀,hS₀,hK₀,hGeom⟩ := actualUpperWeightedData hβ
  obtain ⟨W_c,C_c,hW_c,hC_c,hRoot⟩ := trialCenterCDFEnvelope hβ
  obtain ⟨B₀,hB₀,hStem⟩ := upperStemBudget_of_cdf hβ
  have hMom := trial_trimmed_replica_moments hβ hC hQ hTop
  have hBands := trial_history_two_bands (T:=X) hβ hC hQ hTop
  have hScale := trial_window_scales hC hQ hTop B
  let P₀ := ⌈1+6*C⌉₊
  obtain ⟨P,hTrace⟩ := upperStageTrace (X:=X) (Sides.upperCoeff_pos top C) J P₀
  obtain ⟨P₁,hBudget⟩ := trial_list_budget_at (T:=X) (E₀:=4) hβ hTop hC hQ
    (show (1:ℝ) ≤ 1 from le_rfl) hD₀ B 0 J
  let K_c := max 1 (3*C_c)
  let Wstar := max W₀ W_c
  have hK_c : 1 ≤ K_c := le_max_left _ _
  have hWstar : 0 ≤ Wstar := hW₀.le.trans (le_max_left _ _)
  let s : UpperWeightedScales := ⟨β,K_c,κ,C₀,d₀,Q₀,S₀,K₀,Q,C,B₀,momentConstant top C,P,P₁⟩
  have hs : s.Positive := ⟨hβ₀,hK_c,hκ,hC₀,hd₀,hQ₀,hS₀,hK₀,hQ,hC,hB₀,momentConstant_pos top C⟩
  obtain ⟨I,K,hTotal⟩ := s.total_upperSmall hs J
  refine ⟨max I P,max K 6,?_⟩
  filter_upwards [hGeom,hMom,hBands,hScale,hBudget,trialCenter_rankFourth_saved hβ,
    short_weighted_scales hK_c hQ hWstar B,short_weighted_order hD₀ J,eventually_ge_atTop (2:ℕ)]
    with n hnGeom hnMom hnBands hnScale hnBudget hnFourth hnShort hnOrder hn
  intro ρ hρ hHalf O hNode hOrd μ hPen D A W M Δ F hPW hΔ hAmax v hv hv₁ d k hk hkEven hkJ hd
    ν ζ hνFin hζFin hν hνS hζ χ hχFin x q hx hq hxχ hqχ hx₀ hLink a b ha hb p t hGap
  have hn₀ : 0 < n := by omega
  let r := radius n
  let z := root n
  let η := Q*z^40
  let u := s.cutoff A
  let ξ := BudgetScale.threshold n
  have hr := radius_pos hn₀
  have hz := root_pos hn₀
  have hz₁ := root_le hn₀
  have hη : 0 < η := by unfold η; positivity
  have ht := hPen.1
  have hM := clockMass_pos D ht
  have hN : D.N=n := hNode.1
  have hN₀ : 2 ≤ D.N := hN.symm ▸ hn
  have hβD : D.β=β := hNode.2.1
  have hρD : D.ρ=ρ := hNode.2.2.1
  have hAD : D.ρ/hardStart n=A := congrArg (fun y => y/hardStart n) hρD
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos hr)).mpr hρ
  have hA₀ := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hξ : 0 < ξ := Real.rpow_pos_of_pos hr _
  have hu : 0 < u := s.cutoff_pos hs hA
  have hu₁ : u ≤ 1 := by
    unfold u UpperWeightedScales.cutoff
    exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hK_c (one_le_pow₀ hA))
  have huV : 3*C_c*u ≤ v := by
    calc
      _ ≤ K_c*u := mul_le_mul_of_nonneg_right (le_max_right _ _) hu.le
      _ = (A^2)⁻¹ := by
        change K_c*(K_c*A^2)⁻¹ = _
        field_simp [(zero_lt_one.trans_le hK_c).ne',hA₀.ne']
      _ ≤ _ := short_rank_floor hA hv
  have hu_le_v : u ≤ v := (le_mul_of_one_le_left hu.le (by linarith only [hC_c])).trans huV
  obtain ⟨hW,hWOne,hRankW,hEarly,_,_,_⟩ := hnScale A v hA hAmax hv hv₁
  have hw := hr.trans_le hW
  have hFl : 0 < flankFactor A v := by unfold flankFactor; positivity
  have hFD : 0 < fineDensity A v := by unfold fineDensity; positivity
  have hW' : W ≤ r*A := mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hA (show (89/100:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one A)) hr.le
  have hShort : 2*radius n^(1/4000:ℝ) ≤ u ∧ 2*parameter n ≤ u ∧ Wstar *η ≤ u^2 ∧
      η ≤ u ∧ 2*η ≤ A^(-(13/25:ℝ)) ∧ A ≤ z⁻¹ ∧ A*r ≤ 1 ∧ logSize n ≤ z⁻¹ ∧ r ≤ 1/2 := by
    simpa only [u,UpperWeightedScales.cutoff,s,one_div] using hnShort A hA hAmax
  obtain ⟨huCut,hδ,hScaled,hηu,hηtop,hAz,hAr,hlog,hHalfR⟩ := hShort
  have hρr : ρ ≤ r := by
    have he : ρ = (A*r)*r := by
      change ρ=(ρ/r^2*r)*r
      field_simp [hr.ne']
      rw [mul_div_cancel_right₀ _ hr.ne']
    rw [he]
    exact mul_le_of_le_one_left hr.le hAr
  have hρδ : ρ ≤ parameter n^32 := by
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
      (mul_le_mul_of_nonneg_left (hPW.trans hΔ) hWstar)).trans hScaled
  obtain ⟨geom,hCDF⟩ := hnGeom ρ hρ hHalf hρδ O hNode hOrd μ hPen u huCut hu₁ hWW
  have hΔu : W_c*pressureWidth D ≤ u :=
    (((mul_le_mul_of_nonneg_right (le_max_right _ _) hPW₀).trans
      (mul_le_mul_of_nonneg_left (hPW.trans hΔ) hWstar)).trans hScaled).trans
      (pow_le_of_le_one hu.le hu₁ (by decide : 2 ≠ 0))
  have hCDFenv (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : cdf D a ≤ C_c*(a+W_c*pressureWidth D) :=
    ((hRoot n hn ρ hρ hHalf O hNode hOrd μ hPen).2.1 a ha).1
  have hνF : ν ≤ freeMeasure D := hν.trans (fineMeasure_free O D v)
  have hζν : ζ ≤ ν := hζ.trans Measure.restrict_le_self
  by_cases hν₀ : ν = 0
  · have hχ₀ : χ = 0 := by
      have h := (hqχ.trans hζν) univ
      rw [hν₀,Measure.map_apply hq MeasurableSet.univ,preimage_univ] at h
      simpa using h
    subst χ
    constructor <;> exact ⟨fun _ => 0,integrable_const _,
      by simp only [integral_zero]; positivity [Sides.price_pos d (max I P)],by simp⟩
  obtain ⟨l,h,hlh,hBand,hBound⟩ := short_closedBand_enclosure hν₀ hCDF hνS
  have hpMeas : Measurable p := rankHistoryMark_measurable hx hq a
  have htMeas : Measurable t := rankHistoryMark_measurable hx hq b
  have hpζ : χ.map p ≤ ζ := rankHistory_marginal hx hxχ hqχ ha
  have htζ : χ.map t ≤ ζ := rankHistory_marginal hx hxχ hqχ hb
  have hpν := hpζ.trans hζν
  have htν := htζ.trans hζν
  have hχ₁ : χ.real univ ≤ 1 := by
    have h := freeReal_mass D (hqχ.trans (hζν.trans hνF))
    rwa [measureReal_def,Measure.map_apply hq MeasurableSet.univ,preimage_univ,← measureReal_def] at h
  have hDom (f : X → Level) (hf : χ.map f ≤ ν) : χ.map f ≤ ENNReal.ofReal 1 • fineMeasure O D v := by
    simpa only [ENNReal.ofReal_one,one_smul] using hf.trans hν
  have hIn (f : X → Level) (hf : Measurable f) (hfn : χ.map f ≤ ν) : ∀ᵐ z ∂χ, f z ∈ Icc l h :=
    ae_of_ae_map hf.aemeasurable (ae_mono hfn hBound)
  have hAdmit := short_history_admit hw (div_pos hw hFl) hCDF hν hνS hζ
  have hAdmitT := ae_of_ae_map htMeas.aemeasurable (ae_mono htζ hAdmit)
  have hFine := fineMeasure_density (D:=D) hn hNode hρ hEarly hv hRankW hPen
  have hMarg (f : X → Level) (hm : Measurable f) (hf : χ.map f ≤ ν) :
      Delay.Marginal χ (fun z => (f z:ℝ)) (fineDensity A v) := by
    simpa only [one_mul] using
      (list_marginal hm hχ₁ zero_le_one hFD.le hFine (hDom f hf) (hIn f hm hf)).2.2
  have hBV : fineDensity A v ≤ fineDensity A 1 := by unfold fineDensity; gcongr
  have hEnd : Endpoint χ p (fineDensity A 1) := Or.inr ⟨hpMeas,short_marginal_enlarge (hMarg p hpMeas hpν) hBV⟩
  have hpBand : ∀ᵐ z ∂χ, p z ∈ closedBand D top A v := ae_of_ae_map hpMeas.aemeasurable (ae_mono hpν hνS)
  have htBand : ∀ᵐ z ∂χ, t z ∈ closedBand D top A v := ae_of_ae_map htMeas.aemeasurable (ae_mono htν hνS)
  have hpSupp : ∀ᵐ z ∂χ, p z ∈ freeSupport D :=
    ae_of_ae_map hpMeas.aemeasurable (ae_mono (hpν.trans hνF) Measure.support_mem_ae)
  have htSupp : ∀ᵐ z ∂χ, t z ∈ freeSupport D :=
    ae_of_ae_map htMeas.aemeasurable (ae_mono (htν.trans hνF) Measure.support_mem_ae)
  have hk' : k ≤ J*(d+1) := by omega
  have hO₁ := hnOrder d k hk' hd
  have hkBig : ((20*k:ℕ):ℝ) ≤ z⁻¹ := (le_max_left _ _).trans hO₁
  have hk₈ : ((8*k:ℕ):ℝ) ≤ z⁻¹ := (by exact_mod_cast (show 8*k ≤ 20*k by omega) : ((8*k:ℕ):ℝ) ≤ _).trans hkBig
  have hk₄ : ((2*(2*k):ℕ):ℝ) ≤ z⁻¹ := (by exact_mod_cast (show 2*(2*k) ≤ 20*k by omega) : ((2*(2*k):ℕ):ℝ) ≤ _).trans hkBig
  have hkE : ((2*8:ℕ):ℝ) ≤ z⁻¹ := by norm_num; exact (le_max_right _ _).trans hO₁
  have hMom₀ := hnMom ρ hρ hHalf O hNode hOrd μ hPen Δ F hΔ hEarly v hv hv₁ hν hνS hζ
  have hMomP := ae_of_ae_map hpMeas.aemeasurable (ae_mono hpζ hMom₀)
  have hMomT := ae_of_ae_map htMeas.aemeasurable (ae_mono htζ hMom₀)
  have hData : ∀ᵐ y ∂χ, t y ∈ freeSupport D ∧ p y ∈ freeSupport D ∧ replicaMoment D (t y) W (2*k) ≤ s.side k ∧
      ∀ u ∈ ({t y,p y} : Finset Level), replicaMoment D u 1 8 ≤ s.eighth A/M^2 := by
    filter_upwards [hpSupp,htSupp,hMomP,hMomT] with y hps hts hmp hmt
    refine ⟨hts,hps,hmt (2*k) (by omega) hk₄,?_⟩
    intro u hu₀
    rw [Finset.mem_insert,Finset.mem_singleton] at hu₀
    rcases hu₀ with rfl|rfl
    · exact short_weighted_eighth D hn₀ hN hβD hAD hA hw hW' _ (hmt 8 (by norm_num) hkE)
    · exact short_weighted_eighth D hn₀ hN hβD hAD hA hw hW' _ (hmp 8 (by norm_num) hkE)
  have hOne : (1:ℝ) ≤ (1:ℝ)*(ell n)^0 := by simp
  have hK₁ : k-1+1=k := by omega
  have hK₂ : 2*k-1+1=2*k := by omega
  have hBudgetAt (i : ℕ) (hi : i+1 ≤ J*(d+1)) (hEven : Even (i+1)) :=
    hnBudget ρ hρ hHalf O hNode hOrd μ hPen Δ F hΔ hAmax v hv hv₁ i d hi hd hEven
      htMeas hχ₁ zero_le_one hOne hlh hBand (hDom t htν) (hIn t htMeas htν) hAdmitT
  obtain ⟨b₁,d₁,hB₁,hW₁,hJ₁,_,hP₁,hE₁⟩ := hBudgetAt (k-1) (by rwa [hK₁]) (hK₁.symm ▸ hkEven)
  obtain ⟨b₂,d₂,hB₂,hW₂,hJ₂,_,hP₂,hE₂⟩ := hBudgetAt (2*k-1) (by rwa [hK₂]) (hK₂.symm ▸ even_two_mul k)
  have hJe₁ : b₁.j+1=k := (congrArg (fun i : ℕ => i+1) hJ₁).trans hK₁
  have hJe₂ : b₂.j+1=2*k := (congrArg (fun i : ℕ => i+1) hJ₂).trans hK₂
  have hEligible (c : Budget) (hc : c.h=√r) :
      ∀ᵐ z ∂χ, Moving.eligible c (t z) 0 (p z) := by
    filter_upwards [hGap] with y hy
    apply Or.inr
    have hb := abs_le.mp hy
    have he : level (p y:ℝ) = p y := projIcc_of_mem zero_le_one (p y).property
    exact ⟨(level_mono (by rw [hc]; linarith only [hb.2] : (t y:ℝ)-c.h ≤ (p y:ℝ))).trans_eq he,
      he.symm.le.trans (level_mono (by rw [hc]; linarith only [hb.1] : (p y:ℝ) ≤ (t y:ℝ)+c.h))⟩
  have hPair (i j : Option ℝ) (hi : rankHistoryActive ζ x χ i) (hj : rankHistoryActive ζ x χ j) :
      Sides.TwoBands D χ (rankHistoryMark ζ x q i) (rankHistoryMark ζ x q j)
        (2*k) (Sides.windowPrice k (Sides.upperCoeff top C)*W) v (Sides.price d P₀*(1+v/W)) := by
    obtain ⟨m,E,hm,hE,hFull,hLocal⟩ := hnBands ρ hρ hHalf O hNode hOrd μ hPen Δ F hΔ hEarly v hv hv₁ k hk hk₈
      hν hνS hζ hx hq hxχ hqχ hx₀ hLink hi hj
    have hN : 1+6*C ≤ Sides.price d P₀ := (Sides.Small.fixed d (by positivity [hC] : 0 ≤ 1+6*C)).2
    exact ⟨m,E,hm.trans (mul_le_mul_of_nonneg_right hN (by positivity)),hE,hFull,hLocal⟩
  have hTr := hTrace hk hkJ hN₀ ht hw hWOne hA hv hv₁
    (fun f hf => by rcases hf with rfl|rfl; exact hMarg p hpMeas hpν; exact hMarg t htMeas htν)
    (p:=p) (t:=t) (χ:=χ) (fun f hf g hg => by
      rcases hf with rfl|rfl <;> rcases hg with rfl|rfl
      · exact hPair a a ha ha
      · exact hPair a b ha hb
      · exact hPair b a hb ha
      · exact hPair b b hb hb)
  have hpLoc : ∀ᵐ y ∂χ, 2*u ≤ (p y:ℝ) ∧ (p y:ℝ)+2*Δ ≤ top ∧ p y<1 := by
    filter_upwards [hpBand] with y hy
    have hAbove := short_weighted_cutoff_position D (zero_lt_one.trans_le hC_c) hu huV hΔu hCDFenv (p y) hy.1.1
    have hBelow : (p y:ℝ)+A^(-(13/25:ℝ)) ≤ top := hy.2
    have hΔ' : Δ ≤ η := hΔ
    have hTopY : (p y:ℝ)+2*Δ ≤ top := by linarith only [hBelow,hΔ',hηtop]
    exact ⟨hAbove,hTopY,(by linarith only [hTopY,F.width_nonneg,hTop.2] : (p y:ℝ)<1)⟩
  let δ := parameter n
  let rank := thermalRankTest D (parameter_pos hn₀) (parameter_le hn₀) hCDF
  have hBase : ∀ᵐ y ∂χ, rankBump D δ (t y)=0 ∧ rankBump D δ (p y)=0 := by
    filter_upwards [htBand,hpBand] with y hty hpy
    exact ⟨rankBump_zero D (parameter_pos hn₀) (parameter_le hn₀)
      ((min_le_left _ _).trans (hδ.trans (hu_le_v.trans hty.1.1))),
      rankBump_zero D (parameter_pos hn₀) (parameter_le hn₀)
      ((min_le_left _ _).trans (hδ.trans (hu_le_v.trans hpy.1.1)))⟩
  have hFour : rankFourthIntegral D (rankCharge D δ) ≤ 1/M :=
    (hnFourth ρ hρ hρδ O hNode hOrd μ hPen).trans
      (div_le_div_of_nonneg_right (Real.rpow_le_one hr.le (radius_le hn₀) (by norm_num)) hM.le)
  have hMomentTrial : MomentTrial D := ⟨hN₀,hβD.symm ▸ hβ,ht,(native.slope.1 D (trialCenter O) hPen).2⟩
  have hStemCost : ∀ᵐ y ∂χ, StemBudget D (p y) (t y) W k
      (√(weightedJ D (p y) (t y) W k)*(s.stemPrice k A/√M)) := by
    filter_upwards [hpLoc,hData,hMomT] with y hpy hy hmt
    let v₀ := κ*u
    have hvb : 0 < v₀ := mul_pos hκ hu
    have hCDF₀ : v₀ ≤ cdf D ((p y:ℝ)/2) := by
      exact (mul_le_mul_of_nonneg_left (by linarith only [hpy.1]) hκ.le).trans
        (geom.cdf _ ⟨by linarith only [hpy.1,hu.le],by linarith only [(p y).property.2]⟩)
    have hP : 0 ≤ s.side k := by unfold UpperWeightedScales.side; positivity [hs.moments]
    have hR : 0 ≤ s.sideHigh k := by unfold UpperWeightedScales.sideHigh; positivity [hs.moments]
    have hHigh : replicaMoment D (t y) W (10*k) ≤ s.sideHigh k := hmt (10*k) (by omega) (by
      rw [← Nat.mul_assoc,show (2:ℕ)*10=20 by norm_num]
      exact hkBig)
    have hStem₀ := hStem D hMomentTrial F hβD geom.atomless (p y) (t y) hpy.2.1 W k
      (show 1 ≤ (10:ℕ) by norm_num) hη hΔ (hηu.trans (by linarith only [hpy.1]))
      hvb hCDF₀ hP (by positivity : 0 < (z^40)⁻¹) hy.2.2.1 hHigh
    dsimp only at hStem₀
    obtain ⟨Z,hZI,hZ,hArm⟩ := hStem₀
    have hlog₀ : 0 ≤ logSize D.N := (zero_le_one.trans (upperLogSize_ge_one D.N))
    have hlog' : logSize D.N ≤ z⁻¹ := hN.symm ▸ hlog
    have he := upperStemConstant_rate hβ₀ (zero_le_one.trans hC) (zero_lt_one.trans_le hQ) hB₀.le hP hR
      hvb hz hz₁ hM (short_weighted_clock_root_upper D hn₀ hN hβD hAD hAz) hlog₀ hlog'
    refine ⟨Z,hZI,hZ.trans ?_,hArm⟩
    exact mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)
  have hThermal := upperWeighted_apply D hn s hs hA hN hβD (hρD.symm ▸ hρr) hHalfR geom rank
    d₁ d₂ (hW₁.symm ▸ hW) hJe₁ (hW₂.trans hW₁.symm) hJe₂ hξ hpMeas hχ₁
    ((hEligible b₁ hB₁).and (hEligible b₂ hB₂)) hBase
    (hpLoc.mono fun _ hp => ⟨(by linarith only [hu.le,hp.1] : u ≤ _),hp.2.2⟩)
    hEnd (hpν.trans hνF) (hW₁.symm ▸ hData)
    ⟨hP₁,hP₂,short_weighted_secondary D hn₀ hN hβD hAD hA hAr d hE₁,
      short_weighted_secondary D hn₀ hN hβD hAD hA hAr d hE₂⟩ hFour
    (by rw [hW₁]; exact hTr) (hW₁.symm ▸ hStemCost)
  rw [hW₁] at hThermal
  have hScale' (i j : ℕ) (hi : i ≤ max I P) (hj : j ≤ max K 6) :
      Sides.price d i*A^j/M ≤ Sides.price d (max I P)*A^(max K 6)/M := by
    refine div_le_div_of_nonneg_right (mul_le_mul ?_ (pow_le_pow_right₀ hA hj)
      (pow_nonneg hA₀.le _) (Sides.price_pos _ _).le) hM.le
    unfold Sides.price
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hi)
  exact ⟨hThermal.enlarge ((div_le_div_of_nonneg_right (hTotal d k hk' A hA).2 hM.le).trans
    (hScale' I K (le_max_left _ _) (le_max_left _ _))),
    hTr.1.enlarge (hScale' P 6 (le_max_right _ _) (le_max_right _ _))⟩

theorem actualUpperHistoryWeightedJ {X : Type*} [MeasurableSpace X] {β top C Q D₀ : ℝ}
    (hβ : 1 < β) (hTop : top ∈ Ioo (0:ℝ) 1) (hC : 1 ≤ C) (hQ : 1 ≤ Q) (hD₀ : 0 ≤ D₀)
    (B J : ℕ) :
    ∃ I K : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := UpperFlank.width (radius n) A
      let M := clockMass D.N D.β D.ρ
      ∀ Δ : ℝ, CDFControls D top C Δ → pressureWidth D ≤ Δ → Δ ≤ Q*(root n)^40 →
      A ≤ (ell n)^B → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
        ∀ d k : ℕ, 2 ≤ k → Even k → 2*k ≤ J*(d+1) → (d:ℝ)+1 ≤ D₀*(ell n)^(1/3:ℝ) →
        ∀ {ν ζ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure ζ],
          ν ≤ fineMeasure O D v → (∀ᵐ p ∂ν, p ∈ closedBand D top A v) →
          ζ ≤ trimmedMeasure ν W (W/flankFactor A v) →
        ∀ {χ : Measure X} [IsFiniteMeasure χ] {x : X → ℝ} {q : X → Level},
          Measurable x → Measurable q → χ.map x ≤ volume → χ.map q ≤ ζ →
          (∀ᵐ z ∂χ, x z ∈ Ioo 0 (ζ.real univ)) →
          (∀ᵐ z ∂χ, cellIndex W (q z) = cellIndex W (rankMark ζ 0 (x z))) →
        ∀ {a b : Option ℝ}, rankHistoryActive ζ x χ a → rankHistoryActive ζ x χ b →
          let p := rankHistoryMark ζ x q a
          let t := rankHistoryMark ζ x q b
          (∀ᵐ z ∂χ, |(t z:ℝ)-(p z:ℝ)| ≤ √(radius n)) →
          Majorant χ (fun z => weightedJ D (p z) (t z) W k) (Sides.price d I*A^K/M) := by
  obtain ⟨I,K,h⟩ := actualUpperHistoryWeightedCosts (X:=X) hβ hTop hC hQ hD₀ B J
  refine ⟨I,K,h.mono ?_⟩
  intro n hn ρ hρ hHalf O hNode hOrd μ hPen D A W M Δ F hPW hΔ hAmax v hv hv₁ d k hk hkEven hkJ hd
    ν ζ _ _ hν hνS hζ χ _ x q hx hq hxχ hqχ hx₀ hLink a b ha hb p t hGap
  exact (hn ρ hρ hHalf O hNode hOrd μ hPen Δ F hPW hΔ hAmax v hv hv₁ d k hk hkEven hkJ hd
    hν hνS hζ hx hq hxχ hqχ hx₀ hLink ha hb hGap).1

end
end SKSharp.Energy
