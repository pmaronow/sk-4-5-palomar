module
public import SX.Short.Statements.Budget

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.UpperFlank SKSharp.Path SKSharp.BudgetScale
open SKSharp.Heat.Spine SKSharp.Energy
open scoped ENNReal Classical

private theorem shortBudget_of_local_moments_order {T : Type*} [MeasurableSpace T]
    {H D₀ A C c : ℝ} (hH : 0 < H) (hD₀ : 0 ≤ D₀) (hC : 1 ≤ C) (hc : 0 < c)
    (J p : ℕ) :
    ∃ P : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ j d : ℕ, j+1 ≤ J*(d+1) → ((d:ℝ)+1) ≤ D₀*(ell n)^(1/3:ℝ) →
      ∀ {D : Trial} {χ : Measure T} [IsFiniteMeasure χ] {f : T → Level}
        {W L v K E : ℝ},
        2 ≤ D.N → 0 < D.ρ → Measurable f → radius n ≤ W → 0 < v → 0 ≤ K →
        c/(radius n)^3 ≤ clockMass D.N D.β D.ρ →
        (∀ᵐ z ∂χ, (f z:ℝ)+Real.sqrt (radius n) ≤ 1) →
        (∀ᵐ z ∂χ, v ≤ cdf D (f z)) →
        Even (j+1) → Delay.Marginal χ (fun z => (f z:ℝ)) L →
        χ.map f ≤ ENNReal.ofReal K • freeMeasure D →
        L ≤ C*(ell n)^p → v⁻¹ ≤ C*(ell n)^p → K ≤ C*(ell n)^p →
        E ≤ C*(ell n)^p*(radius n)^3 →
        MomentBound (law D) (2*order n+2) (collect χ f (innovation D)) E →
        (∀ᵐ z ∂χ, ∀ k : ℕ, 2 ≤ k →
          MomentBound (law D) k (fun ω => Y D (f z) ω/W) (H*(k:ℝ)^7) ∧
            replicaMoment D (f z) W k ≤ (H*(k:ℝ)^7)^k) →
        ∃ a : Budget, a.Valid D χ f ∧ a.h = Real.sqrt (radius n) ∧ a.w = W ∧
          a.j = j ∧ a.m = order n ∧ a.R = (H*((j:ℝ)+1)^7)^(j+1) ∧
          Moving.primary a (threshold n) ≤ (2:ℝ)^(P*(d+1)^2) ∧
          Moving.secondary a (threshold n) ≤ (radius n)^(A*((d:ℝ)+1)) := by
  obtain ⟨P,hP⟩ := sharp_primary hH.le J
  let T₀ := max (12*(J:ℝ)*D₀) (3*(2*(J:ℝ)*D₀+21))
  let B₀ := max 1 (H*T₀^7)
  have hB₀ : 1 ≤ B₀ := le_max_left _ _
  refine ⟨P,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),
    budgetEnvelope_eventually (A:=A) (Nat.cast_nonneg (α:=ℝ) J) hD₀ hC hB₀ hc p 21]
    with n hn hnEnv
  intro j d hj hd D χ hχ f W L v K E hN hρ hf hW hv hK hMass hHead hCDF hEven hMarginal
    hDom hL hV hK' hE hInnovation hMoment
  let m := order n
  let l := BudgetScale.cutoff n
  let B := B₀*(ell n)^21
  let R := (H*((j:ℝ)+1)^7)^(j+1)
  have hJ : (j:ℝ)+1 ≤ (J:ℝ)*((d:ℝ)+1) := by exact_mod_cast hj
  have hJ₂ : 2 ≤ j+1 := by obtain ⟨s,hs⟩ := hEven; omega
  have hP₂ : 2 ≤ 2*((j+1)*(2*m+2)) := Nat.le_mul_of_pos_right 2
    (Nat.mul_pos (by omega) (by omega))
  have hL₂ : 2 ≤ l := by
    have h : (2:ℝ) ≤ (l:ℝ) := by linarith only [(cutoff_bounds hn).1,ell_ge_one hn]
    exact_mod_cast h
  have hH₂ : 2 ≤ (2*j+l)*(m+1) :=
    (hL₂.trans (Nat.le_add_left _ _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨_,_,hScore,hHigh⟩ := orderEnvelope hn (Nat.cast_nonneg (α:=ℝ) J) hD₀ hJ hd
  have hCoarse (k : ℕ) (hk : (k:ℝ) ≤ T₀*(ell n)^3) : H*(k:ℝ)^7 ≤ B := by
    calc
      _ ≤ H*(T₀*(ell n)^3)^7 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hk _) hH.le
      _ = (H*T₀^7)*(ell n)^21 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (pow_nonneg (zero_le_one.trans (ell_ge_one hn)) _)
  have hScoreB : H*((2*((j+1)*(2*m+2)):ℕ):ℝ)^7 ≤ B := hCoarse _
    (hScore.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_le_one.trans (ell_ge_one hn)) _)))
  have hHighB : H*((((2*j+l)*(m+1)):ℕ):ℝ)^7 ≤ B := hCoarse _
    (hHigh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg (zero_le_one.trans (ell_ge_one hn)) _)))
  have hLocal : ∀ᵐ z ∂χ,
      MomentBound (law D) (2*((j+1)*(2*m+2))) (fun ω => Y D (f z) ω/W) B ∧
      replicaMoment D (f z) W (2*((j+1)*(2*m+2))) ≤ B^(2*((j+1)*(2*m+2))) ∧
      MomentBound (law D) ((2*j+l)*(m+1)) (fun ω => Y D (f z) ω/W) B := by
    filter_upwards [hMoment] with z hz
    obtain ⟨hS,hR⟩ := hz _ hP₂
    exact ⟨hS.enlarge hScoreB, hR.trans (pow_le_pow_left₀ hS.nonneg hScoreB _),
      (hz _ hH₂).1.enlarge hHighB⟩
  have hMean : (∫ z, ∫ ω, |Y D (f z) ω/W|^(j+1) ∂law D ∂χ) ≤ R := by
    calc
      _ ≤ ∫ _ : T, R ∂χ := integral_mono_of_nonneg
        (.of_forall fun _ => integral_nonneg fun _ => by positivity) (integrable_const _)
        (hMoment.mono fun _ hz => by simpa only [R,Nat.cast_add,Nat.cast_one] using
          (hz _ hJ₂).1.bound)
      _ ≤ R := by
        rw [integral_const,smul_eq_mul]
        exact mul_le_of_le_one_left (by positivity) hMarginal.mass
  obtain ⟨hB,hv₀,hClock,hOrder,hPri,hSec⟩ :=
    hnEnv j d hJ hd W L v K E R hW hMarginal.bound hv hK hInnovation.nonneg hL hV hK' hE
  have hW' : (root n)^100 ≤ W := by rwa [root_pow]
  have hMass' : c/(root n)^300 ≤ clockMass D.N D.β D.ρ := by
    rw [show (300:ℕ)=100*3 by decide,pow_mul,root_pow]
    exact hMass
  have hHead' : ∀ᵐ z ∂χ, (f z:ℝ)+(root n)^50 ≤ 1 := by rwa [root_sqrt]
  have h := balanced_valid hN hρ hf (root_pos hn) hB hW' hv₀ hc hMass' hClock hOrder
    hHead' hCDF hEven hMarginal hK hDom hInnovation
    (hLocal.mono fun _ hz => hz.1) (hLocal.mono fun _ hz => hz.2.1)
    (hLocal.mono fun _ hz => hz.2.2) hMean
  let a := balanced (root n) W L B v K E R (order n) j (BudgetScale.cutoff n)
  exact ⟨a,h,root_sqrt n,rfl,rfl,rfl,rfl,hPri.trans (hP hj),hSec⟩

private theorem shortTrialListBudgetAtOrder {T : Type*} [MeasurableSpace T]
    {β S D₀ E₀ top C Q : ℝ} (hβ : 1 < β) (hTop : top ∈ Ioo (0:ℝ) 1)
    (hC : 1 ≤ C) (hQ : 1 ≤ Q) (hS : 1 ≤ S) (hD₀ : 0 ≤ D₀) (B p J : ℕ) :
    ∃ P : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := UpperFlank.width (radius n) A
      ∀ Δ : ℝ, CDFControls D top C Δ → Δ ≤ Q*(root n)^40 →
      A ≤ (ell n)^B → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
        ∀ j d : ℕ, j+1 ≤ J*(d+1) → (d:ℝ)+1 ≤ D₀*(ell n)^(1/3:ℝ) →
        Even (j+1) →
        ∀ {χ : Measure T} [IsFiniteMeasure χ] {f : T → Level} {a b : Level} {U : ℝ},
          Measurable f → χ.real univ ≤ 1 → 0 ≤ U → U ≤ S*(ell n)^p → a ≤ b →
          BandCell D top A v a b → χ.map f ≤ ENNReal.ofReal U • fineMeasure O D v →
          (∀ᵐ z ∂χ, f z ∈ Icc a b) →
          (∀ᵐ z ∂χ, ∃ (ζ : Measure Level) (a' b' : Level),
            ζ ≤ fineMeasure O D v ∧ (∀ᵐ y ∂ζ, y ∈ Icc a' b') ∧
            (b':ℝ)-a' ≤ W ∧ BandCell D top A v a' b' ∧
            2*(W/flankFactor A v) < ζ.real univ ∧ f z ∈ trimmedCore ζ (W/flankFactor A v)) →
          ∃ e : Budget, e.Valid D χ f ∧ e.h = Real.sqrt (radius n) ∧ e.w = W ∧
            e.j = j ∧ e.m = order n ∧ e.R = (momentConstant top C*((j:ℝ)+1)^7)^(j+1) ∧
            Moving.primary e (threshold n) ≤ (2:ℝ)^(P*(d+1)^2) ∧
            Moving.secondary e (threshold n) ≤ (radius n)^(E₀*((d:ℝ)+1)) := by
  have hChains := trial_chain_windows_at hβ hTop hC hQ B
  let H := momentConstant top C
  have hH := momentConstant_pos top C
  let Z₀ := listEnvelope C S
  let p₀ := listExponent B p
  let C₀ := 17324*Z₀^10
  have hZ₀ := listEnvelope_ge_one hC hS
  have hC₀Z : Z₀ ≤ C₀ := by
    exact ((by simpa only [pow_one] using
      (pow_le_pow_right₀ hZ₀ (by decide : (1:ℕ) ≤ 10))) : Z₀ ≤ Z₀^10).trans
      (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hZ₀) _) (by norm_num))
  have hC₀ := hZ₀.trans hC₀Z
  have hβ₀ := zero_lt_one.trans hβ
  obtain ⟨P,hBudget⟩ := shortBudget_of_local_moments_order (T:=T) (A:=E₀) hH hD₀ hC₀
    (sq_pos_of_pos hβ₀) J (10*p₀)
  refine ⟨P,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hChains,hBudget,list_order_eventually,
    trial_window_scales hC hQ hTop B] with n hn hnChain hnBudget hnOrder hnScales
  intro ρ hρ hρ' O hO hOrd μ hPen
  dsimp only
  intro Δ F hΔ hA' v hv hv₁ j d hj hd hEven χ hχ f a b U hf hMass hU hU' hab hBand hDom hSupp hAdmit
  let D := atProfile O μ
  let A := ρ/hardStart n
  let W := UpperFlank.width (radius n) A
  let K := fineDensity A v
  let L := U*K
  let o := 2*order n
  let k : ℝ := (o:ℝ)+2
  let η := cutoff C A v k
  let M := clockMass D.N D.β D.ρ
  let Z := Z₀*(ell n)^p₀
  have hn₀ : 0 < n := by omega
  have hr := radius_pos hn₀
  have hA : 1 ≤ A := (one_le_div (pow_pos hr 2)).mpr hρ
  have hA₀ := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hN : D.N = n := hO.1
  have hβD : D.β = β := hO.2.1
  have hAD : D.ρ/hardStart n = A := congrArg (fun t => t/hardStart n) hO.2.2.1
  have hĶ : 0 < K := by unfold K fineDensity; positivity
  have hF₀ : 0 < flankFactor A v := mul_pos (Real.rpow_pos_of_pos hA₀ _) hv₀
  obtain ⟨hW,_,hHead,hCut,hChain⟩ := hnChain ρ hρ hρ' O hO hOrd μ hPen Δ F hΔ hA' v hv hv₁
  obtain ⟨_,_,hRank,hEarly,_,_,_⟩ := hnScales A v hA hA' hv hv₁
  have hD := fineMeasure_density (D:=D) hn hO hρ hEarly hv hRank hPen
  obtain ⟨hDomF,hDomL,hMarginal⟩ := list_marginal hf hMass hU hĶ.le hD hDom hSupp
  have hk : 1 ≤ k := by unfold k; linarith only [Nat.cast_nonneg (α:=ℝ) o]
  have hη := cutoff_pos (zero_lt_one.trans_le hC) hA₀ hv₀ (zero_lt_one.trans_le hk)
  have hL₀ : 0 ≤ L := mul_nonneg hU hĶ.le
  have hM : β^2/(radius n)^3 ≤ M := by
    dsimp [M]
    rw [physical_clockMass hn₀ hN,hβD,hAD]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hA)
      (pow_nonneg hr.le _)
  have hM' : M⁻¹ ≤ (radius n)^3 := by
    have hu : 1/(radius n)^3 ≤ clockMass D.N D.β D.ρ :=
      (div_le_div_of_nonneg_right (one_le_pow₀ hβ.le) (pow_nonneg hr.le _)).trans hM
    exact (inv_anti₀ (one_div_pos.mpr (pow_pos hr _)) hu).trans_eq
      (by rw [one_div,inv_inv])
  have hLocal : ∀ᵐ z ∂χ, ∀ s : ℕ, 2 ≤ s →
      MomentBound (law D) s (fun ω => Y D (f z) ω/W) (H*(s:ℝ)^7) ∧
        replicaMoment D (f z) W s ≤ (H*(s:ℝ)^7)^s := by
    filter_upwards [hAdmit] with z hz
    obtain ⟨ζ,a',b',hζ,hs,hLen,hBand',hTrim,hCore⟩ := hz
    have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
    have : IsFiniteMeasure ζ := isFiniteMeasure_of_le _ (hζ.trans (fineMeasure_free O D v))
    obtain ⟨chain,hc,hClock,hPrice⟩ := hChain hζ hs hLen hBand' hTrim
    exact hc.normalized_moments hn₀ hW hĶ hF₀ hClock hPrice hCore
  have hHead' : ∀ᵐ z ∂χ, (f z:ℝ)+Real.sqrt (radius n) ≤ 1 := by
    filter_upwards [hSupp] with z hz
    have hTop' := hBand.belowTop
    have hB : (f z:ℝ) ≤ b := hz.2
    have hPositive : 0 ≤ A^(-(13/25:ℝ)) := Real.rpow_nonneg hA₀.le _
    linarith only [hHead,hB,hTop',hPositive]
  have hCDF : ∀ᵐ z ∂χ, v ≤ cdf D (f z) :=
    hSupp.mono fun _ hz => hBand.floor.trans (Paper.parisiCDF_monotone _ hz.1)
  obtain ⟨hZ,hZK,hZU,hZL,hZV,hZη⟩ := listEnvelope_bounds hn₀ hC hS hA hA' hv hv₁ hU hU'
  let E := L*M⁻¹*Energy.globalEnergyPrice η v o
  have hI : MomentBound (law D) (2*order n+2) (collect χ f (innovation D)) E :=
    band_collect_innovation (hN.symm ▸ hn) hPen.1 F hBand hA hv₀ hv₁ hab o
      (hCut k hk hnOrder).2 hf hL₀ hDomL
  have hEnergy : E ≤ C₀*(ell n)^(10*p₀)*(radius n)^3 := by
    have hGlobal := globalPrice_le hη hv₀ hZ hZη hZV o hZK
    calc
      E ≤ Z*(radius n)^3*(17324*Z^9) := by
        unfold E
        exact mul_le_mul (mul_le_mul hZL hM' (inv_nonneg.mpr (Energy.clockMass_pos D hPen.1).le)
          (zero_le_one.trans hZ)) hGlobal (by
          unfold Energy.globalEnergyPrice Energy.smallWindowEnergyPrice
          positivity) (by positivity)
      _ = C₀*(ell n)^(10*p₀)*(radius n)^3 := by
        unfold C₀ Z
        rw [Nat.mul_comm 10 p₀,pow_mul]
        ring
  have hℓ := ell_ge_one hn₀
  have hBig : Z ≤ C₀*(ell n)^(10*p₀) := mul_le_mul hC₀Z
    (pow_le_pow_right₀ hℓ (by omega)) (pow_nonneg (zero_le_one.trans hℓ) _)
    (zero_le_one.trans hC₀)
  obtain ⟨e,he,hm,hh,hw,hj,hR,hP,hE⟩ := hnBudget j d hj hd (hN.symm ▸ hn) hPen.1 hf hW hv₀ hU hM hHead' hCDF hEven
    hMarginal hDomF (hZL.trans hBig) (hZV.trans hBig) (hZU.trans hBig) hEnergy hI hLocal
  exact ⟨e,he,hm,hh,hw,hj,hR,hP,hE⟩

public theorem ShortBigData : SKSharp.ShortBigDataStatement := by
  intro Z _ s
  obtain ⟨P,hBudget⟩ := shortTrialListBudgetAtOrder (T:=Z) (S:=1) (D₀:=12) (E₀:=12)
    (β:=s.β) (top:=s.top) (C:=s.C) (Q:=s.Q) s.beta s.interior s.c s.q
    (by norm_num) (by norm_num) s.B 0 24
  obtain ⟨P₀,hZeroBudget⟩ := shortBudget_of_local_moments_order (T:=Z)
    (H:=momentConstant s.top s.C) (D₀:=12) (A:=12) (C:=1) (c:=s.β^2)
    (momentConstant_pos s.top s.C) (by norm_num) (by norm_num) (by positivity [s.beta])
    24 (2*s.B)
  let K : ℕ := max P P₀
  filter_upwards [eventually_ge_atTop K] with k hk
  filter_upwards [eventually_ge_atTop (2:ℕ),hBudget,hZeroBudget,
    trial_window_scales s.c s.q s.interior s.B,
    root_small_multiple (A:=17280/(s.β^2)) (p:=7) (by positivity [s.beta]),
    polylog_to_root (A:=1728) (by norm_num) 3]
    with n hn hnBudget hnZero hnScales hnClock hnRootOrder
  intro x hkA
  unfold ShortCase.BigData
  intro χ hχ t ht hmap m hm e he hEven heBound
  have hn₀ : 0 < n := by omega
  have hN : x.D.N = n := x.time.1
  have hρD : x.D.ρ = x.ρ := x.time.2.2.1
  have hβD : x.D.β = s.β := x.time.2.1
  obtain ⟨hA16,hClockGeom,hMassGeom,hTrim,hDens,hNear,hClosed,hRank⟩ := x.geometry
  have hA : 1 ≤ x.A := (by norm_num : (1:ℝ) ≤ 16).trans hA16
  have hAmax : x.A ≤ (ell n)^s.B := by
    change x.O.ρ / hardStart x.O.N ≤ (ell n)^s.B
    exact x.poly
  have hCaseA : x.ρ / hardStart n = x.A := by
    calc
      x.ρ / hardStart n = x.D.ρ / hardStart n := by rw [← hρD]
      _ = x.D.ρ / hardStart x.D.N := by
        exact (congrArg (fun q : ℕ => x.D.ρ / hardStart q) hN).symm
      _ = x.A := rfl
  have hWidthCase : UpperFlank.width (radius n) (x.ρ / hardStart n) = x.W := by
    rw [hCaseA]
    change UpperFlank.width (radius n) x.A = UpperFlank.width (radius x.D.N) x.A
    exact (congrArg (fun q : ℕ => UpperFlank.width (radius q) x.A) hN).symm
  have hAmaxCase : x.ρ / hardStart n ≤ (ell n)^s.B := by
    rw [hCaseA]
    exact hAmax
  obtain ⟨hWlo,hWle,hRankW,hEarly,_,_,_⟩ := hnScales x.A x.v hA hAmax x.high x.band
  have hW : radius n ≤ x.W := by simpa only [ShortCase.W,ShortCase.r,hN] using hWlo
  have hWpos : 0 < x.W := (radius_pos hn₀).trans_le hW
  have hCont : Continuous (fun q : Level => cdf x.D q) := hMassGeom.2.2.2.1
  have hηFine : x.η₀ ≤ fineMeasure x.O x.D x.v :=
    hTrim.trans (Measure.restrict_le_self.trans (baseBand_le x.O x.D s.top x.A x.i).1)
  have hηFree : x.η₀ ≤ freeMeasure x.D := hηFine.trans (fineMeasure_free x.O x.D x.v)
  have hηDens : x.η₀ ≤ ENNReal.ofReal (fineDensity x.A x.v) • levelLength := hDens
  have hDepth : (m:ℝ)+1 ≤ 12*(ell n)^(1/3:ℝ) := by
    have hd := shortResponseDepth_size hn₀
    have hm' : m ≤ shortResponseDepth n := by
      simpa only [ShortCase.d,hN] using hm
    have hmR : (m:ℝ) ≤ (shortResponseDepth n:ℝ) := by exact_mod_cast hm'
    have h1 : (1:ℝ) ≤ (ell n)^(1/3:ℝ) :=
      Real.one_le_rpow (ell_ge_one hn₀) (by norm_num)
    linarith
  have hIndex : e ≤ 24*(m+1) := by omega
  have hJ : e-1+1 ≤ 24*(m+1) := by omega
  have hjEven : Even ((e-1)+1) := by
    have he' : e-1+1=e := by omega
    simpa only [he'] using hEven
  have hMeasT : Measurable t := ht
  have hMapMass : χ.map t ≤ x.η₀ := hmap
  have hηD : x.η₀ ≤ fineMeasure x.O x.D x.v := hηFine
  have hUdom : χ.map t ≤ ENNReal.ofReal 1 • fineMeasure x.O x.D x.v := by
    simpa only [ENNReal.ofReal_one,one_smul] using hMapMass.trans hηFine
  have hMassChi : χ.real univ ≤ 1 := by
    have h := freeReal_mass x.D (hMapMass.trans hηFree)
    rwa [measureReal_def,Measure.map_apply ht MeasurableSet.univ,preimage_univ,
      ← measureReal_def] at h
  have hGeomBand : ∀ᵐ q ∂x.η₀, q ∈ closedBand x.D s.top x.A x.v :=
    hClosed.mono (fun _ hq => hq.1)
  have hGeomTrim : x.η₀ ≤ trimmedMeasure (baseBand x.O x.D s.top x.A x.i)
      x.W (x.W/flankFactor x.A x.v) := hTrim
  have hNuFine : baseBand x.O x.D s.top x.A x.i ≤ fineMeasure x.O x.D x.v :=
    (baseBand_le x.O x.D s.top x.A x.i).1
  have hNuBand : ∀ᵐ q ∂baseBand x.O x.D s.top x.A x.i,
      q ∈ closedBand x.D s.top x.A x.v := baseBand_ae x.O x.D s.top x.A x.i hCont
  have hxv : 0 < x.v := SKUpper.Geometry.bandValue_pos x.D x.i
  have hFlank : 0 < flankFactor x.A x.v :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _) hxv
  have hAdmit : ∀ᵐ z ∂χ, ∃ (ζ : Measure Level) (a' b' : Level),
      ζ ≤ fineMeasure x.O x.D x.v ∧ (∀ᵐ y ∂ζ, y ∈ Icc a' b') ∧
      (b':ℝ)-a' ≤ x.W ∧ BandCell x.D s.top x.A x.v a' b' ∧
      2*(x.W/flankFactor x.A x.v) < ζ.real univ ∧
      t z ∈ trimmedCore ζ (x.W/flankFactor x.A x.v) := by
    let _ := freeMeasure_finite_reserve x.D
    let _ : IsFiniteMeasure (baseBand x.O x.D s.top x.A x.i) :=
      isFiniteMeasure_of_le _ (hNuFine.trans (fineMeasure_free x.O x.D x.v))
    have hBaseAdmit := short_history_admit hWpos (div_pos hWpos hFlank) hCont
      hNuFine hNuBand hGeomTrim
    exact ae_of_ae_map ht.aemeasurable (ae_mono hMapMass hBaseAdmit)
  have hIntv : 1 ≤ (1:ℝ)*(ell n)^0 := by simp
  have hTopΔ : s.Cw*pressureWidth x.D ≤ s.Q*(root n)^40 := x.delta
  have hHighCase : (x.ρ/hardStart n)^(-(501/500:ℝ)) ≤ x.v := by
    have hOρ : x.O.ρ = x.ρ := x.time.2.2.1
    have hON : x.O.N = n := x.time.1
    have h := x.high
    simp only [hOρ,hON] at h
    exact h
  have hBudgetAt := hnBudget x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty
    (s.Cw*pressureWidth x.D) x.controls hTopΔ hAmaxCase x.v hHighCase x.band
  dsimp only [ShortCase.D,ShortCase.A,ShortCase.W,ShortCase.v] at hBudgetAt
  by_cases hχzero : χ = 0
  · subst χ
    let v₀ := max (root n) x.v
    have hv₀ : 0 < v₀ := by dsimp [v₀]; positivity
    have hRootV : root n ≤ v₀ := le_max_left _ _
    have hVinv : v₀⁻¹ ≤ (ell n)^(2*s.B) := by
      have hvx : 0 < x.v := SKUpper.Geometry.bandValue_pos x.D x.i
      have hvxInv : x.v⁻¹ ≤ x.A^(501/500:ℝ) := by
        have haux : (x.A^(501/500:ℝ))⁻¹ ≤ x.v := by
          rw [← Real.rpow_neg (zero_lt_one.trans_le hA).le]
          exact x.high
        have hh := inv_anti₀ (inv_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _)) haux
        rwa [inv_inv] at hh
      have hExp : x.A^(501/500:ℝ) ≤ x.A^2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
      have hA2 : x.A^2 ≤ (ell n)^(2*s.B) := by
        calc
          _ ≤ ((ell n)^s.B)^2 := pow_le_pow_left₀ (zero_le_one.trans hA) hAmax 2
          _ = _ := by
            rw [← pow_mul, Nat.mul_comm]
      have hInvMax : v₀⁻¹ ≤ x.v⁻¹ := by
        dsimp [v₀]
        exact inv_anti₀ hvx (le_max_right _ _)
      exact hInvMax.trans (hvxInv.trans (hExp.trans hA2))
    have hDom0 : (0:Measure Z).map t ≤ ENNReal.ofReal 0 • freeMeasure x.D := by simp
    have hMarginal0 : Delay.Marginal (0:Measure Z) (fun z => (t z:ℝ)) 0 := by
      refine ⟨(measurable_subtype_coe.comp ht).aemeasurable, by simp, le_rfl, ?_⟩
      simp
    have hCollect0 : collect (0:Measure Z) t (innovation x.D) = fun _ => (0:ℝ) := by
      funext ω
      simp [collect]
    have hInnovation0 : MomentBound (law x.D) (2*order n+2)
        (collect (0:Measure Z) t (innovation x.D)) 0 := by
      rw [hCollect0]
      exact ⟨MemLp.zero, le_rfl, by simp⟩
    have hMoment0 : ∀ᵐ z ∂(0:Measure Z), ∀ q : ℕ, 2 ≤ q →
        MomentBound (law x.D) q (fun ω => Y x.D (t z) ω/x.W)
          (momentConstant s.top s.C*(q:ℝ)^7) ∧
          replicaMoment x.D (t z) x.W q ≤ (momentConstant s.top s.C*(q:ℝ)^7)^q := by
      simp
    have hρpos : 0 < x.D.ρ := by
      have hhs : 0 < hardStart n := by
        unfold hardStart endpointWidth
        exact pow_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn₀) _) 2
      rw [hρD]
      exact lt_of_lt_of_le hhs x.hρ
    have hAD : x.D.ρ/hardStart n = x.A := by
      dsimp only [ShortCase.A]
      rw [hN]
    have hMass0 : (s.β^2)/(radius n)^3 ≤ clockMass x.D.N x.D.β x.D.ρ := by
      rw [physical_clockMass hn₀ hN,hβD,hAD]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hA)
        (pow_nonneg (radius_pos hn₀).le _)
    have hOrder0 : ((((e-1+1)*(2*order n+2)):ℕ):ℝ) ≤ (root n)⁻¹ := by
      have hJr : (((e-1:ℕ):ℝ)+1) ≤ (24:ℝ)*((m:ℝ)+1) := by exact_mod_cast hJ
      have hOrd := orderEnvelope hn₀ (by norm_num : (0:ℝ) ≤ 24) (by norm_num : (0:ℝ) ≤ 12)
        hJr hDepth
      calc
        _ ≤ (6*24*12)*(ell n)^3 := by
          simpa only [show e-1+1=e by omega,show (6:ℝ)*24*12=1728 by norm_num] using hOrd.2.1
        _ = 1728*(ell n)^3 := by norm_num
        _ ≤ (root n)⁻¹ := hnRootOrder
    have hClock0 : (17280/(s.β^2))*(root n)^7 ≤ 1 := hnClock
    have hDsize : 2 ≤ x.D.N := by rw [hN]; exact hn
    have hEllPow : 0 ≤ (ell n)^(2*s.B) :=
      pow_nonneg ((zero_le_one.trans (ell_ge_one hn₀))) _
    have hZero := hnZero (e-1) m hJ hDepth (D:=x.D) (χ:=0) (f:=t)
      (W:=x.W) (L:=0) (v:=v₀) (K:=0) (E:=0)
      hDsize hρpos ht hW hv₀ (by norm_num) hMass0 (by simp) (by simp) hjEven
      hMarginal0 hDom0 (by simpa only [one_mul] using hEllPow)
      (by simpa only [one_mul] using hVinv)
      (by simpa only [one_mul] using hEllPow)
      (by
        calc
          0 ≤ (ell n)^(2*s.B)*(radius n)^3 := mul_nonneg hEllPow (pow_nonneg (radius_pos hn₀).le _)
          _ = 1*(ell n)^(2*s.B)*(radius n)^3 := by ring)
      hInnovation0 hMoment0
    obtain ⟨b,hb,hh,hw,hj,hbm,hR,hPri,hSec⟩ := hZero
    refine ⟨b,threshold n,Real.rpow_pos_of_pos (radius_pos hn₀) _,hb,?_,hw,?_,?_,?_⟩
    · simpa only [ShortCase.r,hN] using hh
    · calc
        b.j+1 = (e-1)+1 := by rw [hj]
        _ = e := by omega
    · have hPk : P₀ ≤ k := le_trans (Nat.le_max_right _ _) hk
      have hExp : P₀*(m+1)^2 ≤ k*(m+1)^2 := Nat.mul_le_mul_right _ hPk
      have hPrice : (2:ℝ)^(P₀*(m+1)^2) ≤ Sides.price m k := by
        unfold Sides.price
        exact pow_le_pow_right₀ (by norm_num) hExp
      exact hPri.trans hPrice
    · have hr := radius_pos hn₀
      have hr₁ := radius_le hn₀
      have hExp : (12:ℝ) ≤ 12*((m:ℝ)+1) := by
        have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
        nlinarith
      have hsec' : Moving.secondary b (threshold n) ≤ (radius n)^(12:ℝ) := by
        calc
          _ ≤ (radius n)^(12*((m:ℝ)+1)) := hSec
          _ ≤ (radius n)^(12:ℝ) := Real.rpow_le_rpow_of_exponent_ge hr hr₁ hExp
      have hpow : (radius n)^(12:ℝ) = (radius n)^12 := by
        norm_num [Real.rpow_natCast]
      simpa only [ShortCase.r,hN] using hsec'.trans hpow.le
  · have hν : χ.map t ≠ 0 := by
      intro hz
      apply hχzero
      have hmass : (χ.map t) univ = 0 := by simp [hz]
      rw [Measure.map_apply ht MeasurableSet.univ,preimage_univ] at hmass
      apply Measure.ext
      intro E hE
      apply le_antisymm
      · calc
          χ E ≤ χ univ := measure_mono (subset_univ E)
          _ = 0 := hmass
      · exact bot_le
    obtain ⟨a,b,hab,hBand,hSupport⟩ := short_closedBand_enclosure hν hCont
      (ae_mono hMapMass hGeomBand)
    have hSupp : ∀ᵐ z ∂χ, t z ∈ Icc a b :=
      (ae_map_iff ht.aemeasurable measurableSet_Icc).mp hSupport
    have hBandCase : BandCell x.D s.top (x.ρ/hardStart n) x.v a b := by
      simpa only [ShortCase.A,hρD,hN] using hBand
    have hAdmitCase := hAdmit
    have hAdmitCase' : ∀ᵐ z ∂χ, ∃ (ζ : Measure Level) (a' b' : Level),
        ζ ≤ fineMeasure x.O x.D x.v ∧ (∀ᵐ y ∂ζ, y ∈ Icc a' b') ∧
        (b':ℝ)-a' ≤ UpperFlank.width (radius n) (x.ρ/hardStart n) ∧
        BandCell x.D s.top (x.ρ/hardStart n) x.v a' b' ∧
        2*(UpperFlank.width (radius n) (x.ρ/hardStart n)/flankFactor (x.ρ/hardStart n) x.v) < ζ.real univ ∧
        t z ∈ trimmedCore ζ (UpperFlank.width (radius n) (x.ρ/hardStart n)/flankFactor (x.ρ/hardStart n) x.v) := by
      simpa only [ShortCase.A,ShortCase.W,ShortCase.r,ShortCase.v,hρD,hN] using hAdmitCase
    have hBudgetAt' := hBudgetAt (e-1) m hJ hDepth hjEven ht hMassChi
      (by norm_num) hIntv hab hBandCase hUdom hSupp hAdmitCase'
    obtain ⟨b,hb,hh,hw,hj,hbm,hR,hPri,hSec⟩ := hBudgetAt'
    refine ⟨b,threshold n,Real.rpow_pos_of_pos (radius_pos hn₀) _,hb,?_,?_,?_,?_,?_⟩
    · simpa only [ShortCase.r,hN] using hh
    · simpa only [hWidthCase] using hw
    · calc
        b.j+1 = (e-1)+1 := by rw [hj]
        _ = e := by omega
    · have hPk : P ≤ k := le_trans (Nat.le_max_left _ _) hk
      have hExp : P*(m+1)^2 ≤ k*(m+1)^2 := Nat.mul_le_mul_right _ hPk
      have hPrice : (2:ℝ)^(P*(m+1)^2) ≤ Sides.price m k := by
        unfold Sides.price
        exact pow_le_pow_right₀ (by norm_num) hExp
      exact hPri.trans hPrice
    · have hr := radius_pos hn₀
      have hr₁ := radius_le hn₀
      have hExp : (12:ℝ) ≤ 12*((m:ℝ)+1) := by
        have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
        nlinarith
      have hsec' : Moving.secondary b (threshold n) ≤ (radius n)^(12:ℝ) := by
        calc
          _ ≤ (radius n)^(12*((m:ℝ)+1)) := hSec
          _ ≤ (radius n)^(12:ℝ) := Real.rpow_le_rpow_of_exponent_ge hr hr₁ hExp
      have hpow : (radius n)^(12:ℝ) = (radius n)^12 := by
        norm_num [Real.rpow_natCast]
      simpa only [ShortCase.r,hN] using hsec'.trans hpow.le

end SKSharp.Short.Proofs
