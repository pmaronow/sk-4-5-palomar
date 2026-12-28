module
public import ULinkedRankBands
public import UShortRankFamilyEnergy
public import ULongWindowPrepared

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.BudgetScale
set_option maxHeartbeats 930000
set_option backward.isDefEq.respectTransparency false

theorem rankHistoryMark_measurable {T : Type*} [MeasurableSpace T]
    {ζ : Measure Level} [IsFiniteMeasure ζ] {x : T → ℝ} {q : T → Level}
    (hx : Measurable x) (hq : Measurable q) (s : Option ℝ) : Measurable (rankHistoryMark ζ x q s) := by
  cases s with
  | none => exact hq
  | some s => exact (rankMark_measurable ζ s).comp hx

theorem history_pair_cover {T : Type*} [MeasurableSpace T]
    {D : Trial} {ν ζ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure ζ]
    {χ : Measure T} {x : T → ℝ} {q : T → Level} {W m top C A v Δ : ℝ}
    (hx : Measurable x) (hq : Measurable q) (hχ : χ.map x ≤ volume) (hqζ : χ.map q ≤ ζ)
    (hx₀ : ∀ᵐ z ∂χ, x z ∈ Ioo 0 (ζ.real univ))
    (hLink : ∀ᵐ z ∂χ, cellIndex W (q z) = cellIndex W (rankMark ζ 0 (x z)))
    (hW : 0 < W) (hm : 0 < m) (hv : 0 < v) (hΔ : Δ ≤ v)
    (F : CDFControls D top C Δ) (hCDF : Continuous (fun p : Level => cdf D p))
    (hν : ∀ᵐ p ∂ν, p ∈ closedBand D top A v) (hζ : ζ ≤ trimmedMeasure ν W m)
    {s t : Option ℝ} (hs : rankHistoryActive ζ x χ s) (ht : rankHistoryActive ζ x χ t) :
    ∃ (M : ℕ) (E : Fin M → Set T), (M:ℝ) ≤ (1+6*C)*(1+v/W) ∧
      (∀ i, MeasurableSet (E i)) ∧ (∀ᵐ z ∂χ, ∃ i, z ∈ E i) ∧
      ∀ i, ∃ a b : TrimCell D ν W m top A v, ∀ z ∈ E i,
        rankHistoryMark ζ x q s z ∈ trimmedCore (cellLaw ν W a.index) m ∧
        rankHistoryMark ζ x q t z ∈ trimmedCore (cellLaw ν W b.index) m := by
  have hZero : ∀ᵐ z ∂χ, x z+(0:ℝ) ∈ Ioo 0 (ζ.real univ) := by simpa only [add_zero] using hx₀
  cases s with
  | none =>
    cases t with
    | none =>
      obtain ⟨M,E,hM,hE,hC,hF⟩ := linked_rank_cover hx hq hχ hx₀ hZero hLink hW hm hv hΔ F hCDF hν hζ hqζ
      exact ⟨M,E,hM,hE,hC,fun i => by
        obtain ⟨a,_,ha⟩ := hF i
        exact ⟨a,a,fun z hz => ⟨(ha z hz).1,(ha z hz).1⟩⟩⟩
    | some t =>
      exact linked_rank_cover hx hq hχ hx₀ ht hLink hW hm hv hΔ F hCDF hν hζ hqζ
  | some s =>
    cases t with
    | none =>
      obtain ⟨M,E,hM,hE,hC,hF⟩ := linked_rank_cover hx hq hχ hx₀ hs hLink hW hm hv hΔ F hCDF hν hζ hqζ
      exact ⟨M,E,hM,hE,hC,fun i => by
        obtain ⟨a,b,ha⟩ := hF i
        exact ⟨b,a,fun z hz => (ha z hz).symm⟩⟩
    | some t =>
      exact rank_pair_cover hx hχ hs ht hW hm hv hΔ F hCDF hν hζ

private theorem trimmed_band_at_order {D : Trial} {ζ : Measure Level} {a b : Level} {W F K v top C : ℝ}
    {d : Flank.Chain D W 4} (g : ChainCell d ζ a b (W/F) K)
    (hf : v ≤ cdf D a) (hK : 0 < K) (hF : 0 < F)
    (hClock : ∀ i, (1/8:ℝ)/(2:ℝ)^i ≤ elapsedClock D (d.r i) (d.r (i+1))*W^2)
    {k : ℕ} (hP : d.Prices (8*k-2) ((1024*energyConstant (tailConstant top C))*(((8*k-2:ℕ):ℝ)+2)^7))
    (hk : 2 ≤ k) :
    Sides.Band D (trimmedCore ζ (W/F)) (2*k) (Sides.windowPrice k (Sides.upperCoeff top C)*W) v := by
  have ho : 8*k-2+2 = 8*k := by omega
  have ho' : ((8*k-2:ℕ):ℝ)+2 = 8*(k:ℝ) := by exact_mod_cast ho
  have hCost : (1024*energyConstant (tailConstant top C))*(((8*k-2:ℕ):ℝ)+2)^7 ≤
      131072*energyConstant (tailConstant top C)*(((2*k)*2:ℕ):ℝ)^7 := by
    rw [ho']
    push_cast
    exact le_of_eq (by ring)
  have h₀ : (1/16:ℝ)/W^2 ≤ elapsedClock D (d.r 0) (d.r 1) := by
    apply (div_le_iff₀ (pow_pos d.active 2)).mpr
    exact (by norm_num : (1/16:ℝ) ≤ (1/8)/(2:ℝ)^0).trans (hClock 0)
  have h₁ : (1/16:ℝ)/W^2 ≤ elapsedClock D (d.r 1) (d.r 2) := by
    apply (div_le_iff₀ (pow_pos d.active 2)).mpr
    exact (by norm_num : (1/16:ℝ) ≤ (1/8)/(2:ℝ)^1).trans (hClock 1)
  have hg := g.right_gap (div_pos d.active hF) hK
  obtain ⟨hdisp,hwin⟩ := Sides.chain_window hP (by norm_num)
    (mul_nonneg (by norm_num) (energyConstant_pos _).le) (by norm_num)
    (g.leftNested 0) (g.leftNested 1) (hg 0) (hg 1) h₀ h₁ hk (by omega) hCost
  have he : Icc (d.l 0) (d.r 0) = trimmedCore ζ (W/F) := by
    rw [g.left,g.right,show trim (W/F) 0 = W/F by simp [trim]]
    rfl
  rw [← he]
  exact ⟨(d.frame 0).size,(d.frame 0).active,fun _ ha =>
    hf.trans (Paper.parisiCDF_monotone _ ((g.cell 0).1.1.trans ha.1)),
    ⟨_,_,(d.frame 0).ordered,Subset.rfl,hdisp⟩,hwin⟩

theorem trial_history_two_bands {T : Type*} [MeasurableSpace T] {β top C Q : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C) (hQ : 1 ≤ Q) (hTop : top ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := width (radius n) A
      ∀ Δ : ℝ, CDFControls D top C Δ → Δ ≤ Q*(root n)^40 →
      A ≤ radius n^(-(7/20:ℝ)) → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
        ∀ k : ℕ, 2 ≤ k → ((8*k:ℕ):ℝ) ≤ (root n)⁻¹ →
        ∀ {ν ζ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure ζ],
          ν ≤ fineMeasure O D v → (∀ᵐ p ∂ν, p ∈ closedBand D top A v) →
          ζ ≤ trimmedMeasure ν W (W/flankFactor A v) →
          ∀ {χ : Measure T} {x : T → ℝ} {q : T → Level},
            Measurable x → Measurable q → χ.map x ≤ volume → χ.map q ≤ ζ →
            (∀ᵐ z ∂χ, x z ∈ Ioo 0 (ζ.real univ)) →
            (∀ᵐ z ∂χ, cellIndex W (q z) = cellIndex W (rankMark ζ 0 (x z))) →
            ∀ {s t : Option ℝ}, rankHistoryActive ζ x χ s → rankHistoryActive ζ x χ t →
            Sides.TwoBands D χ (rankHistoryMark ζ x q s) (rankHistoryMark ζ x q t)
              (2*k) (Sides.windowPrice k (Sides.upperCoeff top C)*W) v ((1+6*C)*(1+v/W)) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),long_trial_chain_windows hβ hC hQ hTop] with n hn hnChain
  intro ρ hρ hρ' O hO hOrd μ hPen D A W Δ F hΔ' hScale v hv hv₁ k hk hk₀ ν ζ hνFin hζFin hν hνBand hζ
    χ x q hx hq hχ hqζ hx₀ hLink s t hs ht
  let m := W/flankFactor A v
  have hn₀ : 0 < n := by omega
  have hr := radius_pos hn₀
  have hA : 1 ≤ A := (one_le_div (pow_pos hr 2)).mpr hρ
  have hA₀ := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hFl : 0 < flankFactor A v := by unfold flankFactor; positivity
  have hK : 0 < fineDensity A v := by unfold fineDensity; positivity
  have hN : D.N = n := hO.1
  have hρO : hardStart O.N ≤ O.ρ := by simpa only [hO.1,hO.2.2.1] using hρ
  have hρD : D.ρ ≤ 1/2 := hO.2.2.1.symm ▸ hρ'
  have hCDF := (trialCenterClock O D hρO (hN.symm ▸ hn) hρD hPen).2.2.2.2.1
  obtain ⟨hW,_,_,hCut,hChain⟩ := hnChain ρ hρ hρ' O hO hOrd μ hPen Δ F hΔ' hScale v hv hv₁
  have hW₀ := hr.trans_le hW
  have hk₁ : 1 ≤ ((8*k:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 8*k)
  have hΔ : Δ ≤ v := (hCut _ hk₁ hk₀).2.trans (longWindowCutoff_bounds hC hA hv₀.le hv₁ hk₁).2.2.2
  obtain ⟨M,E,hM,hMeas,hCover,hCells⟩ := history_pair_cover hx hq hχ hqζ hx₀ hLink
    hW₀ (div_pos hW₀ hFl) hv₀ hΔ F hCDF hνBand hζ hs ht
  have hBand (s : TrimCell D ν W m top A v) :
      Sides.Band D (trimmedCore (cellLaw ν W s.index) m) (2*k)
        (Sides.windowPrice k (Sides.upperCoeff top C)*W) v := by
    have : IsFiniteMeasure (cellLaw ν W s.index) := isFiniteMeasure_of_le _ (cellLaw_le ν W s.index)
    obtain ⟨d,hd,hClock,hPrice⟩ := hChain ((cellLaw_le ν W s.index).trans hν)
      s.support s.length s.band s.mass
    have ho : (8*k-2:ℕ)+2 = 8*k := by omega
    have he : ((8*k-2:ℕ):ℝ)+2 = ((8*k:ℕ):ℝ) := by exact_mod_cast ho
    have ho' : ((8*k-2:ℕ):ℝ)+2 ≤ (root n)⁻¹ := he.le.trans hk₀
    exact trimmed_band_at_order hd s.band.floor hK hFl hClock (hPrice _ ho') hk
  refine ⟨M,E,hM,hMeas,hCover,?_⟩
  intro i
  obtain ⟨s,t,hI⟩ := hCells i
  exact ⟨_,_,hBand s,hBand t,(ae_restrict_mem (hMeas i)).mono hI⟩

end
end SKSharp.UpperFlank
