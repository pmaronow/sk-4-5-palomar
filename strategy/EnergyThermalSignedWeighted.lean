module
public import EnergyThermalSignedWeights

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Path SKSharp.Moving SKSharp.LowerFork
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

theorem signedStageWeightedCosts {β η M₀ A₀ : ℝ} (hβ : 1 < β) (J : Core β)
    (hη : 0 < η) (hbuf : 2*η ≤ J.c-J.a) (hm : ShapeBound M₀) (hA₀ : 0 < A₀) (J₀ : ℕ) :
    ∃ I : ℕ, ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      let r := radius n
      let L := r*b^4
      let R := r/b^3
      ∀ D : Trial, D.N=n → D.β=β → D.ρ=r^2 → D.s=(r^4/b^10)/β →
      ∀ σ : Fin (countTiles J L) → Bool,
        Formula D.profile (J.spreadCDF D.s R) (tileLeft J L) L (1/b^11) σ →
        defect D ≤ A₀*R^2 →
      ∀ d k : ℕ, 2 ≤ k → Even k → 2*k ≤ J₀*(d+1) →
        (∀ i<d, r^10 < 1/(2:ℝ)^(i^3)) →
      ∀ {χ : Measure ℝ} [IsFiniteMeasure χ], χ ≤ volume →
        (∀ᵐ x ∂χ, x ∈ retainedRegion D J (tileLeft J L) L r η) →
      ∀ {u W a w : ℝ}, Sides.Stage r d u W → Sides.Stage r d a w →
      Majorant χ (fun x => weightedJ D (translatedMark u x) (translatedMark a x) w k)
        (Sides.price d I*r^3) ∧
      Majorant χ (fun x => ∫ ω, pairProjection D (translatedMark u x) (translatedMark a x) w k ω*
        V D (translatedMark u x) ω ∂Path.law D) (Sides.price d I*r^3) := by
  classical
  let v := J.a/2
  have hv : 0 < v := half_pos J.start
  have hv₁ : v ≤ 1 := by
    unfold v
    linarith only [J.width,J.interior.trans J.top.2]
  obtain ⟨B,_,hPrep⟩ := prepare hβ J hm hA₀
  obtain ⟨A,C,d₀,Q,S,K,H,hA,hC,hd₀,hQ,hS,hK,hH,hGeo⟩ := signedThermalData_eventually hβ J hm hA₀ hv hv₁
  obtain ⟨H₀,hH₀,hMom⟩ := signedStageMoments_eventually hβ J hη
  obtain ⟨C₀,hC₀,hSupp⟩ := signedStageSupport_eventually hβ J hη
  obtain ⟨P,hTrace⟩ := signedStageTrace_eventually hβ J hη J₀
  obtain ⟨P₀,H_B,_,hBudget⟩ := retained_translated_budget (A:=4) hβ J hη hbuf J₀
  obtain ⟨δ,v₀,K₀,hδ,hv₀,hK₀,hStem⟩ := signedStemBudget hβ J
  obtain ⟨C₄,hC₄,hFourth⟩ := signed_replica_fourth hβ J
  let s : SignedWeightedScales := ⟨β,v,A,C,d₀,Q,S,K,C₀,K₀,v₀,H₀,C₄*(A₀+1)*β^2,P,P₀⟩
  have hs : s.Positive := ⟨hv,hA,hC,hd₀,hQ,hS,hK,hC₀,hK₀,hv₀,hH₀,
    mul_pos (mul_pos hC₄ (by linarith only [hA₀])) (sq_pos_of_pos (zero_lt_one.trans hβ))⟩
  have hSmall := (s.total_stageSmall hs J₀).div_const (sq_nonneg β)
  obtain ⟨I,hI⟩ := hSmall
  refine ⟨max I P,?_⟩
  filter_upwards [hPrep,hGeo,eventually_ge_atTop (1:ℝ)] with b hbPrep hbGeo hb
  filter_upwards [hbPrep,hbGeo,hMom,hSupp,hTrace,hBudget,hFourth A₀,Sides.fits_eventually hη,
    LowerChain.scheduled_floor_eventually hβ hδ J.start,eventually_ge_atTop (2:ℕ),
    smallRadius.eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with n hnPrep hnGeo hnMom hnSupp hnTrace hnBudget hnFourth hnFit hnFloor hn hnHalf
  dsimp only at hnPrep hnGeo ⊢
  intro D hN hDB hDρ hFloor σ hf hDef d k hk hkEven hkJ hDepth χ _ hχ hS u W a w hp ht
  let r := radius n
  let M := clockMass D.N D.β D.ρ
  let R := r/b^3
  let p := translatedMark u
  let t := translatedMark a
  let ξ := BudgetScale.threshold n
  have hn₀ : 0 < n := by omega
  have hN₀ : 2 ≤ D.N := hN.symm ▸ hn
  have hr := radius_pos hn₀
  have hvD : 0 < D.ρ := hDρ.symm ▸ sq_pos_of_pos hr
  have hM := clockMass_pos D hvD
  have hξ : 0 < ξ := Real.rpow_pos_of_pos hr _
  have hFit := hnFit d hDepth
  have hχ₁ := retainedMeasure_mass hη.le hχ hS
  have hρ : M = β^2/r^3 := signed_clockMass_eq hn₀ hN hDB hDρ
  obtain ⟨dsg,_,_,_,_⟩ := hnPrep D hN hDB hDρ hFloor
  have geom := hnGeo D hN hDB hDρ hFloor σ hf hDef
  have hRr : R ≤ r := div_le_self hr.le (one_le_pow₀ hb)
  have hDef' : defect D ≤ A₀*r^2 := hDef.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dsg.spread.le hRr 2) hA₀.le)
  have hFloor' : D.s ≤ δ*J.a := hFloor.symm ▸ hnFloor b hb
  obtain ⟨hDom,hsP⟩ := hnSupp b hb dsg hf hFloor hFit hχ hS hp
  obtain ⟨_,hsT⟩ := hnSupp b hb dsg hf hFloor hFit hχ hS ht
  have hMom {x a w : ℝ} (hx : x ∈ retainedRegion D J (tileLeft J (r*b^4)) (r*b^4) r η)
      (hS : Sides.Stage r d a w) (i : ℕ) (hi : 2 ≤ i) :=
    hnMom b hb dsg hf hN hDρ hFloor hFit hx hS i hi
  have hTr := hnTrace b hb dsg hf hN hDρ hFloor d k hk hkJ hDepth hχ hS hp ht
  have hQk : k-1+1=k := by omega
  have hQk₂ : 2*k-1+1=2*k := by omega
  have hk' : k ≤ J₀*(d+1) := by omega
  obtain ⟨hShift,hBase,hStep⟩ := hnBudget (k-1) d (by rwa [hQk]) (hQk.symm ▸ hkEven)
    hDepth b hb dsg hf hN hDρ hFloor hχ hS
  obtain ⟨_,hBase₂,hStep₂⟩ := hnBudget (2*k-1) d (by rwa [hQk₂])
    (hQk₂.symm ▸ (show Even (2*k) from even_two_mul k))
    hDepth b hb dsg hf hN hDρ hFloor hχ hS
  let Good (j : ℕ) (u W : ℝ) := ∃ c : Budget,
    c.Valid D χ (translatedMark u) ∧ c.h = √r ∧ c.w = W ∧ c.j = j ∧
    c.R = (H_B*((j:ℝ)+1)^7)^(j+1) ∧ primary c ξ ≤ Sides.price d P₀ ∧
    secondary c ξ ≤ r^(4*((d:ℝ)+1))
  obtain ⟨b₁,d₁,hB₁,hW₁,hK₁,_,hP₁,hE₁⟩ := signedStage_good (Good:=Good (k-1)) ht hBase hStep
  obtain ⟨b₂,d₂,hB₂,hW₂,hK₂,_,hP₂,hE₂⟩ := signedStage_good (Good:=Good (2*k-1)) ht hBase₂ hStep₂
  have hw : r ≤ w := (ht.admissible hr hFit).1
  have hu₀ : 0 ≤ u := (hp.admissible hr hFit).2.1
  have ha₀ : 0 ≤ a := (ht.admissible hr hFit).2.1
  have hu₁ : u ≤ √r := (signedStage_shift_le hr.le hp).trans hShift
  have ha₁ : a ≤ √r := (signedStage_shift_le hr.le ht).trans hShift
  have hCut : ∀ᵐ x ∂χ, Moving.eligible b₁ (t x) 0 (p x) ∧ Moving.eligible b₂ (t x) 0 (p x) := by
    filter_upwards [hS] with x hx
    have htx := Ioc_subset_Icc_self (ht.support hr hη hFit hx)
    exact ⟨translatedMark_eligible ha₀ hu₀ (hB₁.symm ▸ ha₁) (hB₁.symm ▸ hu₁) htx,
      translatedMark_eligible ha₀ hu₀ (hB₂.symm ▸ ha₁) (hB₂.symm ▸ hu₁) htx⟩
  have hData : ∀ᵐ x ∂χ, t x ∈ freeSupport D ∧ p x ∈ freeSupport D ∧
      replicaMoment D (t x) w (2*k) ≤ s.side k ∧
      ∀ q ∈ ({t x,p x} : Finset Level), replicaMoment D q 1 8 ≤ s.eighth d/M^2 := by
    filter_upwards [hS,hsP,hsT] with x hx hpx htx
    refine ⟨htx.1,hpx.1,(hMom hx ht (2*k) (by omega)).1,?_⟩
    intro q hq
    rw [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl
    · exact signedStage_eighth_rate hn₀ s hN hDB hDρ _ (hMom hx ht 8 (by norm_num)).2
    · exact signedStage_eighth_rate hn₀ s hN hDB hDρ _ (hMom hx hp 8 (by norm_num)).2
  have hFour : rankFourthIntegral D (fun _ => 1) ≤ s.fourth/M :=
    signedStage_fourth_rate hn₀ hN hDB hDρ hC₄.le hDef'
      (hnFourth b hb dsg hf hN hDρ hFloor hRr hDef')
  have hScale : Sides.price d P*radius n^3 = s.trace d/clockMass D.N D.β D.ρ := by
    change Sides.price d P*r^3 = s.trace d/M
    rw [hρ]
    unfold SignedWeightedScales.trace s
    field_simp [hr.ne',(zero_lt_one.trans hβ).ne']
  have hStem' : ∀ᵐ x ∂χ, StemBudget D (p x) (t x) w k
      (√(weightedJ D (p x) (t x) w k)*(s.stemPrice k/√M)) := by
    filter_upwards [hsP,hData] with x hpx hdx
    have hP₀ : 0 ≤ s.side k := by unfold SignedWeightedScales.side s; positivity
    have hJ := (replicaMoment_jensen D (t x) w k).trans (Real.sqrt_le_sqrt hdx.2.2.1)
    have hh : (∫ ω, Path.sidePair D (t x) w (2*k) ω ∂Path.law D) ≤ (√(s.side k))^2 := by
      rw [sidePair_integral_eq_replicaMoment D hN₀ hvD,Real.sq_sqrt hP₀]
      exact hdx.2.2.1
    exact signedStage_stem_rate D hN₀ hvD s hs (p x) (t x) w k hJ
      (hStem dsg hf hN hn hDρ hFloor' (p x) (t x) hpx.2 w k _ (Real.sqrt_nonneg _) hh)
  have hpv : ∀ᵐ x ∂χ, s.cutoff ≤ (p x:ℝ) ∧ p x < 1 := hsP.mono fun _ hx =>
    ⟨(show J.a/2 ≤ J.a by linarith only [J.start]).trans hx.2.1,hx.2.2.trans_lt (J.interior.trans J.top.2)⟩
  have hK₁' : b₁.j+1=k := (congrArg (fun i : ℕ => i+1) hK₁).trans hQk
  have hK₂' : b₂.j+1=2*k := (congrArg (fun i : ℕ => i+1) hK₂).trans hQk₂
  have hEnd : Endpoint χ p 1 := Or.inr ⟨translatedMark_measurable u,hp.marginal hr hη hFit hχ hS⟩
  have hE := signedWeighted_apply D hn s hs hN hDB hDρ hnHalf (by positivity : 0 ≤ H*√r) geom
    d₁ d₂ (hW₁.symm ▸ hw) hK₁' (hW₂.trans hW₁.symm) hK₂' hξ (translatedMark_measurable u) hχ₁ hCut
    hpv hEnd hDom (hW₁.symm ▸ hData)
    ⟨hP₁,hP₂,signedStage_secondary_rate hn₀ hN hDB hDρ d hE₁,signedStage_secondary_rate hn₀ hN hDB hDρ d hE₂⟩
    hFour (by rw [hW₁]; simpa only [← hScale] using hTr)
    (hW₁.symm ▸ hStem')
  rw [hW₁] at hE
  have hMono (i : ℕ) (hi : i ≤ max I P) : Sides.price d i*r^3 ≤ Sides.price d (max I P)*r^3 := by
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le 3)
    unfold Sides.price
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hi)
  refine ⟨hE.enlarge ?_,hTr.1.enlarge (hMono P (le_max_right _ _))⟩
  have hNum : s.total d k/β^2 ≤ Sides.price d I := (hI d k hk').2
  change s.total d k/M ≤ Sides.price d (max I P)*r^3
  rw [hρ,show s.total d k/(β^2/r^3)= (s.total d k/β^2)*r^3 by
    rw [div_div_eq_mul_div]
    ring]
  exact (mul_le_mul_of_nonneg_right hNum (pow_nonneg hr.le 3)).trans (hMono I (le_max_left _ _))

theorem signedStageWeightedJ {β η M₀ A₀ : ℝ} (hβ : 1 < β) (J : Core β)
    (hη : 0 < η) (hbuf : 2*η ≤ J.c-J.a) (hm : ShapeBound M₀) (hA₀ : 0 < A₀) (J₀ : ℕ) :
    ∃ I : ℕ, ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      let r := radius n
      let L := r*b^4
      let R := r/b^3
      ∀ D : Trial, D.N=n → D.β=β → D.ρ=r^2 → D.s=(r^4/b^10)/β →
      ∀ σ : Fin (countTiles J L) → Bool,
        Formula D.profile (J.spreadCDF D.s R) (tileLeft J L) L (1/b^11) σ →
        defect D ≤ A₀*R^2 →
      ∀ d k : ℕ, 2 ≤ k → Even k → 2*k ≤ J₀*(d+1) →
        (∀ i<d, r^10 < 1/(2:ℝ)^(i^3)) →
      ∀ {χ : Measure ℝ} [IsFiniteMeasure χ], χ ≤ volume →
        (∀ᵐ x ∂χ, x ∈ retainedRegion D J (tileLeft J L) L r η) →
      ∀ {u W a w : ℝ}, Sides.Stage r d u W → Sides.Stage r d a w →
      Majorant χ (fun x => weightedJ D (translatedMark u x) (translatedMark a x) w k)
        (Sides.price d I*r^3) := by
  obtain ⟨I,h⟩ := signedStageWeightedCosts hβ J hη hbuf hm hA₀ J₀
  refine ⟨I,h.mono fun b hb => hb.mono ?_⟩
  intro n hn r L R D hN hDB hDρ hFloor σ hf hDef d k hk hkEven hkJ hDepth χ _ hχ hS u W a w hp ht
  exact (hn D hN hDB hDρ hFloor σ hf hDef d k hk hkEven hkJ hDepth hχ hS hp ht).1

end
end SKSharp.Energy
