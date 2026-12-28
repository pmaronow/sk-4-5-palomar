module
public import EnergyThermalSideInput
public import MovingAverage
public import MovingPay
public import EnergySpineTrialRead

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Spine SKSharp.Heat.CompactShape SKSharp.Path SKSharp.Moving
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 840000
set_option backward.isDefEq.respectTransparency false

theorem average_product_abs {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Finset ι} {n d : ℕ} {B : ℝ} {F : Ω → ℝ} {x : ι → Ω → ℝ} {g : ι → ℝ}
    (hB : 0 ≤ B) (hF : Integrable F P)
    (h : ∀ᵐ ω ∂P, |F ω| ≤ B*∏ i ∈ s, (1+|x i ω|)^d)
    (hx : ∀ i ∈ s, Integrable (fun ω => |x i ω|^n) P)
    (hg : ∀ i ∈ s, (∫ ω, |x i ω|^n ∂P) ≤ g i) (hn : d*s.card ≤ n) :
    |∫ ω, F ω ∂P| ≤ (B*2^n)*(1+∑ i ∈ s,g i) := by
  let S := fun ω => ∑ i ∈ s, |x i ω|^n
  have hS : Integrable S P := integrable_finsetSum s hx
  have hBig := ((integrable_const (1:ℝ)).add hS).const_mul (B*2^n)
  have hPt : ∀ᵐ ω ∂P, |F ω| ≤ (B*2^n)*(1+S ω) := h.mono fun ω hω =>
    hω.trans ((mul_le_mul_of_nonneg_left (prod_moment (fun i => x i ω) hn) hB).trans_eq
      (mul_assoc _ _ _).symm)
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hF.abs hBig hPt).trans ?_)
  change (∫ ω, (B*2^n)*(1+S ω) ∂P) ≤ _
  rw [integral_const_mul,integral_add (integrable_const _) hS,integral_const,probReal_univ,one_smul]
  unfold S
  rw [integral_finsetSum _ hx]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum hg)) (by positivity)

theorem rawSpine_word_average (D : Trial) {O : Type} {ι : Type*} (S : Spine O)
    (ω : Path.Point D) (f : SideOutcome D.N S → ℝ) (x : ι → SideOutcome D.N S → ℝ)
    {s : Finset ι} {n d : ℕ} {B : ℝ} {g : ι → ℝ}
    (hB : 0 ≤ B) (hn : 2*d*s.card ≤ n)
    (h : ∀ z, |f z| ≤ B*∏ i ∈ s, (1+|x i z|)^d)
    (hg : ∀ i ∈ s, (∫ z, |x i z|^n ∂S.trialSideKernel D ω) ≤ g i) :
    |∫ z, f z ∂S.trialSideKernel D ω| ≤ (B*2^n)*(1+∑ i ∈ s,g i) ∧
    (∫ z, f z ∂S.trialSideKernel D ω)^2 ≤ (B^2*2^n)*(1+∑ i ∈ s,g i) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := S.trialSideKernel_markov D
  have hd : d*s.card ≤ n := (Nat.mul_le_mul_right s.card (by omega : d ≤ 2*d)).trans hn
  exact ⟨average_product_abs hB Integrable.of_finite (.of_forall h) (fun _ _ => Integrable.of_finite) hg hd,
    average_product Integrable.of_finite (.of_forall h) (fun _ _ => Integrable.of_finite) hg hn⟩

variable {X : Type*} [MeasurableSpace X] {χ : Measure X}

theorem pairProjection_memLp_top (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p q : Level) (w : ℝ) (k : ℕ) :
    MemLp (pairProjection D p q w k) ⊤ (Path.law D) := by
  obtain ⟨_,h,_,_⟩ := sidePair_projected_square_le D hN ht (min p q) q w k
  exact h.ae_eq (pairProjection_eq_cut D hN ht p q w k).symm

theorem pairCovariance_pay (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p q : X → Level) (w : ℝ) (k : ℕ) {B : ℝ}
    (h : Majorant χ (fun z => weightedJ D (p z) (q z) w k) B) :
    Pay (Path.law D) χ (fun z => pairProjection D (p z) (q z) w k)
      (fun z ω => Path.covarianceForm D (p z) (Path.x D (p z) ω) ω) B := by
  exact ⟨.of_forall fun z =>
    ((pairProjection_memLp_top D hN ht (p z) (q z) w k).fun_mul
      (covarianceForm_mean_memLp_top D hN ht (p z))).integrable le_top,h⟩

theorem covariance_pay_one (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : X → Level) {B : ℝ} (h : Majorant χ (fun z => SKUpper.longitudinal D (p z)) B) :
    Pay (Path.law D) χ (fun _ _ => 1)
      (fun z ω => Path.covarianceForm D (p z) (Path.x D (p z) ω) ω) B := by
  refine ⟨.of_forall fun z => ?_,h.mono (.of_forall fun z => ?_)⟩
  · simpa only [one_mul] using (covarianceForm_longitudinal D hN ht (p z)).1
  · simp only [one_mul,(covarianceForm_longitudinal D hN ht (p z)).2.2,le_rfl]

theorem pairTrace_pay (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p q : X → Level) (w : ℝ) (k : ℕ) {B : ℝ}
    (h : Majorant χ (fun z => ∫ ω, pairProjection D (p z) (q z) w k ω*V D (p z) ω ∂Path.law D) B) :
    Pay (Path.law D) χ (fun z => pairProjection D (p z) (q z) w k) (fun z => V D (p z)) B :=
  ⟨.of_forall fun z => ((pairProjection_memLp_top D hN ht (p z) (q z) w k).fun_mul
    (V_memLp_top D hN ht (p z))).integrable le_top,h⟩

theorem trace_pay_one (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : X → Level) {B : ℝ}
    (h : Majorant χ (fun z => ∫ ω, V D (p z) ω ∂Path.law D) B) :
    Pay (Path.law D) χ (fun _ _ => 1) (fun z => V D (p z)) B :=
  ⟨.of_forall (fun z => by simpa only [one_mul] using (V_memLp_top D hN ht (p z)).integrable le_top),
    by simpa only [one_mul] using h⟩

theorem rawSpine_word_pay (D : Trial) {O : Type} {ι : Type*} {s : Finset ι} {n d : ℕ}
    (S : X → Spine O) (p : X → Level) (q : ι → X → Level) (w : ι → ℝ)
    (f : (z : X) → Path.Point D → SideOutcome D.N (S z) → ℝ) (x : ι → (z : X) → SideOutcome D.N (S z) → ℝ)
    {B C : ℝ} (hB : 0 ≤ B) (hn : 2*d*s.card ≤ n)
    (hF : ∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, ∀ y, |f z ω y| ≤ B*∏ i ∈ s, (1+|x i z y|)^d)
    (hMarginal : ∀ i ∈ s, ∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D,
      (∫ y, |x i z y|^n ∂(S z).trialSideKernel D ω) ≤ pairProjection D (p z) (q i z) (w i) n ω)
    {Z : X → Path.Point D → ℝ}
    (hZ : ∀ᵐ z ∂χ, 0 ≤ᵐ[Path.law D] Z z)
    (hOne : Pay (Path.law D) χ (fun _ _ => 1) Z C)
    (hPair : ∀ i ∈ s, Pay (Path.law D) χ (fun z => pairProjection D (p z) (q i z) (w i) n) Z C) :
    let H := fun z (ω : Path.Point D) => ∫ y, f z ω y ∂(S z).trialSideKernel D ω
    Majorant χ (fun z => ∫ ω, |H z ω| * Z z ω ∂Path.law D) ((B*2^n)*((1+s.card)*C)) ∧
    Majorant χ (fun z => ∫ ω, (H z ω)^2*Z z ω ∂Path.law D) ((B^2*2^n)*((1+s.card)*C)) := by
  intro H
  have hAll := (Filter.eventually_all_finset s).mpr hMarginal
  have h : ∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D,
      |H z ω| ≤ (B*2^n)*(1+∑ i ∈ s,pairProjection D (p z) (q i z) (w i) n ω) ∧
      (H z ω)^2 ≤ (B^2*2^n)*(1+∑ i ∈ s,pairProjection D (p z) (q i z) (w i) n ω) := by
    filter_upwards [hF,hAll] with z hz hMz
    filter_upwards [hz,(Filter.eventually_all_finset s).mpr hMz] with ω hFω hMω
    exact rawSpine_word_average D (S z) ω (f z ω) (fun i => x i z) hB hn hFω hMω
  exact ⟨hOne.list hPair hZ (.of_forall fun _ => .of_forall fun _ => abs_nonneg _) (by positivity)
    (h.mono fun _ hz => hz.mono fun _ hw => hw.1),
    hOne.list hPair hZ (.of_forall fun _ => .of_forall fun _ => sq_nonneg _) (by positivity)
      (h.mono fun _ hz => hz.mono fun _ hw => hw.2)⟩

end
end SKSharp.Energy
