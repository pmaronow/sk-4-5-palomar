module
public import Concentration
public import AboveTop
public import TiltTail
public import Targets.TalagrandOverlapTail

@[expose] public section

open Set MeasureTheory SpinGlass SpinGlass.Targets
open scoped Classical
namespace SKSharp.TwoCopy
noncomputable section

variable {n : ℕ} {β u q : ℝ}

def highOverlaps (n : ℕ) (q : ℝ) := (attainableOverlaps n).filter fun u => q ≤ u

def tailMass (β : ℝ) (g : SKMeanBias.Couplings n) (q : ℝ) :=
  ∑ u ∈ highOverlaps n q, partition β g u / SKMeanBias.partitionFunction β g ^ 2

private theorem ratio_exp (g : SKMeanBias.Couplings n) (hu : u ∈ attainableOverlaps n) :
    partition β g u / SKMeanBias.partitionFunction β g ^ 2 =
      Real.exp (Real.log (partition β g u) - 2*SKMeanBias.logPartition n β g) := by
  obtain ⟨σ,τ,rfl⟩ := mem_attainableOverlaps.mp hu
  have hP : 0 < partition β g (overlap n σ τ) := by
    refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity) ?_
    refine ⟨σ,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => by split <;> positivity) ?_⟩
    exact ⟨τ,Finset.mem_univ _,by simp only [ite_true]; exact Real.exp_pos _⟩
  have hZ : 0 < SKMeanBias.partitionFunction β g :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [Real.exp_sub, Real.exp_log hP, two_mul, Real.exp_add, SKMeanBias.logPartition,
    Real.exp_log hZ, sq]

def QuarticGap (β q : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ u ∈ attainableOverlaps n, q ≤ u →
    pressure n β u ≤ 2*SKMeanBias.parisiLimit β - c*(u-q)^4

theorem quartic_of_response (hβ : 1 < β) (J : Core β)
    (hg : ∀ n : ℕ, 0 < n → ∀ u ∈ attainableOverlaps n, J.q ≤ u →
      pressure n β u ≤ 2*SKMeanBias.parisiLimit β -
        (FRSB.Gamma β (FRSB.parisiMinimizer β 0) u - u)^2 / 2) :
    QuarticGap β J.q := by
  obtain ⟨c,hc,h⟩ := equilibriumGamma_aboveTop hβ J
  refine ⟨c^2/2,by positivity,?_⟩
  intro n hn u hu hqu
  have hu₁ : u ≤ 1 := by
    obtain ⟨σ,τ,rfl⟩ := mem_attainableOverlaps.mp hu
    exact (le_abs_self _).trans (abs_overlap_le_one hn σ τ)
  have hh := pow_le_pow_left₀ (mul_nonneg hc.le (sq_nonneg _)) (h u ⟨hqu,hu₁⟩) 2
  linarith only [hh,hg n hn u hu hqu]

theorem ratio_margin_at (hβ : 1 < β) (hgap : QuarticGap β q) (L : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n → ∀ R : ℝ, radius n ≤ R →
      ∀ u ∈ highOverlaps n (q+K*Real.sqrt R),
      pressure n β u - 2*SKMeanBias.pressure n β + R^2 ≤ -L*R^2 := by
  obtain ⟨c,hc,hg⟩ := hgap
  obtain ⟨C,hC,hbias⟩ := SKMeanBias.main_mean_bias β hβ
  let K := max 1 ((2*C+1+L)/c)
  have hK : 1 ≤ K := le_max_left _ _
  have hK' := zero_lt_one.trans_le hK
  have hlarge : 2*C+1+L ≤ c*K^4 := by
    rw [mul_comm c]
    exact (div_le_iff₀ hc).mp ((le_max_right _ _).trans (le_self_pow₀ hK (by decide : (4:ℕ) ≠ 0)))
  refine ⟨K,hK',?_⟩
  intro n hn R hR u hu
  have hn' : 0 < n := by omega
  have hr := (radius_pos hn').trans_le hR
  have hb : SKMeanBias.finiteBias n β ≤ C * R ^ 2 := by
    refine (hbias n hn).2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    refine le_trans (b:=(radius n)^2) ?_ (pow_le_pow_left₀ (radius_pos hn').le hR _)
    unfold radius
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
  rw [SKMeanBias.finiteBias] at hb
  obtain ⟨ha,hu⟩ := Finset.mem_filter.mp hu
  have hdu : K*Real.sqrt R ≤ u-q := by linarith only [hu]
  have hqu : q ≤ u := by linarith only [hdu,show 0 ≤ K*Real.sqrt R by positivity]
  have hp : (2*C+1+L)*R^2 ≤ c*(u-q)^4 := by
    refine (mul_le_mul_of_nonneg_right hlarge (sq_nonneg _)).trans ?_
    rw [mul_assoc,← Real.sq_sqrt hr.le]
    have he : (Real.sqrt R^2)^2 = Real.sqrt R^4 := by ring
    rw [he,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdu 4) hc.le
  linarith only [hg n hn' u ha hqu,hb,hp]

theorem ratio_margin (hβ : 1 < β) (hgap : QuarticGap β q) (L : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ u ∈ highOverlaps n (q+K*Real.sqrt (radius n)),
      pressure n β u - 2*SKMeanBias.pressure n β + (radius n)^2 ≤ -L*(radius n)^2 := by
  obtain ⟨K,hK,h⟩ := ratio_margin_at hβ hgap L
  exact ⟨K,hK,fun n hn => h n hn (radius n) le_rfl⟩

theorem tail_of_quartic_at (hβ : 1 < β) (hgap : QuarticGap β q) (L : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n → ∀ R : ℝ, radius n ≤ R → ∃ E : Set (SKMeanBias.Couplings n),
      MeasurableSet E ∧ (SKMeanBias.couplingLaw n).real E ≤
        ((n:ℝ)+1)*Real.exp (-((n:ℝ)*R^4)/(64*(1+|β|)^2)) ∧
      ∀ g ∉ E, tailMass β g (q+K*Real.sqrt R) ≤
        ((n:ℝ)+1)*Real.exp (-L*n*R^2) := by
  obtain ⟨K,hK,hM⟩ := ratio_margin_at hβ hgap L
  refine ⟨K,hK,?_⟩
  intro n hn R hR
  let I := highOverlaps n (q+K*Real.sqrt R)
  let P := SKMeanBias.couplingLaw n
  let r := R
  let bad (u : ℝ) := {g : SKMeanBias.Couplings n |
    (n:ℝ)*(pressure n β u - 2*SKMeanBias.pressure n β + r^2) ≤
      Real.log (partition β g u) - 2*SKMeanBias.logPartition n β g}
  let U := ⋃ u ∈ I, bad u
  have hcard : (I.card:ℝ) ≤ (n:ℝ)+1 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (card_attainableOverlaps_le n)
  have hn' : 0 < n := by omega
  have hr := (radius_pos hn').trans_le hR
  have he (u : ℝ) (hu : u ∈ I) := ratio_concentration hn' β u
    (mem_attainableOverlaps.mp (Finset.mem_filter.mp hu).1) (pow_pos hr 2)
  refine ⟨toMeasurable P U,measurableSet_toMeasurable _ _,?_,?_⟩
  · change P.real (toMeasurable P U) ≤ _
    rw [measureReal_def,measure_toMeasurable]
    refine (measureReal_biUnion_finset_le (μ := P) I bad).trans ?_
    have hh := Finset.sum_le_sum he
    rw [Finset.sum_const,nsmul_eq_mul,← pow_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)
  intro g hg
  have hgood : g ∉ U := fun h => hg (subset_toMeasurable P U h)
  have hh (u : ℝ) (hu : u ∈ I) :
      partition β g u / SKMeanBias.partitionFunction β g ^ 2 ≤ Real.exp (-L*n*R^2) := by
    have hb : g ∉ bad u := fun h => hgood (mem_iUnion₂.mpr ⟨u,hu,h⟩)
    have hm := mul_le_mul_of_nonneg_left (hM n hn R hR u hu) (Nat.cast_nonneg (α := ℝ) n)
    rw [ratio_exp g (Finset.mem_filter.mp hu).1]
    exact Real.exp_le_exp.mpr (((not_le.mp hb).le.trans hm).trans_eq (by ring))
  have hs := Finset.sum_le_sum hh
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)

theorem tail_of_quartic (hβ : 1 < β) (hgap : QuarticGap β q) (L : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n → ∃ E : Set (SKMeanBias.Couplings n),
      MeasurableSet E ∧ (SKMeanBias.couplingLaw n).real E ≤
        ((n:ℝ)+1)*Real.exp (-((n:ℝ)*radius n^4)/(64*(1+|β|)^2)) ∧
      ∀ g ∉ E, tailMass β g (q+K*Real.sqrt (radius n)) ≤
        ((n:ℝ)+1)*Real.exp (-L*n*radius n^2) := by
  obtain ⟨K,hK,h⟩ := tail_of_quartic_at hβ hgap L
  exact ⟨K,hK,fun n hn => h n hn (radius n) le_rfl⟩

open QuantitativePaper

theorem exceptional_tilt (hn : 0 < n) {t b : ℝ} (hβ : 0 < β) (ht : t ≤ 1)
    (hb : 1 ≤ b) (μ : Paper.ParisiMeasure)
    {E : Set (SKMeanBias.Couplings n)} (hE : MeasurableSet E) :
    (vectorMeasureSpinPathLaw μ β t ((radius n^4/b^10)/β) ht).real
      {z | z.1.1.1 ∈ E} ≤ Real.exp (((1+|β|)^2/β^2)*radius n^3) *
        Real.sqrt ((SKMeanBias.couplingLaw n).real E) := by
  let A : Set (Couplings n × ℝ) := Prod.fst ⁻¹' E
  have ha : MeasurableSet A := hE.preimage measurable_fst
  have h := lowerMarked_disorderEvent hn μ hβ ht hb (ha.preimage measurable_fst)
  have he : (vectorDisorderBrownianMeasure n).real (Prod.fst ⁻¹' A) =
      (SKMeanBias.couplingLaw n).real E := by
    rw [measureReal_def,measureReal_def,← Measure.map_apply measurable_fst ha,
      (hasLaw_initialVectorDisorder n).map_eq]
    unfold A completionLaw
    rw [← Measure.map_apply measurable_fst hE,Measure.map_fst_prod,
      measure_univ,one_smul]
    rfl
  rw [he] at h
  exact h

end
end SKSharp.TwoCopy
