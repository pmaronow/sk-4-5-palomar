module
public import SubGaussian
public import Release
public import SKUpper.Assemblies.II.ElapsedPrediction
public import SKUpper.Proofs.II.RestartInnovationNative
public import SKUpper.Leaves.V.GuardedPredictionPhysicalRestart
public import SKUpper.W.K_10_1_1_6d07248b9e5b.Main
public import SKUpper.W.K_10_1_2_33fca9089c6e.Main

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper
namespace SKSharp.Path
noncomputable section

theorem elapsed : ElapsedPredictionStatement :=
  elapsedPrediction_of_deps
    (elapsedPredictionConditionalHellinger_of_deps restartInnovationNative)
    elapsedPredictionRawProjectedSquares_of_deps

theorem restart : GuardedPredictionPhysicalRestartStatement :=
  guardedPredictionPhysicalRestartNative_of_deps native.spin elapsed

abbrev Point (D : Trial) := NullMeasurableSpace (Sample D) (physicalLaw D)
abbrev law (D : Trial) : Measure (Point D) := (physicalLaw D).completion
abbrev past (D : Trial) (a : Level) : MeasurableSpace (Point D) :=
  @augmentedPast (Sample D) inferInstance (physicalLaw D) (observedPast D) a

def score (D : Trial) (V : Point D → Field D.N) (ω : Point D) :=
  fieldDot (V ω) ω.2 / Real.sqrt D.N

variable {D : Trial} {a b : Level}

theorem pastMono (D : Trial) : Monotone (past D) := by
  intro a b h
  rcases h.eq_or_lt with rfl|h'
  · exact le_rfl
  have ha : a ≠ 1 := ne_of_lt (h'.trans_le b.property.2)
  simp only [past,augmentedPast,ha,ite_false]
  by_cases hb : b = 1
  · rw [ite_eq_left hb]
    exact iInf_le _ (⟨b,h'⟩ : {u : Level // a < u})
  rw [ite_eq_right hb]
  exact le_iInf fun z => iInf_le _ (⟨z.1,h'.trans z.2⟩ : {u : Level // a < u})

theorem pastLe (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (a : Level) :
    past D a ≤ (inferInstance : MeasurableSpace (Point D)) := by
  obtain ⟨X,_,_,he,hx,_⟩ := restart D a hN ht
  exact le_trans he.ge hx.2.2.2.1

theorem positive (ht : 0 < D.ρ) (hab : a < b) : 0 < elapsedClock D a b :=
  by
    have h : (a:ℝ) < b := hab
    have hs : 0 < D.s := D.floorRange.1
    have hm : Monotone (fun r : ℝ => cdf D r ^ 2) :=
      fun x _ hxy => pow_le_pow_left₀ (Paper.parisiCDF_nonneg _ x) (Paper.parisiCDF_monotone _ hxy) 2
    have hl : (∫ _ in (a:ℝ)..b, D.s^2) ≤ ∫ t in (a:ℝ)..b, cdf D t ^ 2 := by
      apply intervalIntegral.integral_mono_on h.le intervalIntegrable_const hm.intervalIntegrable
      intro t hmem
      exact pow_le_pow_left₀ hs.le (parisiCDF_floor_at_overlap D.profile.val D.s D.profile.property
        ⟨t,a.property.1.trans hmem.1,hmem.2.trans b.property.2⟩) _
    rw [intervalIntegral.integral_const,smul_eq_mul] at hl
    exact mul_pos (mul_pos (Nat.cast_pos.mpr D.positiveSize)
      (mul_pos (sq_pos_of_pos D.positiveBeta) ht))
      ((mul_pos (sub_pos.mpr h) (sq_pos_of_pos hs)).trans_le hl)

theorem twoThirds (ht : 0 < D.ρ) (hab : a < b) :
    ∃ u : Level, a < u ∧ u < b ∧ elapsedClock D a u = 2*elapsedClock D a b/3 ∧
      elapsedClock D u b = elapsedClock D a b/3 := by
  let H := fun x : ℝ => clockMass D.N D.β D.ρ * ∫ z in (a:ℝ)..x, cdf D z^2
  have hm : Monotone (fun r : ℝ => cdf D r ^ 2) :=
    fun x _ hxy => pow_le_pow_left₀ (Paper.parisiCDF_nonneg _ x) (Paper.parisiCDF_monotone _ hxy) 2
  have hc : Continuous H := continuous_const.mul
    (intervalIntegral.continuous_primitive (fun _ _ => hm.intervalIntegrable) _)
  have h₁ : H a = 0 := by simp [H]
  have h₂ : 0 < H b := positive ht hab
  have hb : 2 * H b /3 ∈ Ioo (H a) (H b) := ⟨by linarith,by linarith⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo (show (a:ℝ) ≤ b from hab.le) hc.continuousOn hb
  let u : Level := ⟨x,a.property.1.trans hx.1.le,hx.2.le.trans b.property.2⟩
  refine ⟨u,hx.1,hx.2,he,?_⟩
  have hadd : elapsedClock D a u + elapsedClock D u b = elapsedClock D a b := by
    unfold elapsedClock
    rw [← mul_add,intervalIntegral.integral_add_adjacent_intervals hm.intervalIntegrable
      hm.intervalIntegrable]
  change elapsedClock D a u = 2*elapsedClock D a b/3 at he
  linarith only [he,hadd]

private theorem sameProjection {Ω : Type*} {m n : MeasurableSpace Ω} (h : m = n)
    (P : @Measure Ω m) (Q : @Measure Ω n) (he : ∀ s : Set Ω, P s = Q s)
    (H : MeasurableSpace Ω) (g : Ω → ℝ) :
    condExp (m₀ := m) H P g = condExp (m₀ := n) H Q g := by
  subst n
  rw [show P = Q from @Measure.ext Ω m P Q (fun s _ => he s)]

theorem projection {X : ElapsedExperiment D (Point D)}
    (h : (X.law : Measure (Point D)) = law D) {a q : Level}
    (hq : X.past a q = past D q) (g : Point D → ℝ) :
    X.project a q g = physicalProjection D q g := by
  let P : Measure (Point D) := X.law
  have hm : NullMeasurableSpace.instMeasurableSpace (μ := P) =
      (inferInstance : MeasurableSpace (Point D)) := by
    change NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure (Point D))) = _
    rw [h]
    exact le_antisymm (fun s hs =>
      (show NullMeasurableSet s (law D) from hs).measurable_of_complete)
      (fun _ hs => hs.nullMeasurableSet)
  unfold ElapsedExperiment.project
  rw [hq]
  refine sameProjection (Ω := Point D) hm P.completion (law D) ?_ _ _
  intro s
  exact (Measure.completion_apply P s).trans (congrArg (fun μ : Measure (Point D) => μ s) h)

instance lawProbability (D : Trial) : IsProbabilityMeasure (law D) := by
  have h : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  exact ⟨measure_univ (μ := physicalLaw D)⟩

variable {V : Point D → Field D.N}

theorem scoreMeas (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hV : Measurable[past D a] V) : Measurable (score D V) := by
  have hv := hV.mono (pastLe hN ht a) le_rfl
  have hs : Measurable (fun z : Point D => (show Sample D from z)) :=
    fun _ h => h.nullMeasurableSet
  unfold score fieldDot
  refine (Finset.measurable_sum _ fun i _ => ?_).div_const _
  exact ((PiLp.continuous_apply 2 (fun _ : Fin D.N => ℝ) i).measurable.comp hv).mul
    ((measurable_of_finite (fun σ : Configuration D.N => Paper.spinSign (σ i))).comp
      (measurable_snd.comp hs))

theorem scoreBound (hv : ∀ᵐ ω ∂law D, ‖V ω‖ ≤ 1) :
    ∀ᵐ ω ∂law D, |score D V ω| ≤ 1 := by
  have h := Real.sqrt_pos.mpr (Nat.cast_pos (α := ℝ) |>.mpr D.positiveSize)
  filter_upwards [hv] with ω hw
  rw [score,abs_div,abs_of_pos h,div_le_iff₀ h,one_mul]
  exact (abs_fieldDot _ _).trans (mul_le_of_le_one_right h.le hw)

theorem separates (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a < b)
    (hV : Measurable[past D a] V) (hv : ∀ᵐ ω ∂law D, ‖V ω‖ ≤ 1) :
    Risk.Separates (law D) (past D a) (past D b) (score D V) (elapsedClock D a b) := by
  obtain ⟨X,hP,hs,he,hx,hq⟩ := restart D a hN ht
  have hu : X.Direction V := by
    refine ⟨?_,?_⟩
    · rw [he]
      exact hV
    rw [hP]
    exact hv
  have hf : X.spinDot V = score D V := by
    funext ω
    rw [ElapsedExperiment.spinDot,hs]
    rfl
  intro l h hh
  have hc := elapsed D hN ht (Point D) X a b hab hx V hu l h hh
  have hk (q : Level) (haq : a ≤ q) :
      X.hellinger a q (score D V) l h =
        Risk.affinity (law D) (past D q) (score D V) l h := by
    funext ω
    unfold ElapsedExperiment.hellinger
    rw [projection hP (hq q haq),projection hP (hq q haq)]
    rfl
  dsimp only at hc
  rw [hf,hk b hab.le,hk a le_rfl,projection hP (hq a le_rfl),hP] at hc
  filter_upwards [hc,Risk.affinityBound (H := past D a) (score D V) l h] with ω hw hm
  exact hw.trans (mul_le_of_le_one_right (Real.exp_pos _).le hm)

theorem tests (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hV : Measurable[past D a] V)
    (hv : ∀ᵐ ω ∂law D, ‖V ω‖ ≤ 1) :
    Risk.Tests (law D) (past D a) (score D V) (fun t : Ioi a => past D t)
      (fun t : Ioi a => elapsedClock D a t) := by
  refine ⟨scoreMeas hN ht hV,scoreBound hv,fun t => pastMono D t.property.le,
    fun t => pastLe hN ht t,?_⟩
  intro i
  obtain ⟨u,hu,hui,he,he'⟩ := twoThirds ht i.property
  refine ⟨⟨u,hu⟩,pastMono D hui.le,he,?_⟩
  exact he' ▸ separates hN ht hui (hV.mono (pastMono D hu.le) le_rfl) hv

theorem tail (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a < b)
    (hV : Measurable[past D a] V) (hv : ∀ᵐ ω ∂law D, ‖V ω‖ ≤ 1) {x : ℝ} (hx : 0 < x) :
    ∀ᵐ ω ∂physicalLaw D, physicalProjection D a
      (Risk.flag {u | x < |score D V u - physicalProjection D b (score D V) u|}) ω ≤
      9 * Real.exp (-(elapsedClock D a b)*x^2/216) :=
  Risk.prediction (tests hN ht hV hv) ⟨b,hab⟩ hx

theorem exponent (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a < b)
    (hV : Measurable[past D a] V) (hv : ∀ᵐ ω ∂law D, ‖V ω‖ ≤ 1)
    {E : Set (Point D)} (hE : MeasurableSet[past D a] E) :
    (∫ ω in E, Real.exp (elapsedClock D a b *
      (score D V ω - physicalProjection D b (score D V) ω)^2/432) ∂law D) ≤
      10 * (law D).real E :=
  Risk.eventExp (tests hN ht hV hv) ⟨b,hab⟩ (positive ht hab) hE

theorem moments (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a < b)
    (hV : Measurable[past D a] V) (hv : ∀ᵐ ω ∂law D, ‖V ω‖ ≤ 1)
    {E : Set (Point D)} (hE : MeasurableSet[past D a] E) (k : ℕ) :
    (∫ ω in E, (score D V ω - physicalProjection D b (score D V) ω)^(2*k) ∂law D) ≤
      10 * k.factorial * (432 / elapsedClock D a b)^k * (law D).real E :=
  Risk.evenMoments (tests hN ht hV hv) ⟨b,hab⟩ (positive ht hab) hE k

end
end SKSharp.Path
