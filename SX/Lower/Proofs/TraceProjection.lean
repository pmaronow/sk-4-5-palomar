module
public import SX.Lower.Statements.Start

namespace SKSharp.Lower.Proofs

set_option maxHeartbeats 400000

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper

private theorem spinCov_past {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (u : Level) (i j : Fin D.N) :
    Measurable[SKSharp.Path.past D u] (fun ω : SKSharp.Path.Point D => spinCovariance D u ω.1 i j) := by
  let _ : MeasurableSpace (SKSharp.Path.Point D) := SKSharp.Path.past D u
  have hR : StronglyMeasurable[SKSharp.Path.past D u] (SKSharp.Path.read D u
      (fun z : SKSharp.Path.Branch D => Paper.spinSign (z.2 i) * Paper.spinSign (z.2 j))) :=
    SKSharp.Path.read_known hN hρ (le_refl u) (fun σ => by
      dsimp only
      exact measurable_const)
  have hs : Real.sqrt (D.N:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  have hmean : ∀ (ω : SKSharp.Path.Point D) (k : Fin D.N),
      spinMean D u ω.1 k = Real.sqrt (D.N:ℝ) * (SKSharp.Path.x D u ω) k := by
    intro ω k
    change spinMean D u ω.1 k = Real.sqrt (D.N:ℝ) * ((Real.sqrt (D.N:ℝ))⁻¹ * spinMean D u ω.1 k)
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  have hsq : Real.sqrt (D.N:ℝ) * Real.sqrt (D.N:ℝ) = (D.N:ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have key : (fun ω : SKSharp.Path.Point D => spinCovariance D u ω.1 i j) = fun ω =>
      SKSharp.Path.read D u (fun z : SKSharp.Path.Branch D => Paper.spinSign (z.2 i) * Paper.spinSign (z.2 j)) ω
        - (D.N:ℝ) * ((SKSharp.Path.x D u ω) i * (SKSharp.Path.x D u ω) j) := by
    funext ω
    have h := SKSharp.Energy.drawSpin_second D u ω i j
    unfold SKSharp.Path.read
    dsimp only
    rw [h, hmean ω i, hmean ω j]
    linear_combination (-((SKSharp.Path.x D u ω) i * (SKSharp.Path.x D u ω) j)) * hsq
  have hxi : ∀ k : Fin D.N,
      Measurable (fun ω : SKSharp.Path.Point D => (SKSharp.Path.x D u ω) k) := fun k =>
    (EuclideanSpace.proj k).continuous.measurable.comp (SKSharp.Energy.x_past D hN hρ u)
  rw [key]
  exact hR.measurable.sub (measurable_const.mul ((hxi i).mul (hxi j)))

private theorem V_past {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (u : Level) :
    Measurable[SKSharp.Path.past D u] (fun ω : SKSharp.Path.Point D => SKSharp.Energy.V D u ω) := by
  let _ : MeasurableSpace (SKSharp.Path.Point D) := SKSharp.Path.past D u
  have e : (fun ω : SKSharp.Path.Point D => SKSharp.Energy.V D u ω) = fun ω =>
      ∑ i : Fin D.N, ∑ j : Fin D.N, ((D.N:ℝ)⁻¹ * spinCovariance D u ω.1 i j)^2 := by
    funext ω
    rw [SKSharp.Energy.V_eq_sum]
    simp only [SKSharp.Energy.covarianceMatrix, Matrix.smul_apply, smul_eq_mul]
  rw [e]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (measurable_const.mul (spinCov_past hN hρ u i j)).pow_const 2

private theorem covForm_past {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (u : Level) :
    Measurable[SKSharp.Path.past D u]
      (fun ω : SKSharp.Path.Point D => SKSharp.Path.covarianceForm D u (SKSharp.Path.x D u ω) ω) := by
  let _ : MeasurableSpace (SKSharp.Path.Point D) := SKSharp.Path.past D u
  have hx : ∀ k : Fin D.N,
      Measurable (fun ω : SKSharp.Path.Point D => (SKSharp.Path.x D u ω) k) := fun k =>
    (EuclideanSpace.proj k).continuous.measurable.comp (SKSharp.Energy.x_past D hN hρ u)
  have e : (fun ω : SKSharp.Path.Point D => SKSharp.Path.covarianceForm D u (SKSharp.Path.x D u ω) ω) =
      fun ω => (∑ i : Fin D.N, ∑ j : Fin D.N,
        spinCovariance D u ω.1 i j * (SKSharp.Path.x D u ω) i * (SKSharp.Path.x D u ω) j) / (D.N:ℝ) :=
    rfl
  rw [e]
  exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((spinCov_past hN hρ u i j).mul (hx i)).mul (hx j)).div_const _

private theorem thermal_past {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (a : Bool) (p : Level) :
    Measurable[SKSharp.Path.past D p]
      (fun ω : SKSharp.Path.Point D =>
        if a then SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω else SKSharp.Energy.V D p ω) := by
  cases a
  · simpa using V_past hN hρ p
  · simpa using covForm_past hN hρ p

private theorem thermal_memLp {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (a : Bool) (p : Level) :
    MemLp (fun ω : SKSharp.Path.Point D =>
      if a then SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω else SKSharp.Energy.V D p ω)
      ⊤ (SKSharp.Path.law D) := by
  cases a
  · simpa using SKSharp.Energy.V_memLp_top D hN hρ p
  · simpa using SKSharp.Energy.covarianceForm_mean_memLp_top D hN hρ p

private theorem sidePair_memLp {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) (W : ℝ) (m : ℕ) :
    MemLp (SKSharp.Path.sidePair D q W m) ⊤ (SKSharp.Path.law D) :=
  MemLp.of_bound ((SKSharp.Sides.side_known hN hρ q W m).mono (SKSharp.Path.pastLe hN hρ q) le_rfl).aestronglyMeasurable
    ((2/|W|)^m) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (SKSharp.Path.sidePair_nonneg D q W m ω)]
      exact SKSharp.Path.sidePair_bound D q W m ω)

private theorem pp_of_le {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {q p : Level} (hqp : q ≤ p)
    (W : ℝ) (m : ℕ) :
    SKSharp.Heat.Sites.pairProjection D p q W m =ᵐ[SKSharp.Path.law D] SKSharp.Path.sidePair D q W m := by
  have h := SKSharp.Energy.pairProjection_eq_cut D hN hρ p q W m
  rw [min_eq_right hqp] at h
  rw [condExp_of_stronglyMeasurable (SKSharp.Path.pastLe hN hρ q)
    (SKSharp.Sides.side_known hN hρ q W m).stronglyMeasurable
    ((sidePair_memLp hN hρ q W m).integrable le_top)] at h
  exact h

private theorem condExp_pull {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) {F T : Ω → ℝ}
    (hT : StronglyMeasurable[m] T) (hTi : MemLp T ⊤ μ) (hF : MemLp F ⊤ μ) :
    ∫ ω, (μ[F|m]) ω * T ω ∂μ = ∫ ω, F ω * T ω ∂μ := by
  have hFi : Integrable F μ := hF.integrable le_top
  have hTF : Integrable (T * F) μ := (hTi.fun_mul hF).integrable le_top
  have h1 := condExp_mul_of_stronglyMeasurable_left hT hTF hFi
  calc ∫ ω, (μ[F|m]) ω * T ω ∂μ = ∫ ω, (μ[T * F|m]) ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [h1] with ω hω
        simp only [Pi.mul_apply] at hω
        rw [hω]
        ring
    _ = ∫ ω, (T * F) ω ∂μ := integral_condExp hm
    _ = ∫ ω, F ω * T ω ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => by
          simp only [Pi.mul_apply]
          ring

public theorem TraceProjection : SKSharp.Low.TraceProjectionStatement := by
  intro sh _ hCh P
  have hAl := hCh P
  unfold SKSharp.Low.Along at hAl ⊢
  filter_upwards [hAl] with b hb
  filter_upwards [hb] with n hn
  intro X hXb hXn
  have hch : SKSharp.Low.Sample.Charts X := hn X hXb hXn
  have hN2 : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have hρ : 0 < X.D.ρ := X.ht.1
  have hJS : SKSharp.JointSlotsStatement := sh.errors.2.2.1
  intro s hs e j _ u w _ _ a i x hx
  have hmem : X.times s e x ∈ SKSharp.jointDomain X.D s.length (· < ·) :=
    hch.strict s hs e x hx
  have hsub : X.times s e x ∈ SKSharp.jointDomain X.D s.length (· ≤ ·) := by
    obtain ⟨h1, h2⟩ := hmem
    exact ⟨h1.imp fun h => le_of_lt h, h2⟩
  have hlt : X.past s x i < X.mark s e x := by
    obtain ⟨h1, -⟩ := hmem
    exact (List.pairwise_append.mp h1).2.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _
      (List.mem_singleton_self _)
  have hle : X.past s x i ≤ X.mark s e x := le_of_lt hlt
  obtain ⟨-, hc⟩ := hJS X.D s.length (X.times s e x) hsub
  obtain ⟨c, -, -, hch'⟩ := hc i
  have hcm := SKSharp.Heat.Spine.SidePairSlot.charge_marginal X.D hN2 hρ c (X.widths s i) (4*(j+1))
  have hJ : (fun ω => SKSharp.jointSideAverage X.D (X.times s e x)
      (fun z => |X.charge s i x z|^(4*(j+1))) ω)
      =ᵐ[SKSharp.Path.law X.D]
      (fun ω => SKSharp.Heat.Sites.pairProjection X.D (X.mark s e x) (X.past s x i)
        (X.widths s i) (4*(j+1)) ω) := by
    filter_upwards [hcm] with ω hω
    refine Eq.trans ?_ hω
    simp only [SKSharp.jointSideAverage]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hch']
    rfl
  have hL : (∫ ω, SKSharp.jointSideAverage X.D (X.times s e x)
        (fun z => |X.charge s i x z|^(4*(j+1))) ω *
        X.thermalForm a (SKSharp.LowerFork.translatedMark u x) ω ∂SKSharp.Path.law X.D)
      = ∫ ω, SKSharp.Path.sidePair X.D (X.past s x i) (X.widths s i) (4*(j+1)) ω *
        X.thermalForm a (SKSharp.LowerFork.translatedMark u x) ω ∂SKSharp.Path.law X.D := by
    apply integral_congr_ae
    filter_upwards [hJ, pp_of_le hN2 hρ hle (X.widths s i) (4*(j+1))] with ω h1 h2
    simp only [h1, h2]
  refine hL.trans ?_
  unfold SKSharp.Low.Sample.oneCharge
  show ∫ ω, SKSharp.Path.sidePair X.D (X.past s x i) (X.widths s i) (4*(j+1)) ω *
      X.thermalForm a (SKSharp.LowerFork.translatedMark u x) ω ∂SKSharp.Path.law X.D =
    ∫ ω, SKSharp.Heat.Sites.pairProjection X.D (SKSharp.LowerFork.translatedMark u x)
      (X.past s x i) (X.widths s i) (4*(j+1)) ω *
      X.thermalForm a (SKSharp.LowerFork.translatedMark u x) ω ∂SKSharp.Path.law X.D
  rcases le_total (X.past s x i) (SKSharp.LowerFork.translatedMark u x) with hle2 | hle2
  · apply integral_congr_ae
    filter_upwards [pp_of_le hN2 hρ hle2 (X.widths s i) (4*(j+1))] with ω hω
    simp only [hω]
  · have hce := SKSharp.Energy.pairProjection_eq_cut X.D hN2 hρ (SKSharp.LowerFork.translatedMark u x)
      (X.past s x i) (X.widths s i) (4*(j+1))
    rw [min_eq_left hle2] at hce
    have hTm : Measurable[SKSharp.Path.past X.D (SKSharp.LowerFork.translatedMark u x)]
        (fun ω => X.thermalForm a (SKSharp.LowerFork.translatedMark u x) ω) :=
      thermal_past hN2 hρ a _
    have hT : MemLp (fun ω => X.thermalForm a (SKSharp.LowerFork.translatedMark u x) ω) ⊤
        (SKSharp.Path.law X.D) :=
      thermal_memLp hN2 hρ a _
    have hF := sidePair_memLp hN2 hρ (X.past s x i) (X.widths s i) (4*(j+1))
    have hpull := condExp_pull (SKSharp.Path.pastLe hN2 hρ (SKSharp.LowerFork.translatedMark u x))
      hTm.stronglyMeasurable hT hF
    rw [← hpull]
    apply integral_congr_ae
    filter_upwards [hce] with ω hω
    simp only [hω]
