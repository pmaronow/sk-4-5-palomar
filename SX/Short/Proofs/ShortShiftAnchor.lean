module
public import SX.Short.Statements.ShiftPaths
public import EnergyWeightedVariance
public import UQExteriorEnergy
public import UShortHistoryMarks
public import URankTranslate

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter ProbabilityTheory SKUpper
open SKSharp.UpperFlank SKSharp.History
open SpinGlass SpinGlass.Targets FourPapersCommon QuantitativePaper
open scoped Classical InnerProductSpace
set_option maxHeartbeats 700000

private theorem weighted_single_increment_le {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {y a l r : Level} (hyl : y ≤ l) (hal : a ≤ l) (hlr : l ≤ r)
    (H : Path.Point D → ℝ) (hHm : StronglyMeasurable[Path.past D l] H)
    (hHB : MemLp H ⊤ (Path.law D)) (hH0 : 0 ≤ᵐ[Path.law D] H)
    (σ : Fin D.N → Bool) :
    (∫ ω, (Path.weight D y σ ω * H ω) *
        (terminalIncrement D l r (ω, σ))^2 ∂Path.law D) ≤
      ∫ ω, (Path.weight D y σ ω * H ω) *
        (Path.partner D a (ω, σ))^2 ∂Path.law D := by
  let P := Path.law D
  let V : Path.Point D → Field D.N := fun _ => Path.unitSpin D σ
  let K : Path.Point D → ℝ := fun ω => Path.weight D y σ ω * H ω
  let r₀ : Path.Point D → ℝ := Energy.directionResidual D V l
  let r₁ : Path.Point D → ℝ := Energy.directionResidual D V r
  let rₐ : Path.Point D → ℝ := Energy.directionResidual D V a
  let e : Path.Point D → ℝ := fun ω => terminalIncrement D l r (ω, σ)
  have hV : Measurable[Path.past D l] V := measurable_const
  have hVb : ∀ ω, ‖V ω‖ ≤ 1 := fun _ => (Path.unitSpin_norm D σ).le
  have hKsm : StronglyMeasurable[Path.past D l] K := by
    exact (Path.weight_known hN hρ y σ).mono (Path.pastMono D hyl) |>.mul hHm
  have hKB : MemLp K ⊤ P := Delay.bounded_mul (Path.weight_bound D y σ) hHB
  have hK0 : 0 ≤ᵐ[P] K := by
    filter_upwards [hH0] with ω hω
    exact mul_nonneg (Path.weight_nonneg D y σ ω) hω
  have hR₀ : MemLp r₀ ⊤ P :=
    Energy.directionResidual_memLp_top D hN hρ measurable_const hVb l
  have hR₁ : MemLp r₁ ⊤ P :=
    Energy.directionResidual_memLp_top D hN hρ measurable_const hVb r
  have hRₐ : MemLp rₐ ⊤ P :=
    Energy.directionResidual_memLp_top D hN hρ measurable_const hVb a
  have hpair : Measurable (fun ω : Path.Point D => (ω, σ)) :=
    measurable_id.prodMk (measurable_const : Measurable fun _ : Path.Point D => σ)
  have hEm : Measurable e :=
    (terminalIncrement_measurable D hN hρ l r).comp hpair
  have hEb : ∀ ω, |e ω| ≤ 2 := fun ω => terminalIncrement_abs_le D l r (ω, σ)
  have hE : MemLp e ⊤ P := MemLp.of_bound hEm.aestronglyMeasurable 2
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hEb ω))
  have he : ∀ ω, e ω = r₀ ω-r₁ ω := by
    intro ω
    change terminalIncrement D l r (ω, σ) =
      ⟪Path.unitSpin D σ, Path.residual D l ω⟫_ℝ -
        ⟪Path.unitSpin D σ, Path.residual D r ω⟫_ℝ
    rw [terminalIncrement_eq]
    rfl
  have hEknown : StronglyMeasurable[Path.past D r] e := by
    have hx := Energy.x_past D hN hρ r
    have hxl := (Energy.x_past D hN hρ l).mono (Path.pastMono D hlr) le_rfl
    change StronglyMeasurable[Path.past D r]
      (fun ω => ⟪Path.x D r ω-Path.x D l ω, Path.unitSpin D σ⟫_ℝ)
    exact ((hx.sub hxl).inner
      (measurable_const : Measurable[Path.past D r] fun _ : Path.Point D => Path.unitSpin D σ)).stronglyMeasurable
  have hRzero : P[r₁|Path.past D r] =ᵐ[P] 0 := by
    have hVr : Measurable[Path.past D r] V := measurable_const
    exact (Energy.directionResidual_condExp D hN hρ le_rfl hVr hVb).trans
      (Filter.Eventually.of_forall fun ω => sub_self _)
  have hCrossMem : MemLp (fun ω => K ω*e ω) ⊤ P := hKB.fun_mul hE
  have hCross : Integrable (fun ω => (K ω*e ω)*r₁ ω) P :=
    (hCrossMem.fun_mul hR₁).integrable le_top
  have hCrossZero : (∫ ω, (K ω*e ω)*r₁ ω ∂P) = 0 := by
    have hCond := condExp_mul_of_stronglyMeasurable_left
      (hKsm.mono (Path.pastMono D hlr) |>.mul hEknown) hCross (hR₁.integrable le_top)
    rw [← integral_condExp (Path.pastLe hN hρ r)]
    calc
      _ = ∫ ω, (K ω*e ω) * P[r₁|Path.past D r] ω ∂P := integral_congr_ae hCond
      _ = ∫ ω, (0:ℝ) ∂P := by
        apply integral_congr_ae
        filter_upwards [hRzero] with ω hω
        rw [hω]
        simp
      _ = 0 := by simp
  have hSq0 : Integrable (fun ω => K ω*r₀ ω^2) P :=
    (hKB.fun_mul (Power.boundedPow hR₀ 2)).integrable le_top
  have hSq1 : Integrable (fun ω => K ω*r₁ ω^2) P :=
    (hKB.fun_mul (Power.boundedPow hR₁ 2)).integrable le_top
  have hSqE : Integrable (fun ω => K ω*e ω^2) P :=
    (hKB.fun_mul (Power.boundedPow hE 2)).integrable le_top
  have hEnergy : (∫ ω, K ω*r₀ ω^2 ∂P) =
      (∫ ω, K ω*e ω^2 ∂P) + ∫ ω, K ω*r₁ ω^2 ∂P := by
    have hpoint (ω : Path.Point D) : K ω*r₀ ω^2 =
        K ω*e ω^2 + K ω*r₁ ω^2 + 2*((K ω*e ω)*r₁ ω) := by
      rw [he ω]
      ring
    calc
      _ = ∫ ω, (K ω*e ω^2 + K ω*r₁ ω^2 + 2*((K ω*e ω)*r₁ ω)) ∂P :=
        integral_congr_ae (.of_forall hpoint)
      _ = (∫ ω, K ω*e ω^2 ∂P) + (∫ ω, K ω*r₁ ω^2 ∂P) +
          (∫ ω, 2*((K ω*e ω)*r₁ ω) ∂P) := by
        calc
          _ = (∫ ω, (K ω*e ω^2 + K ω*r₁ ω^2) ∂P) +
              ∫ ω, 2*((K ω*e ω)*r₁ ω) ∂P :=
                integral_add (hSqE.add hSq1) (hCross.const_mul 2)
          _ = _ := by rw [integral_add hSqE hSq1]
      _ = _ := by rw [integral_const_mul, hCrossZero]; ring
  have hResidualNonneg : 0 ≤ ∫ ω, K ω*r₁ ω^2 ∂P :=
    integral_nonneg_of_ae (hK0.mono fun ω hω => mul_nonneg hω (sq_nonneg (r₁ ω)))
  have hIncrement : (∫ ω, K ω*e ω^2 ∂P) ≤ ∫ ω, K ω*r₀ ω^2 ∂P := by
    rw [hEnergy]
    linarith
  have hMono := Energy.weightedDirectionVariance_mono D hN hρ hal hV hVb
    hKsm hKB hK0
  have hMono' : (∫ ω, K ω*r₀ ω^2 ∂P) ≤ ∫ ω, K ω*rₐ ω^2 ∂P := by
    simpa only [r₀, rₐ, Energy.directionResidual] using hMono
  calc
    _ = ∫ ω, K ω*e ω^2 ∂P := rfl
    _ ≤ ∫ ω, K ω*r₀ ω^2 ∂P := hIncrement
    _ ≤ ∫ ω, K ω*rₐ ω^2 ∂P := hMono'
    _ = _ := rfl

private theorem weighted_read_increment_le {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {y a l r : Level} (hyl : y ≤ l) (hal : a ≤ l) (hlr : l ≤ r)
    (H : Path.Point D → ℝ) (hHm : StronglyMeasurable[Path.past D l] H)
    (hHB : MemLp H ⊤ (Path.law D)) (hH0 : 0 ≤ᵐ[Path.law D] H) :
    (∫ ω, H ω*Path.read D y (fun t => terminalIncrement D l r t ^ 2) ω ∂Path.law D) ≤
      ∫ ω, H ω*Path.read D y (fun t => Path.partner D a t ^ 2) ω ∂Path.law D := by
  let P := Path.law D
  have hInc (σ : Fin D.N → Bool) : MemLp
      (fun ω => terminalIncrement D l r (ω, σ)) ⊤ P := by
    have hp : Measurable (fun ω : Path.Point D => (ω, σ)) :=
      measurable_id.prodMk (measurable_const : Measurable fun _ : Path.Point D => σ)
    have hm := (terminalIncrement_measurable D hN hρ l r).comp hp
    exact MemLp.of_bound hm.aestronglyMeasurable 2
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (terminalIncrement_abs_le D l r (ω, σ)))
  have hPart (σ : Fin D.N → Bool) : MemLp
      (fun ω => Path.partner D a (ω, σ)) ⊤ P := by
    have hp : Measurable (fun ω : Path.Point D => (ω, σ)) :=
      measurable_id.prodMk (measurable_const : Measurable fun _ : Path.Point D => σ)
    have hm := (Energy.partner_measurable D a hN hρ).comp hp
    exact MemLp.of_bound hm.aestronglyMeasurable 2
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (Energy.partner_abs_le D a (ω, σ)))
  have hK (σ : Fin D.N → Bool) : MemLp
      (fun ω => Path.weight D y σ ω*H ω) ⊤ P :=
    Delay.bounded_mul (Path.weight_bound D y σ) hHB
  have hLi (σ : Fin D.N → Bool) : Integrable
      (fun ω => (Path.weight D y σ ω*H ω)*(terminalIncrement D l r (ω,σ))^2) P :=
    (hK σ).fun_mul (Power.boundedPow (hInc σ) 2) |>.integrable le_top
  have hRi (σ : Fin D.N → Bool) : Integrable
      (fun ω => (Path.weight D y σ ω*H ω)*(Path.partner D a (ω,σ))^2) P :=
    (hK σ).fun_mul (Power.boundedPow (hPart σ) 2) |>.integrable le_top
  have hL : (∫ ω, H ω*Path.read D y
      (fun t => terminalIncrement D l r t^2) ω ∂P) =
      ∑ σ, ∫ ω, (Path.weight D y σ ω*H ω)*
        (terminalIncrement D l r (ω,σ))^2 ∂P := by
    have hpoint (ω : Path.Point D) : H ω*Path.read D y
        (fun t => terminalIncrement D l r t^2) ω =
        ∑ σ, (Path.weight D y σ ω*H ω)*(terminalIncrement D l r (ω,σ))^2 := by
      rw [Path.read_sum D y (fun t => terminalIncrement D l r t^2) ω]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      ring
    calc
      _ = ∫ ω, ∑ σ, (Path.weight D y σ ω*H ω)*
          (terminalIncrement D l r (ω,σ))^2 ∂P := by
        exact integral_congr_ae (.of_forall hpoint)
      _ = _ := integral_finsetSum _ (fun σ _ => hLi σ)
  have hR : (∫ ω, H ω*Path.read D y
      (fun t => Path.partner D a t^2) ω ∂P) =
      ∑ σ, ∫ ω, (Path.weight D y σ ω*H ω)*(Path.partner D a (ω,σ))^2 ∂P := by
    have hpoint (ω : Path.Point D) : H ω*Path.read D y
        (fun t => Path.partner D a t^2) ω =
        ∑ σ, (Path.weight D y σ ω*H ω)*(Path.partner D a (ω,σ))^2 := by
      rw [Path.read_sum D y (fun t => Path.partner D a t^2) ω]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      ring
    calc
      _ = ∫ ω, ∑ σ, (Path.weight D y σ ω*H ω)*(Path.partner D a (ω,σ))^2 ∂P := by
        exact integral_congr_ae (.of_forall hpoint)
      _ = _ := integral_finsetSum _ (fun σ _ => hRi σ)
  rw [hL, hR]
  refine Finset.sum_le_sum fun σ _ => ?_
  exact weighted_single_increment_le hN hρ hyl hal hlr H hHm hHB hH0 σ

private theorem shift_rank_window {s n} {x : SKSharp.ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (hu : u.Valid)
    (w : History.Word) (hw : w.length ≤ x.d) (b : Bool) :
    ∀ᵐ z ∂u.χ,
      u.o z + upperChoiceShift x.r x.A w.length b ∈ Ioo 0 (u.ζ.real univ) := by
  have := hu.finite
  have hset := scheduledRanks_measurable (ζ := u.ζ) x.r x.A x.d u.j
  have hsched : u.χ.map u.o ≤ volume.restrict (scheduledRanks u.ζ x.r x.A x.d u.j) :=
    hu.scheduled
  have hscheduled : ∀ᵐ z ∂u.χ, u.o z ∈ scheduledRanks u.ζ x.r x.A x.d u.j :=
    ae_of_ae_map hu.growth.rankMeas.aemeasurable
      ((ae_restrict_mem hset).filter_mono (ae_mono hsched))
  have hA : 0 < x.A := by linarith [x.geometry.1]
  have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  filter_upwards [hscheduled] with z hz
  have hz' : u.o z ∈ Ioo 0 (u.ζ.real univ - 2 * upperRankShift x.r x.A x.d) := hz.1
  have hs := upperChoiceShift_mem hr hA (i := w.length) (d := x.d) hw b
  exact (goodRanks_shift hz).1 _ ⟨hs.1, by linarith [hs.2, hz'.2]⟩

private theorem anchor_le_lo {s n} {x : SKSharp.ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (hu : u.Valid)
    (w : History.Word) (hw : w.length ≤ x.d) (q : Level)
    (hq : ∀ᵐ p ∂x.η₀, q ≤ p) :
    ∀ᵐ z ∂u.χ, q ≤ u.lo w z := by
  have := hu.finite
  have hζ : u.ζ ≤ x.η₀ := (hu.caps).choose_spec.sub
  have hqζ : ∀ᵐ p ∂u.ζ, q ≤ p := hq.filter_mono (ae_mono hζ)
  have hqmark : ∀ᵐ z ∂u.χ, q ≤ u.q z :=
    ae_of_ae_map hu.growth.markMeas.aemeasurable
      (hqζ.filter_mono (ae_mono hu.growth.markDom))
  have hspan : ∀ᵐ z ∂u.χ, u.q z ≤ u.t z := (hu.spans.mono fun _ h => h.1)
  have hwindow := shift_rank_window u hu w hw false
  have hA : 0 < x.A := by linarith [x.geometry.1]
  have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  have hshift0 : 0 ≤ upperChoiceShift x.r x.A w.length false :=
    (upperChoiceShift_mem hr hA (i := w.length) (d := x.d) hw false).1
  have hlo : ∀ᵐ z ∂u.χ, u.t z ≤ u.lo w z := by
    filter_upwards [hwindow] with z hz
    have hzero : u.o z ∈ Iic (u.ζ.real univ) := by
      apply mem_Iic.mpr
      linarith [hz.2, hshift0]
    have hone : u.o z + upperChoiceShift x.r x.A w.length false ∈ Iic (u.ζ.real univ) :=
      hz.2.le
    change rankMark u.ζ 0 (u.o z) ≤
      rankMark u.ζ (upperChoiceShift x.r x.A w.length false) (u.o z)
    simpa only [rankMark, add_zero] using
      quantile_monoOn hzero hone (le_add_of_nonneg_right hshift0)
  filter_upwards [hqmark, hspan, hlo] with z hqz hzt htl
  exact hqz.trans (hzt.trans htl)

public theorem ShortShiftAnchor : SKSharp.ShortShiftAnchorStatement := by
  unfold SKSharp.ShortShiftAnchorStatement SKSharp.ShortThen
  intro Z inst s a
  refine Filter.Eventually.of_forall ?_
  intro k
  refine Filter.Eventually.of_forall ?_
  intro n x hk u hu f w hw ⟨hLocal, hWeighted⟩
  unfold SKSharp.shortShiftAnchor
  intro q hq y
  have hN : 2 ≤ x.D.N := by rw [f.size]; have hm := f.hm; omega
  have hρ : 0 < x.D.ρ := f.ht.1
  have hside : ∀ᵐ z ∂u.χ,
      MemLp (u.side f w z) ⊤ (Path.law x.D) ∧
        0 ≤ᵐ[Path.law x.D] u.side f w z ∧
        StronglyMeasurable[Path.past x.D (u.lo w z)] (u.side f w z) := by
    filter_upwards [hWeighted.1.bounded, hWeighted.2] with z hz hm
    exact ⟨hz.1, hz.2, hm⟩
  have hqlo := anchor_le_lo u hu w hw q hq
  have hhi := (by
    have := hu.finite
    have hA : 0 < x.A := by linarith [x.geometry.1]
    have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
    have hwindow0 := shift_rank_window u hu w hw false
    have hwindow1 := shift_rank_window u hu w hw true
    have hU : upperChoiceShift x.r x.A w.length false ≤ upperChoiceShift x.r x.A w.length true := by
      have h := upperRankShift_pos hr hA w.length
      simp only [upperChoiceShift, Bool.false_eq_true, ite_false, one_mul, ite_true]
      linarith
    filter_upwards [hwindow0, hwindow1] with z h0 h1
    have hs0 := (upperChoiceShift_mem hr hA (i := w.length) (d := x.d) hw false).1
    change rankMark u.ζ (upperChoiceShift x.r x.A w.length false) (u.o z) ≤
      rankMark u.ζ (upperChoiceShift x.r x.A w.length true) (u.o z)
    have hmono := quantile_monoOn (mem_Iic.mpr h0.2.le) (mem_Iic.mpr h1.2.le)
      (by simpa only [add_comm] using add_le_add_left hU (u.o z))
    simpa only [rankMark] using hmono)
  filter_upwards [hside, hqlo, hhi] with z hzside hzlo hzlhi
  by_cases hy : y ≤ u.lo w z
  · have hy' : y ≤ rankMark u.ζ (upperChoiceShift x.r x.A w.length false) (u.o z) := hy
    have hqya : max q y ≤ u.lo w z := max_le hzlo hy
    constructor
    · have hnonneg : 0 ≤ ∫ ω, u.side f w z ω * Path.read x.D y
        (fun t => terminalIncrement x.D (u.lo w z) (u.hi w z) t ^ 2) ω ∂Path.law x.D
        := by
        apply integral_nonneg_of_ae
        filter_upwards [hzside.2.1] with ω hω
        have hr : 0 ≤ Path.read x.D y
            (fun t => terminalIncrement x.D (u.lo w z) (u.hi w z) t ^ 2) ω := by
          rw [Path.read_sum]
          apply Finset.sum_nonneg
          intro σ _
          exact mul_nonneg (Path.weight_nonneg x.D y σ ω) (sq_nonneg _)
        exact mul_nonneg hω hr
      change 0 ≤ if y ≤ u.lo w z then
        ∫ ω, u.side f w z ω * Path.read x.D y
          (fun t => terminalIncrement x.D (u.lo w z) (u.hi w z) t ^ 2) ω ∂Path.law x.D else 0
      simpa [hy'] using hnonneg
    ·
      have hbound := weighted_read_increment_le hN hρ hy hqya hzlhi
        (u.side f w z) hzside.2.2 hzside.1 hzside.2.1
      change (if y ≤ u.lo w z then
        ∫ ω, u.side f w z ω * Path.read x.D y
          (fun t => terminalIncrement x.D (u.lo w z) (u.hi w z) t ^ 2) ω ∂Path.law x.D else 0) ≤ _
      split_ifs
      exact hbound
  · have hy' : ¬ y ≤ rankMark u.ζ (upperChoiceShift x.r x.A w.length false) (u.o z) := hy
    constructor
    · change 0 ≤ if y ≤ u.lo w z then
        ∫ ω, u.side f w z ω * Path.read x.D y
          (fun t => terminalIncrement x.D (u.lo w z) (u.hi w z) t ^ 2) ω ∂Path.law x.D else 0
      simp [hy']
    ·
      have hnonneg : 0 ≤ ∫ ω, u.side f w z ω * x.anchor q y ω ∂Path.law x.D := by
        apply integral_nonneg_of_ae
        filter_upwards [hzside.2.1] with ω hω
        have hr : 0 ≤ x.anchor q y ω := by
          rw [SKSharp.ShortCase.anchor, Path.read_sum]
          apply Finset.sum_nonneg
          intro σ _
          exact mul_nonneg (Path.weight_nonneg x.D y σ ω) (sq_nonneg _)
        exact mul_nonneg hω hr
      change (if y ≤ u.lo w z then
        ∫ ω, u.side f w z ω * Path.read x.D y
          (fun t => terminalIncrement x.D (u.lo w z) (u.hi w z) t ^ 2) ω ∂Path.law x.D else 0) ≤ _
      simpa [hy'] using hnonneg

end SKSharp.Short.Proofs
