module
public import SX.Long.Statements.ExteriorMotion

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open Heat Heat.Sites Heat.Placement Heat.MarkedNames Heat.Cubic Cavity UpperFlank LongTwig
open SKSharp.Long SKSharp.Long.Exterior

noncomputable section

private theorem clock_at_pivot (f : Panel) (l : LongList → Level) (z : LongList) :
    (f.clocks (bottom l z)) f.pivot = l z := by
  simp [Panel.clocks, bottom]

private theorem clocks_measurable (f : Panel) (l : LongList → Level) (hl : Measurable l) :
    Measurable (fun z : LongList => f.clocks (bottom l z)) := by
  have h1 : Measurable (fun z : LongList => Function.update (id : Times) f.old z.2) :=
    (measurable_update' (a := f.old)).comp (measurable_const.prodMk measurable_snd)
  exact (measurable_update' (a := f.pivot)).comp (h1.prodMk hl)

private theorem sqrt_four_mul' (x : ℝ) : √(4*x) = 2*√x := by
  have h4 : √(4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), h4]

private theorem tpow_bound (t : ℝ) (ht : (10:ℝ)^12 ≤ t) : 16*t^2*√t ≤ t^4 := by
  have ht0 : 0 < t := by linarith
  have hsq : √t ^ 2 = t := Real.sq_sqrt ht0.le
  have hu1 : 1 ≤ √t := by
    rw [show (1:ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hut : √t ≤ t := by nlinarith [Real.sqrt_nonneg t]
  have h16 : (16:ℝ) ≤ t := by linarith
  have h5 : 16*√t ≤ t^2 := by
    nlinarith [mul_le_mul_of_nonneg_left h16 ht0.le]
  calc 16*t^2*√t = t^2*(16*√t) := by ring
    _ ≤ t^2*t^2 := mul_le_mul_of_nonneg_left h5 (sq_nonneg t)
    _ = t^4 := by ring

private theorem fresh_arith (t H M m A : ℝ) (ht : (10:ℝ)^12 ≤ t) (hH : 0 < H) (hM : 0 < M)
    (hm0 : 0 ≤ m) (hm : m ≤ 2) (hA : A ≤ √(t/M)) :
    2*t*(2*H)*A*(2*(t/√M))*m ≤ t^4*(H/M) := by
  have ht0 : 0 < t := by linarith
  have hs : 0 < √M := Real.sqrt_pos.mpr hM
  have hs' : √M ≠ 0 := hs.ne'
  have hu : 0 < √t := Real.sqrt_pos.mpr ht0
  have hsqM : √M ^ 2 = M := Real.sq_sqrt hM.le
  have hA' : A ≤ √t/√M := by
    rw [Real.sqrt_div ht0.le M] at hA
    exact hA
  have hAm : A*m ≤ (√t/√M)*2 :=
    le_trans (mul_le_mul_of_nonneg_right hA' hm0)
      (mul_le_mul_of_nonneg_left hm (div_nonneg hu.le hs.le))
  have hP : 0 ≤ 2*t*(2*H)*(2*(t/√M)) := by
    apply mul_nonneg
    · apply mul_nonneg <;> linarith
    · apply mul_nonneg (by norm_num)
      exact div_nonneg ht0.le hs.le
  have step : 2*t*(2*H)*A*(2*(t/√M))*m ≤ 16*t^2*H*√t/M := by
    calc 2*t*(2*H)*A*(2*(t/√M))*m = (2*t*(2*H)*(2*(t/√M)))*(A*m) := by ring
      _ ≤ (2*t*(2*H)*(2*(t/√M)))*((√t/√M)*2) := mul_le_mul_of_nonneg_left hAm hP
      _ = 16*t^2*H*√t/(√M)^2 := by field_simp; ring
      _ = 16*t^2*H*√t/M := by rw [hsqM]
  have h4 := tpow_bound t ht
  calc 2*t*(2*H)*A*(2*(t/√M))*m ≤ 16*t^2*H*√t/M := step
    _ = (16*t^2*√t)*H/M := by ring
    _ ≤ t^4*H/M := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hH.le) hM.le
    _ = t^4*(H/M) := by ring

private theorem prescribed_arith (t H M A : ℝ) (ht : (10:ℝ)^12 ≤ t) (hH : 0 < H) (hM : 0 < M)
    (hA : A ≤ √(t/M)) :
    4*t*(2*H)*A*(t/√M) ≤ t^4*(H/M) := by
  have ht0 : 0 < t := by linarith
  have hs : 0 < √M := Real.sqrt_pos.mpr hM
  have hs' : √M ≠ 0 := hs.ne'
  have hsqM : √M ^ 2 = M := Real.sq_sqrt hM.le
  have hA' : A ≤ √t/√M := by
    rw [Real.sqrt_div ht0.le M] at hA
    exact hA
  have hP : 0 ≤ 4*t*(2*H)*(t/√M) := by
    apply mul_nonneg
    · apply mul_nonneg <;> linarith
    · exact div_nonneg ht0.le hs.le
  have step : 4*t*(2*H)*A*(t/√M) ≤ 8*t^2*H*√t/M := by
    calc 4*t*(2*H)*A*(t/√M) = (4*t*(2*H)*(t/√M))*A := by ring
      _ ≤ (4*t*(2*H)*(t/√M))*(√t/√M) := mul_le_mul_of_nonneg_left hA' hP
      _ = 8*t^2*H*√t/(√M)^2 := by field_simp; ring
      _ = 8*t^2*H*√t/M := by rw [hsqM]
  have h4 := tpow_bound t ht
  have hpos : 0 ≤ t^2*√t := by positivity
  have h8 : 8*t^2*√t ≤ t^4 := by linarith
  calc 4*t*(2*H)*A*(t/√M) ≤ 8*t^2*H*√t/M := step
    _ = (8*t^2*√t)*H/M := by ring
    _ ≤ t^4*H/M := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h8 hH.le) hM.le
    _ = t^4*(H/M) := by ring

private theorem cost_lower (d : Row) (hM : 0 < d.M) (hv : 0 < d.v) (hH : 0 < d.H)
    (hu : 0 < uScale d) (hΔ : 0 ≤ d.Δ) (hpd : 0 ≤ paddedDefect d.D) (hs : 0 ≤ d.D.s) :
    d.H / d.M ≤ cost d := by
  unfold cost
  have h1 : 0 ≤ d.H^2 * paddedDefect d.D := mul_nonneg (sq_nonneg _) hpd
  have h2 : 0 ≤ d.H^2/(d.M*d.D.s) := div_nonneg (sq_nonneg _) (mul_nonneg hM.le hs)
  have h3 : 0 ≤ d.H/d.M := div_nonneg hH.le hM.le
  have h4 : d.H/d.M ≤ d.H/(d.M*d.v)*(d.v+d.Δ+uScale d+Real.sqrt (d.H/uScale d)) := by
    have e : d.H/d.M = d.H/(d.M*d.v)*d.v := by
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hH.le (mul_nonneg hM.le hv.le))
    have := Real.sqrt_nonneg (d.H/uScale d)
    linarith
  linarith

public theorem ExteriorMixed : SKSharp.Long.Exterior.MixedStatement := by
  unfold SKSharp.Long.Exterior.MixedStatement SKSharp.Long.Exterior.ClassPrice
  intro d t hD hP w hM hI
  unfold SKSharp.Long.Exterior.Charge SKSharp.Long.Paid
  refine ⟨hI, ?_⟩
  have hS := hD.support
  have hth : (10:ℝ)^12 ≤ t := hD.scale.large
  have ht0 : 0 < t := by linarith
  obtain ⟨hMpos, hvpos, hHpos, huS, hΔ, hpd⟩ := hD.scale.pos
  have hs0 : 0 ≤ d.D.s := d.D.floorRange.1.le
  have hN : 2 ≤ d.D.N := by
    have h1 := d.size
    have h2 := d.hm
    omega
  have ht : 0 < d.D.ρ := d.ht.1
  have hν : ∀ q : Level, freeMeasure d.D {q} = 0 :=
    fun q => actualFree_atomless d.geo.clock d.geo.mass q
  have : IsFiniteMeasure d.π := hS.finite
  have hv1 : d.v ≤ 1 := d.geo.scales.2.2
  have hm2 : d.π.real univ ≤ 2 := by linarith [hS.mass]
  have hm0 : 0 ≤ d.π.real univ := measureReal_nonneg
  have hcost := cost_lower d hMpos hvpos hHpos huS hΔ hpd hs0
  have hmem : w.r ∈ w.f.all := List.mem_of_mem_filter w.mem
  have hop : w.f.old ≠ w.f.pivot := by
    intro e
    have h := w.f.comb.unique
    simp [SKSharp.Long.Exterior.history, e] at h
  have hXold : ∀ z : LongList, (w.f.clocks (bottom w.l z)) w.f.old = z.2 := fun z => by
    simp [Panel.clocks, bottom, Function.update_of_ne hop]
  have hPr : ∀ᵐ z ∂d.π, (w.f.clocks (bottom w.l z)) w.f.pivot ≤ z.1 ∧
      PriorTest a b {side false, side true} (oldClip d z) ∧
      z.1 ∈ SKSharp.Thermal.cutoffBand 0 := by
    filter_upwards [hS.good] with z hz
    refine ⟨?_, (hP z).1, ?_⟩
    · rw [clock_at_pivot]
      exact (w.lower.2 z hz.1).2
    · show (0:ℝ) ≤ ((z.1 : Level) : ℝ)
      have h1 : (0:Level) < z.1 := lt_trans hz.1.1 hz.1.2.1
      exact_mod_cast h1.le
  have hEarly : ∀ᵐ x ∂d.π, ∀ z ≤ (w.f.clocks (bottom w.l x)) w.f.pivot,
      (∫ u, (SKSharp.UpperFlank.terminalIncrement d.D ((w.f.clocks (bottom w.l x)) w.f.pivot) x.1 u)^2
        ∂SKSharp.Path.branchLaw d.D z)
        ≤ 4 * physicalThermalSquare d.D z := by
    filter_upwards [hPr] with x hx
    intro z hz
    exact terminalIncrement_earlier_thermal d.D hN ht hz hx.1
  obtain ⟨-, -, hsqI, hsqJ⟩ := hD.thermal.free
  have e4 : (fun z : Level => √(4 * physicalThermalSquare d.D z))
      = fun z => 2 * √(physicalThermalSquare d.D z) := funext fun z => sqrt_four_mul' _
  have hI' : Integrable (fun z => √(4 * physicalThermalSquare d.D z)) (freeMeasure d.D) := by
    rw [e4]
    exact hsqI.const_mul 2
  have hJ' : ∫ z, √(4 * physicalThermalSquare d.D z) ∂freeMeasure d.D ≤ 2*(t/√d.M) := by
    rw [e4, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hsqJ (by norm_num)
  have hLnn : 0 ≤ 2*d.H := by linarith
  have hKnn : 0 ≤ t := ht0.le
  have hgB : ∀ (x : LongList) (z : O → QuantitativePaper.Configuration d.D.N),
      |oldClip d x z| ≤ 2*d.H :=
    fun x z => (hP x).2.1 z
  have hgm' : ∀ z : O → QuantitativePaper.Configuration d.D.N,
      Measurable (fun x : LongList => oldClip d x z) :=
    fun z => (hP (0,0)).2.2 z
  have hAle : √(SKSharp.Thermal.bandScoreEnergy d.D 0) ≤ √(t/d.M) :=
    Real.sqrt_le_sqrt hD.score.2.1
  have hΞ : Measurable (fun z : LongList => (w.f.clocks (bottom w.l z))) :=
    clocks_measurable w.f w.l w.lower.1
  obtain ⟨S, k, T, hF, ρ₁, ρ₂, x, hrs, hcase, hdep⟩ := hM
  rcases hcase with ⟨he, hl⟩ | ⟨he, hl⟩
  ·
    have hBound : ∀ γ : Times,
        |SKSharp.Heat.Sites.panelCoefficient d.D d.Q a b {w.f.i, w.f.j} w.r γ| ≤ t :=
      fun γ => hD.cap.uniform w.f w.r hmem γ
    rcases hdep with hdep | hfreeMem
    ·
      have hOld : SKSharp.UpperFlank.exteriorDeparture 0 S x ∈
          (SKSharp.Heat.Sites.historyTree a b w.f.pivot (history w.f.old)).forkNodes := by
        rw [hdep]
        exact (SKSharp.Heat.Placement.comb_forks _).mpr (Or.inl (by simp [SKSharp.Long.Exterior.history]))
      have hMaj : SKSharp.Moving.Majorant d.π
          (fun z => √(physicalThermalSquare d.D
            ((w.f.clocks (bottom w.l z)) (SKSharp.UpperFlank.exteriorDeparture 0 S x))))
          (t/√d.M) := by
        obtain ⟨-, -, hsqO, hsqO'⟩ := hD.thermal.old
        refine ⟨fun z => √(physicalThermalSquare d.D z.2), hsqO, hsqO', ?_⟩
        refine Filter.Eventually.of_forall fun z => ?_
        simp only [hdep, hXold]
        exact ⟨Real.sqrt_nonneg _, le_rfl⟩
      have hpr := SKSharp.Heat.Sites.pairMovement_mixed_prescribed_price d.D hN ht
        hν d.Q w.f.comb hmem hF hrs he hl hOld
        (fun z => oldClip d z) ({side false, side true} : Finset O)
        (L := 2*d.H) (K := t) (B := t/√d.M) (v := 0)
        hLnn (fun x z => hgB x z) hgm' hKnn hBound measurable_fst hΞ hPr hMaj id
      exact le_trans hpr (le_trans (prescribed_arith t d.H d.M _ hth hHpos hMpos hAle)
        (mul_le_mul_of_nonneg_left hcost (by positivity)))
    ·
      have hfr := SKSharp.Heat.Sites.pairMovement_mixed_fresh_price d.D hN ht
        hν d.Q w.f.comb hmem hF hrs he hl hfreeMem
        (fun z => oldClip d z) ({side false, side true} : Finset O)
        (L := 2*d.H) (K := t) (J := 2*(t/√d.M)) (v := 0)
        hLnn (fun x z => hgB x z) hgm' hKnn hBound measurable_fst hΞ hPr
        (fun z => 4 * physicalThermalSquare d.D z) hI' hJ' hEarly id
      exact le_trans hfr (le_trans (fresh_arith t d.H d.M _ _ hth hHpos hMpos hm0 hm2 hAle)
        (mul_le_mul_of_nonneg_left hcost (by positivity)))
  ·
    have hset : ({w.f.j, w.f.i} : Finset ℕ) = {w.f.i, w.f.j} := Finset.pair_comm _ _
    have hBound : ∀ γ : Times,
        |SKSharp.Heat.Sites.panelCoefficient d.D d.Q a b {w.f.j, w.f.i} w.r γ| ≤ t := by
      intro γ
      rw [hset]
      exact hD.cap.uniform w.f w.r hmem γ
    have H2 : SKSharp.Heat.Sites.CombPanel a b w.f.pivot 0 (history w.f.old) w.f.slots
        {w.f.j, w.f.i} := by
      rw [hset]
      exact w.f.comb
    have hswap : ∀ z : LongList, |w.shift d z| =
        |integrateSlots (freeMeasure d.D)
          (SKSharp.Heat.Sites.pairMovement d.D ht d.Q a b (oldClip d z) w.r w.f.j w.f.i w.f.pivot z.1)
          w.r.freeSlots
          (rootPanelAt 0 (SKSharp.Heat.Sites.historyTree a b w.f.pivot (history w.f.old))
            (w.f.clocks (bottom w.l z)) id)| := by
      intro z
      unfold Job.shift movement
      rw [SKSharp.Heat.Sites.pairMovement_comm]
      rfl
    rcases hdep with hdep | hfreeMem
    · have hOld : SKSharp.UpperFlank.exteriorDeparture 0 S x ∈
          (SKSharp.Heat.Sites.historyTree a b w.f.pivot (history w.f.old)).forkNodes := by
        rw [hdep]
        exact (SKSharp.Heat.Placement.comb_forks _).mpr (Or.inl (by simp [SKSharp.Long.Exterior.history]))
      have hMaj : SKSharp.Moving.Majorant d.π
          (fun z => √(physicalThermalSquare d.D
            ((w.f.clocks (bottom w.l z)) (SKSharp.UpperFlank.exteriorDeparture 0 S x))))
          (t/√d.M) := by
        obtain ⟨-, -, hsqO, hsqO'⟩ := hD.thermal.old
        refine ⟨fun z => √(physicalThermalSquare d.D z.2), hsqO, hsqO', ?_⟩
        refine Filter.Eventually.of_forall fun z => ?_
        simp only [hdep, hXold]
        exact ⟨Real.sqrt_nonneg _, le_rfl⟩
      have hpr := SKSharp.Heat.Sites.pairMovement_mixed_prescribed_price d.D hN ht
        hν d.Q H2 hmem hF hrs he hl hOld
        (fun z => oldClip d z) ({side false, side true} : Finset O)
        (L := 2*d.H) (K := t) (B := t/√d.M) (v := 0)
        hLnn (fun x z => hgB x z) hgm' hKnn hBound measurable_fst hΞ hPr hMaj id
      refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall hswap))) ?_
      exact le_trans hpr (le_trans (prescribed_arith t d.H d.M _ hth hHpos hMpos hAle)
        (mul_le_mul_of_nonneg_left hcost (by positivity)))
    · have hfr := SKSharp.Heat.Sites.pairMovement_mixed_fresh_price d.D hN ht
        hν d.Q H2 hmem hF hrs he hl hfreeMem
        (fun z => oldClip d z) ({side false, side true} : Finset O)
        (L := 2*d.H) (K := t) (J := 2*(t/√d.M)) (v := 0)
        hLnn (fun x z => hgB x z) hgm' hKnn hBound measurable_fst hΞ hPr
        (fun z => 4 * physicalThermalSquare d.D z) hI' hJ' hEarly id
      refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall hswap))) ?_
      exact le_trans hfr (le_trans (fresh_arith t d.H d.M _ _ hth hHpos hMpos hm0 hm2 hAle)
        (mul_le_mul_of_nonneg_left hcost (by positivity)))

end

end SKSharp.Long.Proofs
