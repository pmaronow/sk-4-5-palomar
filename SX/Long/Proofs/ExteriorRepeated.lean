module
public import SX.Long.Statements.ExteriorMotion

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open Heat Heat.Sites Heat.Placement Heat.MarkedNames Heat.Cubic Cavity UpperFlank LongTwig
open SKSharp.Long SKSharp.Long.Exterior

private theorem clock_at_pivot (f : Panel) (l : LongList → Level) (z : LongList) :
    (f.clocks (bottom l z)) f.pivot = l z := by
  simp [Panel.clocks, bottom]

private theorem clocks_measurable (f : Panel) (l : LongList → Level) (hl : Measurable l) :
    Measurable (fun z : LongList => f.clocks (bottom l z)) := by
  have h1 : Measurable (fun z : LongList => Function.update (id : Times) f.old z.2) :=
    (measurable_update' (a := f.old)).comp (measurable_const.prodMk measurable_snd)
  exact (measurable_update' (a := f.pivot)).comp (h1.prodMk hl)

private theorem cost_dominates (d : Row) (t : ℝ) (hd : Data d t) :
    t * (2*d.H) * d.H * (t/(d.M*d.D.s)) ≤ t^4 * cost d := by
  obtain ⟨hM, hv, hH, hu, hΔ, hpad⟩ := hd.scale.pos
  have hlarge : (10:ℝ)^12 ≤ t := hd.scale.large
  have hsP : 0 < d.D.s := d.D.floorRange.1
  have ht1 : (1:ℝ) ≤ t := le_trans (by norm_num) hlarge
  have hX : 0 ≤ d.H^2/(d.M*d.D.s) := div_nonneg (sq_nonneg _) (mul_nonneg hM.le hsP.le)
  have hcost : d.H^2/(d.M*d.D.s) ≤ cost d := by
    unfold cost
    have h1 := mul_nonneg (sq_nonneg d.H) hpad
    have h2 : 0 ≤ d.H/d.M := div_nonneg hH.le hM.le
    have h3 := mul_nonneg (div_nonneg hH.le (mul_nonneg hM.le hv.le))
      (show 0 ≤ d.v + d.Δ + uScale d + Real.sqrt (d.H/uScale d) by
        have := Real.sqrt_nonneg (d.H/uScale d)
        linarith)
    linarith
  have hid : t * (2*d.H) * d.H * (t/(d.M*d.D.s)) = 2*t^2 * (d.H^2/(d.M*d.D.s)) := by ring
  have ht2 : (2:ℝ) ≤ t^2 := by nlinarith
  have h4 : 2*t^2 * (d.H^2/(d.M*d.D.s)) ≤ t^4 * (d.H^2/(d.M*d.D.s)) := by
    have := mul_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.2 ht2)) hX
    nlinarith [this]
  have h5 : t^4 * (d.H^2/(d.M*d.D.s)) ≤ t^4 * cost d :=
    mul_le_mul_of_nonneg_left hcost (by positivity)
  rw [hid]
  exact h4.trans h5

private theorem repeated_charge (d : Row) (t : ℝ) (hd : Data d t) (hP : Prior d)
    (w : Job) (hw : Repeated w) :
    ∫ z, |w.shift d z| ∂d.π ≤ t * (2*d.H) * d.H * (t/(d.M*d.D.s)) := by
  obtain ⟨S, k, T, hf, r, s, x, y, hrs, he, hl, hSame, hFree⟩ := hw
  have hN : 2 ≤ d.D.N := by
    have h1 := d.size
    have h2 := d.hm
    omega
  have hmem : w.r ∈ w.f.all := List.mem_of_mem_filter w.mem
  have hH0 : 0 ≤ d.H := (hd.scale.pos.2.2.1).le
  have hL0 : 0 ≤ 2*d.H := by linarith
  have ht0 : 0 ≤ t := le_trans (by norm_num) hd.scale.large
  have : IsFiniteMeasure d.π := hd.support.finite
  have hPriorAe : ∀ᵐ z ∂d.π, (w.f.clocks (bottom w.l z)) w.f.pivot ≤ z.1 ∧
      PriorTest a b {side false, side true} (oldClip d z) := by
    filter_upwards [hd.support.good] with z hz
    refine ⟨?_, (hP z).1⟩
    rw [clock_at_pivot]
    exact (w.lower.2 z hz.1).2
  have hCross : ∀ c : Level,
      d.π.real {z : LongList | (w.f.clocks (bottom w.l z)) w.f.pivot < c ∧ c ≤ z.1} ≤ d.H := by
    intro c
    have h1 : d.π {z : LongList | (w.f.clocks (bottom w.l z)) w.f.pivot < c ∧ c ≤ z.1} ≤
        d.π {z : LongList | z.2 ≤ c ∧ c ≤ z.1} := by
      apply measure_mono_ae
      filter_upwards [hd.support.good] with z hz hzc
      rw [clock_at_pivot] at hzc
      exact ⟨le_of_lt ((w.lower.2 z hz.1).1.trans hzc.1), hzc.2⟩
    exact (ENNReal.toReal_mono (measure_ne_top _ _) h1).trans (hd.support.sweep c)
  have hThermal : (∫ q, physicalThermalSquare d.D q ∂freeMeasure d.D) ≤ t/(d.M*d.D.s) :=
    hd.thermal.free.2.1
  have hBound : ∀ γ, |panelCoefficient d.D d.Q a b {w.f.i, w.f.j} w.r γ| ≤ t :=
    fun γ => hd.cap.uniform w.f w.r hmem γ
  have key := SKSharp.Heat.Sites.pairMovement_repeated_exterior_price d.D hN d.ht.1 d.Q
    w.f.comb hmem hf hrs he hl hSame hFree (oldClip d) {side false, side true}
    (L := 2*d.H) (K := t) (H := d.H) (B := t/(d.M*d.D.s))
    hL0 (fun x v => (hP x).2.1 v) (fun v => (hP (0, 0)).2.2 v) ht0 hBound
    (t := fun z : LongList => z.1) (Ξ := fun z : LongList => w.f.clocks (bottom w.l z))
    (χ := d.π) measurable_fst (clocks_measurable w.f w.l w.lower.1) hPriorAe hH0 hCross hThermal id
  exact key

public theorem ExteriorRepeated : SKSharp.Long.Exterior.RepeatedStatement := by
  unfold SKSharp.Long.Exterior.RepeatedStatement SKSharp.Long.Exterior.ClassPrice
  intro d t hd hP w hw hint
  unfold SKSharp.Long.Exterior.Charge SKSharp.Long.Paid
  exact ⟨hint, (repeated_charge d t hd hP w hw).trans (cost_dominates d t hd)⟩

end SKSharp.Long.Proofs
