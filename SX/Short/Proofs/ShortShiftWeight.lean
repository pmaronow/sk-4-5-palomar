module
public import SX.Short.Statements.ShiftPaths
public import MovingLeaf
public import MovingReadout
public import MovingSum
public import MovingWeight
public import URankScope
public import URankGood
public import UShortRankFamilyEnergy
public import UShortHistoryMarks

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper SKSharp.UpperFlank
open scoped Classical

private theorem real_absorb (X P F c : ℝ) (hX : 0 ≤ X) (hP : 1 ≤ P) (hc : 0 ≤ c)
    (hF : c + 1 ≤ F) :
    X * (1 + c * P) ≤ P * X * F ∧ X * c ≤ P * X * F := by
  have hF0 : 0 ≤ F := by linarith
  constructor
  · have h1 : X ≤ X * P := by nlinarith [mul_nonneg hX (sub_nonneg.2 hP)]
    have h2 : X * P * (c + 1) ≤ X * P * F :=
      mul_le_mul_of_nonneg_left hF (mul_nonneg hX (by linarith))
    nlinarith [h1, h2]
  · have h1 : c ≤ F := by linarith
    have h2 : X * c ≤ X * F := mul_le_mul_of_nonneg_left h1 hX
    have h3 : X * F ≤ P * X * F := by
      nlinarith [mul_nonneg (mul_nonneg hX hF0) (sub_nonneg.2 hP)]
    linarith

private theorem four_pow_aux (j : ℕ) : j + 3 ≤ 4 ^ (j + 1) := by
  induction j with
  | zero => norm_num
  | succ i ih => rw [pow_succ]; omega

private theorem price_absorb (m a K card : ℕ) (hcard : card ≤ m + 2) :
    SKSharp.Sides.price m a * (1 + (card : ℝ) * SKSharp.Sides.price m K) ≤
      SKSharp.Sides.price m (K + (a + 2)) ∧
    SKSharp.Sides.price m a * (card : ℝ) ≤ SKSharp.Sides.price m (K + (a + 2)) := by
  unfold SKSharp.Sides.price
  have hD1 : m + 1 ≤ (m + 1) ^ 2 := by nlinarith
  have hnat : card + 1 ≤ 4 ^ ((m + 1) ^ 2) := by
    have h1 : 4 ^ (m + 1) ≤ 4 ^ ((m + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) hD1
    have h2 := four_pow_aux m
    omega
  have hreal : (card : ℝ) + 1 ≤ (4 : ℝ) ^ ((m + 1) ^ 2) := by exact_mod_cast hnat
  have hP1 : (1 : ℝ) ≤ (2 : ℝ) ^ (K * (m + 1) ^ 2) := one_le_pow₀ (by norm_num)
  have hX0 : (0 : ℝ) ≤ (2 : ℝ) ^ (a * (m + 1) ^ 2) := by positivity
  have h4 : (2 : ℝ) ^ ((K + (a + 2)) * (m + 1) ^ 2) =
      (2 : ℝ) ^ (K * (m + 1) ^ 2) * (2 : ℝ) ^ (a * (m + 1) ^ 2) * (4 : ℝ) ^ ((m + 1) ^ 2) := by
    have e1 : (K + (a + 2)) * (m + 1) ^ 2 =
        K * (m + 1) ^ 2 + a * (m + 1) ^ 2 + 2 * (m + 1) ^ 2 := by ring
    have e2 : (2 : ℝ) ^ (2 * (m + 1) ^ 2) = (4 : ℝ) ^ ((m + 1) ^ 2) := by
      rw [pow_mul]; norm_num
    rw [e1, pow_add, pow_add, e2]
  rw [h4]
  exact real_absorb _ _ _ _ hX0 hP1 (by positivity) hreal

private theorem rankHistoryMark_meas' {T : Type} [MeasurableSpace T] {ζ : Measure Level}
    [IsFiniteMeasure ζ] {x : T → ℝ} {q : T → Level} (hx : Measurable x) (hq : Measurable q)
    (o : Option ℝ) : Measurable (rankHistoryMark ζ x q o) := by
  cases o with
  | none => exact hq
  | some v => exact (rankMark_measurable ζ v).comp hx

private theorem D_N_pos {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    0 < x.D.N := by
  have hN : x.D.N = n := x.time.1
  have := x.size
  omega

private theorem offset_mem {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (w : History.Word)
    (hw : w.length ≤ x.d) (i : Fin (u.len w)) (v : ℝ) (hv : u.offsets w i = some v) :
    v ∈ Icc (0 : ℝ) (2 * upperRankShift x.r x.A x.d) := by
  have hr : 0 < x.r := SKSharp.radius_pos (D_N_pos x)
  have hA0 : 0 < x.A := by linarith [x.one]
  have hL : 0 < upperRankShift x.r x.A x.d := upperRankShift_pos hr hA0 x.d
  unfold SKSharp.ShortRun.offsets at hv
  split_ifs at hv with h1 h2
  · cases hv
    exact ⟨le_rfl, by linarith⟩
  · have hmem : v ∈ upperHistoryShifts x.r x.A w :=
      List.mem_reverse.1 (List.mem_iff_getElem?.2 ⟨_, hv⟩)
    exact upperHistoryShifts_mem hr hA0 (by omega) hmem

private theorem mass_le_one {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (hu : u.Valid) :
    u.χ.real univ ≤ 1 := by
  have := hu.finite
  have := hu.listFinite
  have := freeMeasure_finite_reserve x.D
  obtain ⟨cb, hcb⟩ := hu.caps
  have hfree : x.η₀ ≤ freeMeasure x.D := x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self
  have hζfree : u.ζ ≤ freeMeasure x.D := hcb.sub.trans hfree
  have hMle : u.ζ.real univ ≤ 1 := by
    have h1 : u.ζ.real univ ≤ (freeMeasure x.D).real univ :=
      ENNReal.toReal_mono (measure_ne_top _ _) ((Measure.le_iff'.mp hζfree) univ)
    linarith [freeMeasure_real_univ_reserve x.D, x.D.floorRange.1]
  have hx : Measurable u.o := hu.growth.rankMeas
  have hmap := (Measure.le_iff'.mp hu.scheduled) univ
  rw [Measure.map_apply hx MeasurableSet.univ, preimage_univ] at hmap
  have hr : 0 < x.r := SKSharp.radius_pos (D_N_pos x)
  have hA0 : 0 < x.A := by linarith [x.one]
  have hsub : scheduledRanks u.ζ x.r x.A x.d u.j ⊆ Ioo (0:ℝ) (u.ζ.real univ) := by
    intro y hy
    have hy0 := (goodRanks_shift hy).1 0 ⟨le_rfl, by linarith [upperRankShift_pos hr hA0 x.d]⟩
    simpa using hy0
  have hvol : scheduledRankLaw u.ζ x.r x.A x.d u.j univ ≤ ENNReal.ofReal 1 := by
    rw [scheduledRankLaw, Measure.restrict_apply_univ]
    calc volume (scheduledRanks u.ζ x.r x.A x.d u.j)
        ≤ volume (Ioo (0:ℝ) (u.ζ.real univ)) := measure_mono hsub
      _ = ENNReal.ofReal (u.ζ.real univ) := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hMle
  have hfin1 : u.χ univ ≤ ENNReal.ofReal 1 := hmap.trans hvol
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one hfin1

private theorem weight_core {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (hu : u.Valid)
    (f : SKSharp.ShortFrame x) (w : History.Word) (hw : w.length ≤ x.d)
    (a K : ℕ) (hDel : x.Delayed Z K) (hdom : u.SideDom f w a) :
    u.Weighted f w (K + (a + 2)) := by
  have := hu.finite
  have := hu.listFinite
  have hN2 : 2 ≤ x.D.N := by have := f.size; have := f.hm; omega
  have hρ : 0 < x.D.ρ := f.ht.1
  have hr : 0 < x.r := SKSharp.radius_pos (D_N_pos x)
  have hA0 : 0 < x.A := by linarith [x.one]
  have hχ1 := mass_le_one u hu
  have hx : Measurable u.o := hu.growth.rankMeas
  have hq : Measurable u.q := hu.growth.markMeas
  have hχo : u.χ.map u.o ≤ volume := hu.growth.rankDom
  have hqζ : u.χ.map u.q ≤ u.ζ := hu.growth.markDom
  obtain ⟨cb, hcb⟩ := hu.caps
  have hζη : u.ζ ≤ x.η₀ := hcb.sub

  have hwin : ∀ᵐ z ∂u.χ, u.o z ∈ scheduledRanks u.ζ x.r x.A x.d u.j :=
    ae_of_ae_map hx.aemeasurable
      ((ae_restrict_mem (scheduledRanks_measurable (ζ := u.ζ) x.r x.A x.d u.j)).filter_mono
        (ae_mono hu.scheduled))
  have hwinU : ∀ᵐ z ∂u.χ, ∀ v ∈ Icc (0:ℝ) (2 * upperRankShift x.r x.A x.d),
      u.o z + v ∈ Ioo (0:ℝ) (u.ζ.real univ) := by
    filter_upwards [hwin] with z hz
    intro v hv
    exact (goodRanks_shift hz).1 v hv
  have hact : ∀ i : Fin (u.len w), rankHistoryActive u.ζ u.o u.χ (u.offsets w i) := by
    intro i
    cases hi : u.offsets w i with
    | none => exact trivial
    | some v => exact hwinU.mono fun z hz => hz v (offset_mem u w hw i v hi)
  have hmarg : ∀ i : Fin (u.len w),
      u.χ.map (rankHistoryMark u.ζ u.o u.q (u.offsets w i)) ≤ u.ζ :=
    fun i => rankHistory_marginal hx hχo hqζ (hact i)
  have hmeas : ∀ i : Fin (u.len w), Measurable (fun z => u.past w z i) :=
    fun i => rankHistoryMark_meas' hx hq (u.offsets w i)
  have hηslot : ∀ i : Fin (u.len w), u.χ.map (fun z => u.past w z i) ≤ x.η₀ :=
    fun i => (hmarg i).trans hζη

  have hslot : ∀ i : Fin (u.len w), ∃ (b : SKSharp.Path.Budget) (v : ℝ), 0 < v ∧
      b.Valid x.D u.χ (fun z => u.past w z i) ∧ b.h = Real.sqrt x.r ∧ b.w = x.W ∧
      b.j + 1 = 2 * (w.length + 2) ∧
      SKSharp.Moving.primary b v ≤ SKSharp.Sides.price w.length K ∧
      SKSharp.Moving.secondary b v ≤ x.r ^ 12 := by
    intro i
    obtain ⟨b, v, hv, hd, hb, hwb, hj, hprim, hsec, -⟩ :=
      hDel u.χ (fun z => u.past w z i) (hmeas i) (hηslot i) w.length hw
        (2 * (w.length + 2)) (by omega) (even_two_mul _) (by omega)
    exact ⟨b, v, hv, hd, hb, hwb, hj, hprim, hsec⟩
  choose b v hv hd hb hwb hj hprim hsec using hslot
  have hcost : ∀ i : Fin (u.len w), SKSharp.Moving.Cost (SKSharp.Path.law x.D) u.χ
      (fun z => fun ω => SKSharp.Path.sidePair x.D (u.past w z i) x.W (2 * (w.length + 2)) ω)
      (SKSharp.Sides.price w.length K) (x.r ^ 12) := by
    intro i
    have hh : 0 ≤ (b i).h := by rw [hb i]; exact Real.sqrt_nonneg _
    have hat : ∀ᵐ z ∂u.χ, SKSharp.Moving.AtCut x.D (b i) (u.past w z i) 0
        (SKSharp.Path.sidePair x.D (u.past w z i) (b i).w ((b i).j + 1)) :=
      Filter.Eventually.of_forall fun z =>
        SKSharp.Moving.Readout.atCut (SKSharp.Moving.Readout.both hN2 hρ hh)
    have c := SKSharp.Moving.cost_cut (hd i) (hv i) 0 hat
    rw [hwb i, hj i] at c
    exact c.enlarge (hprim i) (hsec i)
  have hsum := SKSharp.Moving.Cost.sum_uniform (s := (Finset.univ : Finset (Fin (u.len w))))
    (f := fun i z ω => SKSharp.Path.sidePair x.D (u.past w z i) x.W (2 * (w.length + 2)) ω)
    (fun i _ => hcost i)
  have hone := SKSharp.Moving.Cost.one (P := SKSharp.Path.law x.D) (χ := u.χ) hχ1
  have hB0 : 0 ≤ SKSharp.Sides.price w.length a := by
    unfold SKSharp.Sides.price; positivity
  have hsc := (hone.add hsum).scale hB0
  have hcard : (Finset.univ : Finset (Fin (u.len w))).card ≤ w.length + 2 := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hseed : u.seed ≤ 2 := by
      unfold SKSharp.ShortRun.seed; split_ifs <;> norm_num
    show w.length + u.seed ≤ w.length + 2
    omega
  obtain ⟨hmain, herr⟩ := price_absorb w.length a K
    (Finset.univ : Finset (Fin (u.len w))).card hcard
  have herr' : SKSharp.Sides.price w.length a * (0 + ((Finset.univ : Finset (Fin (u.len w))).card : ℝ)
      * x.r ^ 12) ≤ SKSharp.Sides.price w.length (K + (a + 2)) * x.r ^ 12 := by
    have h12 : (0:ℝ) ≤ x.r ^ 12 := by positivity
    calc SKSharp.Sides.price w.length a * (0 + ((Finset.univ : Finset (Fin (u.len w))).card : ℝ)
          * x.r ^ 12)
        = (SKSharp.Sides.price w.length a * ((Finset.univ : Finset (Fin (u.len w))).card : ℝ))
          * x.r ^ 12 := by ring
      _ ≤ SKSharp.Sides.price w.length (K + (a + 2)) * x.r ^ 12 :=
          mul_le_mul_of_nonneg_right herr h12
  have hb' : ∀ᵐ z ∂u.χ, MemLp (u.side f w z) ⊤ (SKSharp.Path.law x.D) ∧
      0 ≤ᵐ[SKSharp.Path.law x.D] u.side f w z ∧
      ∀ᵐ ω ∂(SKSharp.Path.law x.D), (u.side f w z) ω ^ 2 ≤
        (fun z ω => SKSharp.Sides.price w.length a *
          (1 + ∑ i, SKSharp.Path.sidePair x.D (u.past w z i) x.W (2 * (w.length + 2)) ω)) z ω :=
    hdom.mono fun z hz => ⟨hz.2.1, hz.2.2.1, hz.2.2.2⟩
  have hWt := (hsc.enlarge hmain herr').toWeight hb'
  exact ⟨hWt, hdom.mono fun z hz => hz.1⟩

public theorem ShortShiftWeight : SKSharp.ShortShiftWeightStatement := by
  unfold SKSharp.ShortShiftWeightStatement SKSharp.ShortThen
  intro hD hDel Z _ s a
  unfold SKSharp.ShortDefectStatement SKSharp.ShortFrequently at hD
  unfold SKSharp.ShortDelayStatement at hDel
  obtain ⟨k0, hk0⟩ := (hD s).exists
  obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.1 (hDel Z s k0)
  refine Filter.eventually_atTop.2 ⟨K1 + (a + 2) + k0, fun k hk => ?_⟩
  filter_upwards [hK1 (k - (a + 2)) (by omega), hk0] with n hn hg
  intro x hxA u hu f w hw hP
  have hKA : ((k - (a + 2) : ℕ) : ℝ) ≤ x.A :=
    le_trans (by exact_mod_cast Nat.sub_le k (a + 2)) hxA
  have hk0A : (k0 : ℝ) ≤ x.A := le_trans (by exact_mod_cast (by omega : k0 ≤ k)) hxA
  have hWt := weight_core u hu f w hw a (k - (a + 2)) (hn x hKA (hg x hk0A f)) hP.2
  rwa [show k - (a + 2) + (a + 2) = k by omega] at hWt

end SKSharp.Short.Proofs
