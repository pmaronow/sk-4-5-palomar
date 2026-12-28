module
public import SX.Lower.Statements.MeanOff

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal
open SKSharp.Low SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.MarkedNames SKSharp.LowerFork

noncomputable section

private theorem mw_level_coe {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    ((SKSharp.Path.level y : Level) : ℝ) = y :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one hy)

private theorem mw_translated_zero (y : ℝ) :
    SKSharp.LowerFork.translatedMark 0 y = SKSharp.Path.level y := by
  unfold SKSharp.LowerFork.translatedMark
  rw [add_zero]

private def mw_q (z : ℝ × ℝ) : Level := SKSharp.Path.level (min z.1 z.2)
private def mw_t (z : ℝ × ℝ) : Level := SKSharp.Path.level (max z.1 z.2)

private theorem mw_shift_nonneg {P : Parameters} (X : Sample P) : 0 ≤ shift X.r X.d := by
  unfold shift
  exact mul_nonneg (mul_nonneg (by norm_num)
    (SKSharp.radius_pos (by have := X.hn; omega)).le) (by positivity)

private theorem mw_region_mem {P : Parameters} {X : Sample P} {g : ℕ}
    (hg : X.Geo g) {x : ℝ} (hx : x ∈ X.region) : x ∈ Ioo P.J.a P.J.c := by
  have hsupp := hg.supp x hx x ⟨le_rfl, by linarith [mw_shift_nonneg X]⟩
  exact hsupp.1

private theorem mw_region_mem01 {P : Parameters} {X : Sample P} {g : ℕ}
    (hg : X.Geo g) {x : ℝ} (hx : x ∈ X.region) : x ∈ Icc (0:ℝ) 1 := by
  have hc1 : P.J.c < 1 := lt_trans P.J.interior P.J.top.2
  have hxI := mw_region_mem hg hx
  exact ⟨by linarith [hxI.1, P.J.start], by linarith [hxI.2]⟩

private theorem mw_retained_gap {P : Parameters} {X : Sample P} {g : ℕ}
    (hg : X.Geo g) {x : ℝ} (hx : x ∈ X.region) :
    |SKSharp.realMean X.D X.D.profile x - x| ≤ 2 * X.r := by
  obtain ⟨i, hi, hxi⟩ := SKSharp.LowerFork.retainedRegion_witness hx
  have hbuf := SKSharp.LowerFork.retainedRegion_buffer hx
  have hη0 : 0 ≤ P.η := (Real.sqrt_nonneg _).trans hg.buf
  have hz : x ∈ Icc (P.J.a + P.η) (P.J.c - P.η) :=
    ⟨by linarith [hbuf.1], by linarith [hbuf.2]⟩
  have hn0 : 0 < X.n := by have := X.hn; omega
  have hr : 0 < X.r := SKSharp.radius_pos (by have := X.hn; omega)
  have hr1 : X.r ≤ 1 := SKSharp.radius_le hn0
  have hm := SKSharp.retained_multiscale hg.tiling X.ht.1 hr hr1 hg.buf hi hz
  have hd : SKSharp.Packing.distance (X.t i) X.L x = 0 := by
    unfold SKSharp.Packing.distance
    apply max_eq_left
    apply max_le <;> linarith [hxi.1, hxi.2]
  rw [hd, zero_div, add_zero, Real.sqrt_one, mul_one] at hm
  exact hm

private theorem mw_level_gap {P : Parameters} {X : Sample P} {g : ℕ}
    (hg : X.Geo g) {x : ℝ} (hx : x ∈ X.region) :
    |(varianceMap X.D (SKSharp.Path.level x) : ℝ) - x| ≤ 2 * X.r := by
  have hsupp := hg.supp x hx x ⟨le_rfl, by linarith [mw_shift_nonneg X]⟩
  have hx01 := mw_region_mem01 hg hx
  have hfree := hsupp.2.1
  obtain ⟨-, hinc, hscal, -, -, -, -, -, -, -, hfs, -⟩ := X.hc
  obtain ⟨-, -, h3⟩ := hfs (SKSharp.Path.level x) hfree
  have hE : |expectedSelfOverlap X.D (SKSharp.Path.level x) - x| ≤ 2 * X.r :=
    mw_retained_gap hg hx
  rw [mw_level_coe hx01] at h3
  have hc0 : 0 ≤ incidentVariance X.D / scalarSpeed X.D := div_nonneg hinc.le hscal.le
  have hc1 : incidentVariance X.D / scalarSpeed X.D ≤ 1 := by
    rw [div_le_one hscal]
    have hf : 0 ≤ fieldSpeed X.D.β X.D.ρ := by
      unfold fieldSpeed
      exact mul_nonneg (sq_nonneg _) X.ht.1.le
    unfold scalarSpeed
    linarith
  rw [h3, abs_mul, abs_of_nonneg hc0]
  calc incidentVariance X.D / scalarSpeed X.D *
        |expectedSelfOverlap X.D (SKSharp.Path.level x) - x|
      ≤ 1 * |expectedSelfOverlap X.D (SKSharp.Path.level x) - x| :=
        mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
    _ ≤ 2 * X.r := by rw [one_mul]; exact hE

private theorem mw_lip_step (ν : Measure Level) [IsFiniteMeasure ν] (s K lo hi : ℝ) (F : ℝ → ℝ)
    (hK : 0 < K)
    (hF : ∀ x : ℝ, lo ≤ x → x ≤ hi → ν.real {w : Level | (w:ℝ) ≤ x} = F x - s)
    (hdens : ∀ a b : ℝ, lo ≤ a → a ≤ b → b ≤ hi → F b - F a ≤ K * (b - a))
    (q t : Level) (hqt : q ≤ t) (hq : lo < (q:ℝ)) (ht : (t:ℝ) ≤ hi) :
    0 ≤ (s + ν.real (Iio t)) - (s + ν.real (Iio q)) ∧
    (s + ν.real (Iio t)) - (s + ν.real (Iio q)) ≤ K * ((t:ℝ) - q) ∧
    0 ≤ (s + ν.real (Iic t)) - (s + ν.real (Iic q)) ∧
    (s + ν.real (Iic t)) - (s + ν.real (Iic q)) ≤ K * ((t:ℝ) - q) := by
  have hqt' : (q:ℝ) ≤ t := Subtype.coe_le_coe.mpr hqt
  have hlo_t : lo ≤ (t:ℝ) := hq.le.trans hqt'
  have hq_hi : (q:ℝ) ≤ hi := hqt'.trans ht
  have hR : ∀ w : Level, lo ≤ (w:ℝ) → (w:ℝ) ≤ hi → ν.real (Iic w) = F w - s := by
    intro w h1 h2
    exact hF (w:ℝ) h1 h2
  have hRq := hR q hq.le hq_hi
  have hRt := hR t hlo_t ht
  have hmono_iic : ν.real (Iic q) ≤ ν.real (Iic t) :=
    measureReal_mono (Iic_subset_Iic.mpr hqt)
  have hmono_iio : ν.real (Iio q) ≤ ν.real (Iio t) :=
    measureReal_mono (Iio_subset_Iio hqt)
  have sandwich : ∀ q' : ℝ, lo ≤ q' → q' < (q:ℝ) →
      (s + ν.real (Iio t)) - (s + ν.real (Iio q)) ≤ F t - F q' := by
    intro q' h1 h2
    have hsub : {w : Level | (w:ℝ) ≤ q'} ⊆ Iio q := by
      intro w hw
      show w < q
      exact Subtype.coe_lt_coe.mp (lt_of_le_of_lt hw h2)
    have hA : ν.real {w : Level | (w:ℝ) ≤ q'} ≤ ν.real (Iio q) :=
      measureReal_mono hsub
    have hB : ν.real (Iio t) ≤ ν.real (Iic t) :=
      measureReal_mono Iio_subset_Iic_self
    have hC := hF q' h1 (by linarith)
    rw [hRt] at hB
    linarith
  constructor
  · linarith
  constructor
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hmin : 0 < min (ε / K) ((q:ℝ) - lo) := lt_min (div_pos hε hK) (by linarith)
    have hδ1 : min (ε / K) ((q:ℝ) - lo) ≤ ε / K := min_le_left _ _
    have hδ2 : min (ε / K) ((q:ℝ) - lo) ≤ (q:ℝ) - lo := min_le_right _ _
    have hq' : lo ≤ (q:ℝ) - min (ε / K) ((q:ℝ) - lo) := by linarith
    have hq'' : (q:ℝ) - min (ε / K) ((q:ℝ) - lo) < q := by linarith
    have key := sandwich _ hq' hq''
    have hd := hdens ((q:ℝ) - min (ε / K) ((q:ℝ) - lo)) t hq' (by linarith) ht
    have hKδ : K * min (ε / K) ((q:ℝ) - lo) ≤ ε := by
      calc K * min (ε / K) ((q:ℝ) - lo) ≤ K * (ε / K) :=
            mul_le_mul_of_nonneg_left hδ1 hK.le
        _ = ε := by field_simp
    have hexp : K * ((t:ℝ) - ((q:ℝ) - min (ε / K) ((q:ℝ) - lo))) =
        K * ((t:ℝ) - q) + K * min (ε / K) ((q:ℝ) - lo) := by ring
    linarith
  constructor
  · linarith
  · have hdq := hdens (q:ℝ) t hq.le hqt' ht
    linarith

private theorem mw_mem_uIcc_of_min_max {a b p : ℝ}
    (h1 : min a b ≤ p) (h2 : p ≤ max a b) : p ∈ uIcc a b := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]
    rw [min_eq_left h] at h1
    rw [max_eq_right h] at h2
    exact ⟨h1, h2⟩
  · rw [uIcc_of_ge h]
    rw [min_eq_right h] at h1
    rw [max_eq_left h] at h2
    exact ⟨h1, h2⟩

private theorem mw_abs_max_sub_min (a b : ℝ) : |max a b - min a b| = |b - a| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]
  · rw [max_eq_left h, min_eq_right h, abs_sub_comm]

private theorem mw_abs_sub_le_of_bounds (a b va vb L r : ℝ)
    (ha : |va - a| ≤ 2 * r) (hb : |vb - b| ≤ 2 * r) (hab : |b - a| ≤ L) :
    |va - vb| ≤ L + 4 * r := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  have h3 := abs_le.mp hab
  apply abs_le.mpr
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

public theorem MeanWindow : SKSharp.Low.MeanWindowStatement := by
  intro hnorm P g
  refine ⟨g + 3, ?_⟩
  change ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ X : Sample P, X.b = b → X.n = n → X.Geo g → X.Charts → X.Square →
      SKSharp.Low.MeanWindow X (g + 3)
  filter_upwards [] with b
  filter_upwards [] with n
  intro X hb hn hg hch hsq
  have hr : 0 < X.r := SKSharp.radius_pos (by have := X.hn; omega)
  have hLdef : X.L = X.r * X.b ^ 4 := rfl
  have hLpos : 0 < X.L := by
    rw [hLdef]
    exact mul_pos hr (pow_pos (by linarith [X.hb] : 0 < X.b) 4)
  have hrL : X.r ≤ X.L := by
    rw [hLdef]
    exact le_mul_of_one_le_right hr.le (one_le_pow₀ X.hb)
  have hG0 : (0:ℝ) < 2 ^ g := by positivity
  have hpowg : 1 ≤ (2:ℝ)^g := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hpow : (2:ℝ)^(g+3) = (2:ℝ)^g * 8 := by rw [pow_add]; norm_num
  have hcoef : (2:ℝ)^g ≤ (2:ℝ)^(g+3) := by rw [hpow]; nlinarith
  have hfive : 5 ≤ (2:ℝ)^(g+3) := by rw [hpow]; nlinarith
  have hQ : X.Q.levelClock = varianceMap X.D :=
    SKSharp.Heat.CompactRow.ofTrial_levelClock X.D (show 0 < X.n - 1 by have := X.hn; omega)
      X.ht X.hc
  have hsquareMass : X.square.real univ ≤ 1 := by
    have heq : X.square.real univ = X.χ.real univ := by
      rw [← hsq.fst]
      simp only [measureReal_def]
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
    rw [heq]
    exact hg.mass_le
  have hfin : IsFiniteMeasure (freeMeasure X.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite X.D.profile.val X.D.s
  have hs01 : X.D.s ∈ Icc (0:ℝ) 1 :=
    ⟨X.D.floorRange.1.le, by linarith [X.D.floorRange.2]⟩
  have hF : ∀ x : ℝ, P.J.a ≤ x → x ≤ P.J.c →
      (freeMeasure X.D).real {w : Level | (w:ℝ) ≤ x} = cdf X.D x - X.D.s := by
    intro x h1 h2
    have hc1 : P.J.c < 1 := lt_trans P.J.interior P.J.top.2
    exact QuantitativeFollowup.parisiFreeMeasure_real_cdf X.D.profile.val X.D.s x hs01
      X.D.profile.property ⟨by linarith [P.J.start], by linarith⟩
  have hdens : ∀ a b : ℝ, P.J.a ≤ a → a ≤ b → b ≤ P.J.c →
      cdf X.D b - cdf X.D a ≤ 2 ^ g * (b - a) :=
    fun a b h1 h2 h3 => hg.density a b h1 h2 h3
  refine ⟨?_, ?_, ?_, hsquareMass, ?_, ?_⟩
  · intro z
    change SKSharp.Path.level (min z.1 z.2 + 0) ≤ SKSharp.Path.level (max z.1 z.2 + 0)
    simpa using SKSharp.Path.level_mono min_le_max
  · change Measurable (fun z : ℝ × ℝ => translatedMark 0 (min z.1 z.2))
    exact (translatedMark_measurable 0).comp (measurable_fst.min measurable_snd)
  · change Measurable (fun z : ℝ × ℝ => translatedMark 0 (max z.1 z.2))
    exact (translatedMark_measurable 0).comp (measurable_fst.max measurable_snd)
  · intro q
    have hmono := @SKSharp.Heat.Placement.measureReal_mono_eventually
      (ℝ × ℝ) _ X.square hsq.finite
      {z | q ∈ Icc (meanLo z) (meanHi z)}
      {z | (q:ℝ) ∈ uIcc z.1 z.2} ?_
    refine hmono.trans (hsq.cross (q:ℝ))
    · filter_upwards [hsq.supported] with z hz hmem
      have hy1r : min z.1 z.2 ∈ X.region := by
        rcases min_choice z.1 z.2 with h | h
        · rw [h]; exact hz.1
        · rw [h]; exact hz.2.1
      have hy2r : max z.1 z.2 ∈ X.region := by
        rcases max_choice z.1 z.2 with h | h
        · rw [h]; exact hz.1
        · rw [h]; exact hz.2.1
      have hy1 := mw_region_mem01 hg hy1r
      have hy2 := mw_region_mem01 hg hy2r
      have hqc : ((mw_q z : Level) : ℝ) = min z.1 z.2 := mw_level_coe hy1
      have htc : ((mw_t z : Level) : ℝ) = max z.1 z.2 := mw_level_coe hy2
      have h1 : min z.1 z.2 ≤ (q:ℝ) := by
        have h := Subtype.coe_le_coe.mpr hmem.1
        have heq : meanLo z = mw_q z := by
          simp [meanLo, mw_q, SKSharp.LowerFork.translatedMark]
        rw [heq] at h
        change (mw_q z : ℝ) ≤ (q:ℝ) at h
        rwa [hqc] at h
      have h2 : (q:ℝ) ≤ max z.1 z.2 := by
        have h := Subtype.coe_le_coe.mpr hmem.2
        have heq : meanHi z = mw_t z := by
          simp [meanHi, mw_t, SKSharp.LowerFork.translatedMark]
        rw [heq] at h
        change (q:ℝ) ≤ (mw_t z:ℝ) at h
        rwa [htc] at h
      exact mw_mem_uIcc_of_min_max h1 h2
  · filter_upwards [hsq.supported] with z hz
    have hy1r : min z.1 z.2 ∈ X.region := by
      rcases min_choice z.1 z.2 with h | h
      · rw [h]; exact hz.1
      · rw [h]; exact hz.2.1
    have hy2r : max z.1 z.2 ∈ X.region := by
      rcases max_choice z.1 z.2 with h | h
      · rw [h]; exact hz.1
      · rw [h]; exact hz.2.1
    have hy1 := mw_region_mem01 hg hy1r
    have hy2 := mw_region_mem01 hg hy2r
    have hqc : ((mw_q z : Level) : ℝ) = min z.1 z.2 := mw_level_coe hy1
    have htc : ((mw_t z : Level) : ℝ) = max z.1 z.2 := mw_level_coe hy2
    have hqt : mw_q z ≤ mw_t z := Subtype.coe_le_coe.mp (by rw [hqc, htc]; exact min_le_max)
    have hdiff : |min z.1 z.2 - max z.1 z.2| ≤ X.L := by
      rw [abs_sub_comm, mw_abs_max_sub_min]
      exact hz.2.2
    have hcl1 := mw_level_gap hg hy1r
    have hcl2 := mw_level_gap hg hy2r
    have hclock : |(varianceMap X.D (mw_t z) : ℝ) - (varianceMap X.D (mw_q z) : ℝ)| ≤
        X.L + 4 * X.r :=
      mw_abs_sub_le_of_bounds (max z.1 z.2) (min z.1 z.2) _ _ X.L X.r hcl2 hcl1 hdiff
    have hleft := @mw_lip_step (freeMeasure X.D) hfin X.D.s (2 ^ g) P.J.a P.J.c
      (fun x => cdf X.D x) (by positivity) hF hdens (mw_q z) (mw_t z) hqt
      (by rw [hqc]; exact (mw_region_mem hg hy1r).1)
      (by rw [htc]; exact (mw_region_mem hg hy2r).2.le)
    have hdiffR : ((mw_t z : Level):ℝ) - mw_q z ≤ X.L := by
      rw [htc, hqc]
      exact (le_abs_self _).trans (by rw [mw_abs_max_sub_min]; exact hz.2.2)
    have hweightL : |X.meanWeights.left (mw_t z) - X.meanWeights.left (mw_q z)| ≤
        (2:ℝ)^g * X.L := by
      change |(X.D.s + (freeMeasure X.D).real (Iio (mw_t z))) -
        (X.D.s + (freeMeasure X.D).real (Iio (mw_q z)))| ≤ _
      rw [abs_of_nonneg hleft.1]
      exact (hleft.2.1.trans (mul_le_mul_of_nonneg_left hdiffR (by positivity)))
    have hweightR : |X.meanWeights.right (mw_t z) - X.meanWeights.right (mw_q z)| ≤
        (2:ℝ)^g * X.L := by
      change |(X.D.s + (freeMeasure X.D).real (Iic (mw_t z))) -
        (X.D.s + (freeMeasure X.D).real (Iic (mw_q z)))| ≤ _
      rw [abs_of_nonneg hleft.2.2.1]
      exact (hleft.2.2.2.trans (mul_le_mul_of_nonneg_left hdiffR (by positivity)))
    have hclock' : |(X.Q.levelClock (meanHi z):ℝ) - X.Q.levelClock (meanLo z)| ≤
        (2:ℝ)^(g+3) * X.L := by
      rw [hQ]
      have hbound : X.L + 4 * X.r ≤ 5 * X.L := by linarith [hrL]
      have hbound' : 5 * X.L ≤ (2:ℝ)^(g+3) * X.L :=
        mul_le_mul_of_nonneg_right hfive (le_of_lt hLpos)
      simpa [meanHi, meanLo, mw_t, mw_q, SKSharp.LowerFork.translatedMark] using
        (hclock.trans (hbound.trans hbound'))
    have hleft' : |X.meanWeights.left (meanHi z) - X.meanWeights.left (meanLo z)| ≤
        (2:ℝ)^(g+3) * X.L := by
      simpa [meanHi, meanLo, mw_t, mw_q, SKSharp.LowerFork.translatedMark] using
        (hweightL.trans (mul_le_mul_of_nonneg_right hcoef (le_of_lt hLpos)))
    have hright' : |X.meanWeights.right (meanHi z) - X.meanWeights.right (meanLo z)| ≤
        (2:ℝ)^(g+3) * X.L := by
      simpa [meanHi, meanLo, mw_t, mw_q, SKSharp.LowerFork.translatedMark] using
        (hweightR.trans (mul_le_mul_of_nonneg_right hcoef (le_of_lt hLpos)))
    have hlo : meanLo z ∈ Ioo (0:Level) 1 := by
      have hreal : ((meanLo z : Level):ℝ) = min z.1 z.2 := by
        simpa [meanLo, SKSharp.LowerFork.translatedMark] using mw_level_coe hy1
      have hI : min z.1 z.2 ∈ Ioo (0:ℝ) 1 := by
        rcases min_choice z.1 z.2 with h | h
        · rw [h]
          have hrgn := mw_region_mem hg hz.1
          exact ⟨by linarith [hrgn.1, P.J.start],
            by linarith [hrgn.2, P.J.interior, P.J.top.2]⟩
        · rw [h]
          have hrgn := mw_region_mem hg hz.2.1
          exact ⟨by linarith [hrgn.1, P.J.start],
            by linarith [hrgn.2, P.J.interior, P.J.top.2]⟩
      have hI0 : ((0:Level):ℝ) < (meanLo z:ℝ) := by rw [hreal]; exact hI.1
      have hI1 : (meanLo z:ℝ) < ((1:Level):ℝ) := by rw [hreal]; exact hI.2
      exact ⟨Subtype.coe_lt_coe.mp hI0, Subtype.coe_lt_coe.mp hI1⟩
    have hhi : meanHi z ∈ Ioo (0:Level) 1 := by
      have hreal : ((meanHi z : Level):ℝ) = max z.1 z.2 := by
        simpa [meanHi, SKSharp.LowerFork.translatedMark] using mw_level_coe hy2
      have hI : max z.1 z.2 ∈ Ioo (0:ℝ) 1 := by
        rcases max_choice z.1 z.2 with h | h
        · rw [h]
          have hrgn := mw_region_mem hg hz.1
          exact ⟨by linarith [hrgn.1, P.J.start],
            by linarith [hrgn.2, P.J.interior, P.J.top.2]⟩
        · rw [h]
          have hrgn := mw_region_mem hg hz.2.1
          exact ⟨by linarith [hrgn.1, P.J.start],
            by linarith [hrgn.2, P.J.interior, P.J.top.2]⟩
      have hI0 : ((0:Level):ℝ) < (meanHi z:ℝ) := by rw [hreal]; exact hI.1
      have hI1 : (meanHi z:ℝ) < ((1:Level):ℝ) := by rw [hreal]; exact hI.2
      exact ⟨Subtype.coe_lt_coe.mp hI0, Subtype.coe_lt_coe.mp hI1⟩
    exact ⟨⟨hlo, hhi⟩, hleft', hright', hclock'⟩

end

end SKSharp.Lower.Proofs
