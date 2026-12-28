module
public import SX.Lower.Statements.Cubic

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter
open scoped Classical
open SKSharp SKSharp.Low SKUpper

noncomputable section

private theorem tiling_length_le_one {β : ℝ} {J : SKSharp.Core β} {n : ℕ} {l : Fin n → ℝ} {L : ℝ}
    (d : SKSharp.Tiling J l L) : L ≤ 1 := by
  have hL := d.length
  have hc := d.cover
  have ht := d.total
  have hw := J.width
  have hn : (1:ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      rw [Nat.cast_zero, zero_mul] at hc
      linarith
    · exact_mod_cast h0
  have := le_mul_of_one_le_left hL.le hn
  linarith

private theorem level_coe {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    ((SKSharp.Path.level y : Level) : ℝ) = y :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one hy)

private theorem measurable_level : Measurable SKSharp.Path.level := by
  unfold SKSharp.Path.level
  exact (continuous_projIcc (h := zero_le_one)).measurable

private def nilTime : Fin 0 → Level := fun i => i.elim0

private theorem translated_zero (y : ℝ) :
    SKSharp.LowerFork.translatedMark 0 y = SKSharp.Path.level y := by
  unfold SKSharp.LowerFork.translatedMark
  rw [add_zero]

private theorem times_nil_eq {P : Parameters} (X : Sample P) (y : ℝ) :
    X.times [] false y = (nilTime, SKSharp.Path.level y) := by
  refine Prod.ext ?_ ?_
  · funext i
    exact absurd i.2 (by simp)
  · exact translated_zero y

private def qOf (z : ℝ × ℝ) : Level := SKSharp.Path.level (min z.1 z.2)
private def tOf (z : ℝ × ℝ) : Level := SKSharp.Path.level (max z.1 z.2)

private theorem abs_sorted (F : Level → ℝ) (a b c : ℝ) :
    |F (SKSharp.Path.level b) / c - F (SKSharp.Path.level a) / c| =
      |(F (SKSharp.Path.level (max a b)) - F (SKSharp.Path.level (min a b))) / c| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]
    congr 1
    ring
  · rw [max_eq_left h, min_eq_right h]
    have e : F (SKSharp.Path.level b) / c - F (SKSharp.Path.level a) / c =
        -((F (SKSharp.Path.level a) - F (SKSharp.Path.level b)) / c) := by ring
    rw [e, abs_neg]

private theorem pa_sub (K : Cavity.Labels) (j : ℕ) (f g : Cavity.Labels → ℝ) :
    Cavity.poolAverage K j (fun A => f A - g A) =
      Cavity.poolAverage K j f - Cavity.poolAverage K j g := by
  unfold Cavity.poolAverage
  rw [← mul_sub, ← Finset.sum_sub_distrib]

private theorem abs_sub_le_of_bounds (a b va vb L r : ℝ)
    (ha : |va - a| ≤ 2 * r) (hb : |vb - b| ≤ 2 * r) (hab : |b - a| ≤ L) :
    |va - vb| ≤ L + 4 * r := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  have h3 := abs_le.mp hab
  apply abs_le.mpr
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

private theorem abs_max_sub_min (a b : ℝ) : |max a b - min a b| = |b - a| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]
  · rw [max_eq_left h, min_eq_right h, abs_sub_comm]

private theorem mem_uIcc_of_min_max {a b p : ℝ} (h1 : min a b ≤ p) (h2 : p ≤ max a b) :
    p ∈ uIcc a b := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]
    rw [min_eq_left h] at h1
    rw [max_eq_right h] at h2
    exact ⟨h1, h2⟩
  · rw [uIcc_of_ge h]
    rw [min_eq_right h] at h1
    rw [max_eq_left h] at h2
    exact ⟨h1, h2⟩

private theorem radius_pos_of {P : Parameters} (X : Sample P) : 0 < X.r :=
  SKSharp.radius_pos (by have := X.hn; omega)

private theorem shift_nonneg {P : Parameters} (X : Sample P) :
    0 ≤ SKSharp.LowerFork.shift X.r X.d := by
  unfold SKSharp.LowerFork.shift
  exact mul_nonneg (mul_nonneg (by norm_num) (radius_pos_of X).le) (by positivity)

private theorem region_mem {P : Parameters} {X : Sample P} {G : ℕ} (hg : X.Geo G)
    {x : ℝ} (hx : x ∈ X.region) : x ∈ Ioo P.J.a P.J.c := by
  have hsupp := hg.supp x hx x ⟨le_rfl, by linarith [shift_nonneg X]⟩
  exact hsupp.1

private theorem region_mem01 {P : Parameters} {X : Sample P} {G : ℕ} (hg : X.Geo G)
    {x : ℝ} (hx : x ∈ X.region) : x ∈ Icc (0:ℝ) 1 := by
  have hc1 : P.J.c < 1 := lt_trans P.J.interior P.J.top.2
  have hxI := region_mem hg hx
  exact ⟨by linarith [hxI.1, P.J.start], by linarith [hxI.2]⟩

private theorem retained_gap {P : Parameters} {X : Sample P} {G : ℕ}
    (hg : X.Geo G) {x : ℝ} (hx : x ∈ X.region) :
    |SKSharp.realMean X.D X.D.profile x - x| ≤ 2 * X.r := by
  obtain ⟨i, hi, hxi⟩ := SKSharp.LowerFork.retainedRegion_witness hx
  have hbuf := SKSharp.LowerFork.retainedRegion_buffer hx
  have hη0 : 0 ≤ P.η := (Real.sqrt_nonneg _).trans hg.buf
  have hz : x ∈ Icc (P.J.a + P.η) (P.J.c - P.η) :=
    ⟨by linarith [hbuf.1], by linarith [hbuf.2]⟩
  have hn0 : 0 < X.n := by have := X.hn; omega
  have hr : 0 < X.r := radius_pos_of X
  have hr1 : X.r ≤ 1 := SKSharp.radius_le hn0
  have hm := SKSharp.retained_multiscale hg.tiling X.ht.1 hr hr1 hg.buf hi hz
  have hd : SKSharp.Packing.distance (X.t i) X.L x = 0 := by
    unfold SKSharp.Packing.distance
    apply max_eq_left
    apply max_le <;> linarith [hxi.1, hxi.2]
  rw [hd, zero_div, add_zero, Real.sqrt_one, mul_one] at hm
  exact hm

private theorem level_gap {P : Parameters} {X : Sample P} {G : ℕ}
    (hg : X.Geo G) {x : ℝ} (hx : x ∈ X.region) :
    |(varianceMap X.D (SKSharp.Path.level x) : ℝ) - x| ≤ 2 * X.r := by
  have hsupp := hg.supp x hx x ⟨le_rfl, by linarith [shift_nonneg X]⟩
  have hx01 := region_mem01 hg hx
  have hfree := hsupp.2.1
  obtain ⟨-, hinc, hscal, -, -, -, -, -, -, -, hfs, -⟩ := X.hc
  obtain ⟨-, -, h3⟩ := hfs (SKSharp.Path.level x) hfree
  have hE : |expectedSelfOverlap X.D (SKSharp.Path.level x) - x| ≤ 2 * X.r :=
    retained_gap hg hx
  rw [level_coe hx01] at h3
  have hc0 : 0 ≤ incidentVariance X.D / scalarSpeed X.D := div_nonneg hinc.le hscal.le
  have hc1' : incidentVariance X.D / scalarSpeed X.D ≤ 1 := by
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
        mul_le_mul_of_nonneg_right hc1' (abs_nonneg _)
    _ ≤ 2 * X.r := by rw [one_mul]; exact hE

private theorem lip_step (ν : Measure Level) [IsFiniteMeasure ν] (s K lo hi : ℝ) (F : ℝ → ℝ)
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

private theorem cost_bound {P : Parameters} (X : Sample P) (hr : 0 < X.r)
    (hL1 : X.L ≤ 1) (D : ℕ) (hD : 2 * P.A + 2 ≤ (2:ℝ)^D) :
    2 * X.L * (SKUpper.defect X.D + X.r^3) ≤ (2:ℝ)^D * X.r^3 := by
  have hsm : SKUpper.defect X.D ≤ P.A * (X.r / X.b^3)^2 := X.small
  have hb : 1 ≤ X.b := X.hb
  have hbpos : 0 < X.b := by linarith
  have hbne : X.b ≠ 0 := hbpos.ne'
  have hLdef : X.L = X.r * X.b^4 := rfl
  have hL0 : 0 ≤ X.L := by
    rw [hLdef]
    exact mul_nonneg hr.le (by positivity)
  have h1 : 2 * X.L * SKUpper.defect X.D ≤ 2 * X.L * (P.A * (X.r / X.b^3)^2) :=
    mul_le_mul_of_nonneg_left hsm (by linarith)
  have h2 : X.L * (X.r / X.b^3)^2 = X.r^3 / X.b^2 := by
    rw [hLdef]
    field_simp
  have h3 : X.r^3 / X.b^2 ≤ X.r^3 :=
    div_le_self (pow_nonneg hr.le 3) (one_le_pow₀ hb)
  have h4 : 2 * X.L * (P.A * (X.r / X.b^3)^2) = 2 * P.A * (X.r^3 / X.b^2) := by
    rw [← h2]
    ring
  have h5 : 2 * P.A * (X.r^3 / X.b^2) ≤ 2 * P.A * X.r^3 :=
    mul_le_mul_of_nonneg_left h3 (by linarith [P.hA])
  have h6 : X.L * X.r^3 ≤ 1 * X.r^3 := mul_le_mul_of_nonneg_right hL1 (pow_nonneg hr.le 3)
  have h7 : 2 * P.A * X.r^3 + 2 * X.r^3 ≤ (2:ℝ)^D * X.r^3 := by
    have := mul_le_mul_of_nonneg_right hD (pow_nonneg hr.le 3)
    linarith [this, show (2 * P.A + 2) * X.r^3 = 2 * P.A * X.r^3 + 2 * X.r^3 by ring]
  have h8 : 2 * X.L * (SKUpper.defect X.D + X.r^3) =
      2 * X.L * SKUpper.defect X.D + 2 * (X.L * X.r^3) := by ring
  linarith [h1, h4, h5, h6, h7, h8]

private noncomputable def PA {P : Parameters} (X : Sample P) (p : Level) : ℝ :=
  Cavity.poolAverage (Finset.range 4) 3 (fun A => (X.Q.alpha / 2) ^ A.card *
    X.cubicRun (none, false) (none, true)
      (fun (_ : JointName 0 → QuantitativePaper.Configuration X.D.N) => (1:ℝ)) A
      (jointTree (nilTime, p)))

private theorem fresh_nil {P : Parameters} (X : Sample P) (y : ℝ) :
    X.fresh [] false y = PA X (SKSharp.Path.level y) / (Nat.factorial 3 : ℝ) := by
  unfold Sample.fresh PA Sample.cubicRun Sample.cubicWeights
  simp only [times_nil_eq]
  rfl

private theorem pa_diff {P : Parameters} (X : Sample P) (p q : Level) :
    Cavity.poolAverage (Finset.range 4) 3 (fun A => (X.Q.alpha / 2) ^ A.card *
      (X.cubicRun (none, false) (none, true)
          (fun (_ : JointName 0 → QuantitativePaper.Configuration X.D.N) => (1:ℝ)) A
          (jointTree (nilTime, p)) -
        X.cubicRun (none, false) (none, true)
          (fun (_ : JointName 0 → QuantitativePaper.Configuration X.D.N) => (1:ℝ)) A
          (jointTree (nilTime, q)))) =
      PA X p - PA X q := by
  unfold PA
  rw [← pa_sub]
  congr 1
  funext A
  ring

private theorem pt_ok {P : Parameters} {X : Sample P} (hch : X.Charts)
    (hd : depth ([] : History.Word) ≤ X.d) {y : ℝ} (hy : y ∈ X.region) :
    (nilTime, SKSharp.Path.level y) ∈ jointDomain X.D 0 (fun x1 x2 => x1 < x2) ∧
    jointExpect X.D X.ht.1 (jointTree (nilTime, SKSharp.Path.level y))
      (fun _ => |(1:ℝ)| ^ 21) = 1 := by
  have hdom := hch.strict [] hd false y hy
  rw [times_nil_eq] at hdom
  refine ⟨hdom, ?_⟩
  have h := hch.constant [] hd false y hy
  have hY : jointExpect X.D X.ht.1 (jointTree (X.times [] false y)) (X.test [] y) = 1 := by
    have : X.Y [] false y = 1 := by rw [h]; simp
    exact this
  rw [times_nil_eq] at hY
  have hf : (fun w : JointName 0 → QuantitativePaper.Configuration X.D.N => |(1:ℝ)| ^ 21) =
      X.test [] y := by
    funext w
    simp [Sample.test]
  rw [hf]
  exact hY

public theorem CubicSquare : SKSharp.Low.CubicSquareStatement := by
  intro _hnorm hreg P G
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (2 * P.A + 2 ^ G + 3 : ℝ) < (2:ℝ) ^ D := by
    refine ⟨⌈(2 * P.A + 2 ^ G + 3 : ℝ)⌉₊, ?_⟩
    have h1 : (2 * P.A + 2 ^ G + 3 : ℝ) ≤ ((⌈(2 * P.A + 2 ^ G + 3 : ℝ)⌉₊ : ℕ) : ℝ) :=
      Nat.le_ceil _
    have h2 : ((⌈(2 * P.A + 2 ^ G + 3 : ℝ)⌉₊ : ℕ) : ℝ) <
        (2:ℝ) ^ ⌈(2 * P.A + 2 ^ G + 3 : ℝ)⌉₊ := by
      exact_mod_cast Nat.lt_two_pow_self
    linarith
  refine ⟨D, fun X hg hch hsq => ⟨?_⟩⟩
  have hA : 0 < P.A := P.hA
  have hG0 : (0:ℝ) < 2 ^ G := by positivity
  have hD2 : 2 * P.A + 2 ≤ (2:ℝ) ^ D := by linarith
  have h3D : (3:ℝ) ≤ (2:ℝ) ^ D := by linarith
  have hGD : (2:ℝ) ^ G ≤ (2:ℝ) ^ D := by linarith
  have hprice : Sides.price 0 D = (2:ℝ) ^ D := by
    simp [Sides.price]
  have hr : 0 < X.r := radius_pos_of X
  have hb1 : 1 ≤ X.b := X.hb
  have hLdef : X.L = X.r * X.b ^ 4 := rfl
  have hL1 : X.L ≤ 1 := tiling_length_le_one hg.tiling
  have hLpos : 0 < X.L := by
    rw [hLdef]
    exact mul_pos hr (pow_pos (by linarith) 4)
  have hrL : X.r ≤ X.L := by
    rw [hLdef]
    exact le_mul_of_one_le_right hr.le (one_le_pow₀ hb1)
  have hd0 : depth ([] : History.Word) ≤ X.d := by simp [depth]

  have hfin : IsFiniteMeasure X.square := hsq.finite
  have hmass : X.square.real univ ≤ 1 := by
    have heq : X.square.real univ = X.χ.real univ := by
      rw [← hsq.fst]
      simp only [measureReal_def]
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
    rw [heq]
    exact hg.mass_le
  have hfresh := hreg P G X hg hch [] hd0 false
  have hint : Integrable (Sample.delta (X.fresh [] false)) X.square := by
    have hsnd : Integrable (fun z : ℝ × ℝ => X.fresh [] false z.2) X.square := by
      have h := hfresh
      rw [← hsq.snd] at h
      exact (integrable_map_measure h.aestronglyMeasurable measurable_snd.aemeasurable).mp h
    have hfst : Integrable (fun z : ℝ × ℝ => X.fresh [] false z.1) X.square := by
      have h := hfresh
      rw [← hsq.fst] at h
      exact (integrable_map_measure h.aestronglyMeasurable measurable_fst.aemeasurable).mp h
    exact hsnd.sub hfst
  have hcost : 2 * X.L * (SKUpper.defect X.D + X.r ^ 3) ≤ Sides.price 0 D * X.r ^ 3 := by
    rw [hprice]
    exact cost_bound X hr hL1 D hD2
  have hK : Sides.price 0 D * (2 * X.L) = (2:ℝ) ^ D * (2 * X.L) := by rw [hprice]

  have mq : Measurable qOf := measurable_level.comp (measurable_fst.min measurable_snd)
  have mt : Measurable tOf := measurable_level.comp (measurable_fst.max measurable_snd)

  haveI : IsFiniteMeasure (freeMeasure X.D) :=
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
      cdf X.D b - cdf X.D a ≤ 2 ^ G * (b - a) :=
    fun a b h1 h2 h3 => hg.density a b h1 h2 h3

  have hocc : ∀ p : Level, X.square.real {x : ℝ × ℝ | p ∈ Icc (qOf x) (tOf x)} ≤ 2 * X.L := by
    intro p
    refine le_trans ?_ (hsq.cross (p:ℝ))
    have hae : {x : ℝ × ℝ | p ∈ Icc (qOf x) (tOf x)} ≤ᵐ[X.square]
        {z : ℝ × ℝ | (p:ℝ) ∈ uIcc z.1 z.2} := by
      filter_upwards [hsq.supported] with z hz
      intro hmem
      have hz1 : z.1 ∈ Icc (0:ℝ) 1 := region_mem01 hg hz.1
      have hz2 : z.2 ∈ Icc (0:ℝ) 1 := region_mem01 hg hz.2.1
      have hy1 : min z.1 z.2 ∈ Icc (0:ℝ) 1 := by
        rcases min_choice z.1 z.2 with h | h <;> rw [h] <;> assumption
      have hy2 : max z.1 z.2 ∈ Icc (0:ℝ) 1 := by
        rcases max_choice z.1 z.2 with h | h <;> rw [h] <;> assumption
      have hqc : ((qOf z : Level) : ℝ) = min z.1 z.2 := level_coe hy1
      have htc : ((tOf z : Level) : ℝ) = max z.1 z.2 := level_coe hy2
      have h1 : min z.1 z.2 ≤ (p:ℝ) := by
        have := Subtype.coe_le_coe.mpr hmem.1
        rwa [hqc] at this
      have h2 : (p:ℝ) ≤ max z.1 z.2 := by
        have := Subtype.coe_le_coe.mpr hmem.2
        rwa [htc] at this
      exact mem_uIcc_of_min_max h1 h2
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)
  have hvalid : ∀ᵐ z ∂X.square, qOf z ≤ tOf z ∧ tOf z ∈ Icc (qOf z) (tOf z) ∧
      qOf z ∈ Icc (qOf z) (tOf z) ∧ (∀ i : Fin 0, nilTime i ∈ Icc (qOf z) (tOf z)) ∧
      X.cubicStep (qOf z) (tOf z) (Sides.price 0 D * (2 * X.L)) ∧
      ∀ p ∈ ({qOf z, tOf z} : Set Level),
        (nilTime, p) ∈ jointDomain X.D 0 (fun x1 x2 => x1 < x2) ∧
        jointExpect X.D X.ht.1 (jointTree (nilTime, p)) (fun w => |(1:ℝ)| ^ 21) ≤
          Sides.price 0 D := by
    filter_upwards [hsq.supported] with z hz
    have hz1 : z.1 ∈ X.region := hz.1
    have hz2 : z.2 ∈ X.region := hz.2.1
    have hzL : |z.2 - z.1| ≤ X.L := hz.2.2
    have hy1r : min z.1 z.2 ∈ X.region := by
      rcases min_choice z.1 z.2 with h | h <;> rw [h] <;> assumption
    have hy2r : max z.1 z.2 ∈ X.region := by
      rcases max_choice z.1 z.2 with h | h <;> rw [h] <;> assumption
    have hy1 := region_mem01 hg hy1r
    have hy2 := region_mem01 hg hy2r
    have hqc : ((qOf z : Level) : ℝ) = min z.1 z.2 := level_coe hy1
    have htc : ((tOf z : Level) : ℝ) = max z.1 z.2 := level_coe hy2
    have hqt : qOf z ≤ tOf z := Subtype.coe_le_coe.mp (by rw [hqc, htc]; exact min_le_max)
    have hdiff : |min z.1 z.2 - max z.1 z.2| ≤ X.L := by
      rw [abs_sub_comm, abs_max_sub_min]
      exact hzL
    have hcl1 := level_gap hg hy1r
    have hcl2 := level_gap hg hy2r
    have hclock : |(varianceMap X.D (tOf z) : ℝ) - (varianceMap X.D (qOf z) : ℝ)| ≤
        X.L + 4 * X.r :=
      abs_sub_le_of_bounds (max z.1 z.2) (min z.1 z.2) _ _ X.L X.r hcl2 hcl1 hdiff
    have hdiffR : (tOf z : ℝ) - (qOf z : ℝ) ≤ X.L := by
      rw [htc, hqc]
      exact (le_abs_self _).trans (by rw [abs_max_sub_min]; exact hzL)
    have hl := lip_step (freeMeasure X.D) X.D.s (2 ^ G) P.J.a P.J.c (fun x => cdf X.D x)
      (by positivity) hF hdens (qOf z) (tOf z) hqt
      (by rw [hqc]; exact (region_mem hg hy1r).1)
      (by rw [htc]; exact (region_mem hg hy2r).2.le)
    have hK0 : (0:ℝ) ≤ 2 ^ G := by positivity
    have hBig : (2:ℝ) ^ G * ((tOf z : ℝ) - (qOf z : ℝ)) ≤ (2:ℝ) ^ D * (2 * X.L) := by
      have h1 := mul_le_mul_of_nonneg_left hdiffR hK0
      have h2a : (2:ℝ) ^ G * X.L ≤ (2:ℝ) ^ D * X.L := mul_le_mul_of_nonneg_right hGD hLpos.le
      have h2b : (2:ℝ) ^ D * X.L ≤ (2:ℝ) ^ D * (2 * X.L) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hclockK : X.L + 4 * X.r ≤ (2:ℝ) ^ D * (2 * X.L) := by
      have h6 := mul_le_mul_of_nonneg_right h3D (by linarith : (0:ℝ) ≤ 2 * X.L)
      linarith
    have hQ : X.Q.levelClock = varianceMap X.D :=
      SKSharp.Heat.CompactRow.ofTrial_levelClock X.D (show 0 < X.n - 1 by have := X.hn; omega)
        X.ht X.hc
    have hQt : X.Q.levelClock (tOf z) = varianceMap X.D (tOf z) := congrFun hQ (tOf z)
    have hQq : X.Q.levelClock (qOf z) = varianceMap X.D (qOf z) := congrFun hQ (qOf z)
    have hstep : X.cubicStep (qOf z) (tOf z) (Sides.price 0 D * (2 * X.L)) := by
      rw [hK]
      unfold Sample.cubicStep
      refine ⟨?_, ?_, ?_⟩
      · show |(X.D.s + (freeMeasure X.D).real (Iio (qOf z))) -
            (X.D.s + (freeMeasure X.D).real (Iio (tOf z)))| ≤ _
        rw [abs_sub_comm, abs_of_nonneg hl.1]
        linarith [hl.2.1, hBig]
      · show |(X.D.s + (freeMeasure X.D).real (Iic (qOf z))) -
            (X.D.s + (freeMeasure X.D).real (Iic (tOf z)))| ≤ _
        rw [abs_sub_comm, abs_of_nonneg hl.2.2.1]
        linarith [hl.2.2.2, hBig]
      · rw [hQt, hQq]
        exact hclock.trans hclockK
    refine ⟨hqt, ⟨hqt, le_rfl⟩, ⟨le_rfl, hqt⟩, fun i => i.elim0, hstep, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · refine ⟨(pt_ok hch hd0 hy1r).1, ?_⟩
      show jointExpect X.D X.ht.1 (jointTree (nilTime, SKSharp.Path.level (min z.1 z.2)))
        (fun w => |(1:ℝ)| ^ 21) ≤ Sides.price 0 D
      rw [(pt_ok hch hd0 hy1r).2, hprice]
      linarith
    · refine ⟨(pt_ok hch hd0 hy2r).1, ?_⟩
      show jointExpect X.D X.ht.1 (jointTree (nilTime, SKSharp.Path.level (max z.1 z.2)))
        (fun w => |(1:ℝ)| ^ 21) ≤ Sides.price 0 D
      rw [(pt_ok hch hd0 hy2r).2, hprice]
      linarith
  have hvalue : ∀ᵐ z ∂X.square, |Sample.delta (X.fresh [] false) z| =
      |Cavity.poolAverage (Finset.range 4) 3 (fun A => (X.Q.alpha / 2) ^ A.card *
        (X.cubicRun (none, false) (none, true)
            (fun (_ : JointName 0 → QuantitativePaper.Configuration X.D.N) => (1:ℝ)) A
            (jointTree (nilTime, tOf z)) -
          X.cubicRun (none, false) (none, true)
            (fun (_ : JointName 0 → QuantitativePaper.Configuration X.D.N) => (1:ℝ)) A
            (jointTree (nilTime, qOf z)))) / (Nat.factorial 3 : ℝ)| := by
    refine ae_of_all _ fun z => ?_
    rw [pa_diff X (tOf z) (qOf z)]
    show |X.fresh [] false z.2 - X.fresh [] false z.1| =
      |(PA X (tOf z) - PA X (qOf z)) / (Nat.factorial 3 : ℝ)|
    rw [fresh_nil, fresh_nil]
    exact abs_sorted (PA X) z.1 z.2 (Nat.factorial 3 : ℝ)
  exact ⟨0, Nat.zero_le _, hfin, hmass, hint, 2 * X.L, hcost,
    fun _ => nilTime, qOf, tOf, qOf, tOf,
    fun (_ : ℝ × ℝ) (_ : JointName 0 → QuantitativePaper.Configuration X.D.N) => (1:ℝ),
    measurable_const, mq, mt, mq, mt, fun _ => measurable_const,
    fun _ => fun _ _ _ => rfl, hocc, hvalid, hvalue⟩

end

end SKSharp.Lower.Proofs
