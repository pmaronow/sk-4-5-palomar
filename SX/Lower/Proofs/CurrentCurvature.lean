module
public import SX.Lower.Statements.Current

namespace SKSharp.Lower.Proofs

open SKSharp.Low Set

private theorem shift_nonneg {r : ℝ} (hr : 0 ≤ r) (j : ℕ) : 0 ≤ LowerFork.shift r j := by
  unfold LowerFork.shift
  exact mul_nonneg (mul_nonneg (by norm_num) hr) (by positivity)

private theorem shift_mono {r : ℝ} (hr : 0 ≤ r) {j d : ℕ} (h : j ≤ d) :
    LowerFork.shift r j ≤ LowerFork.shift r d := by
  unfold LowerFork.shift
  have hm : 32 * (j + 1) ^ 2 ≤ 32 * (d + 1) ^ 2 :=
    Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega) 2)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hm)
    (mul_nonneg (by norm_num) hr)

private theorem width_ge {r : ℝ} (hr : 0 ≤ r) (j : ℕ) : r ≤ LowerFork.width r j := by
  unfold LowerFork.width
  exact le_mul_of_one_le_right hr (one_le_pow₀ (by norm_num))

private theorem width_nonneg {r : ℝ} (hr : 0 ≤ r) (j : ℕ) : 0 ≤ LowerFork.width r j :=
  hr.trans (width_ge hr j)

private theorem offset_range {P : Parameters} (X : SKSharp.Low.Sample P) (hr : 0 ≤ X.r)
    (s : History.Word) (e : Bool) :
    0 ≤ X.offset s e ∧ X.offset s e ≤ 2 * LowerFork.shift X.r (depth s) := by
  cases s with
  | nil =>
    have h0 := shift_nonneg hr (depth [])
    show (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 2 * LowerFork.shift X.r (depth [])
    exact ⟨le_rfl, by linarith⟩
  | cons a t =>
    have hd : depth (a :: t) = t.length := by simp [depth]
    have h0 := shift_nonneg hr t.length
    rw [hd]
    cases e
    · show (0:ℝ) ≤ LowerFork.shift X.r t.length ∧
        LowerFork.shift X.r t.length ≤ 2 * LowerFork.shift X.r t.length
      exact ⟨h0, by linarith⟩
    · show (0:ℝ) ≤ 2 * LowerFork.shift X.r t.length ∧
        2 * LowerFork.shift X.r t.length ≤ 2 * LowerFork.shift X.r t.length
      exact ⟨by linarith, le_rfl⟩

private theorem variance_eq_clock (D : SKUpper.Trial) (hc : SKSharp.WeakClock D) {z : ℝ}
    (hz : z ∈ Icc (0:ℝ) 1) (hf : SKSharp.Path.level z ∈ SKUpper.freeSupport D) :
    ((SKUpper.varianceMap D (SKSharp.Path.level z) : SKUpper.Level) : ℝ) =
      SKSharp.clock D D.profile z := by
  obtain ⟨-, -, hspd, -, -, -, -, -, hform, -, hfree, -⟩ := hc
  have hext := (hfree _ hf).1
  have hlev : ((SKSharp.Path.level z : SKUpper.Level) : ℝ) = z :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hreal : SKSharp.realMean D D.profile z =
      SKUpper.expectedSelfOverlap D (SKSharp.Path.level z) := rfl
  have hS : SKUpper.scalarSpeed D = SKUpper.fieldSpeed D.β D.ρ + SKUpper.incidentVariance D := rfl
  have hne : SKUpper.fieldSpeed D.β D.ρ + SKUpper.incidentVariance D ≠ 0 := by
    rw [← hS]
    exact hspd.ne'
  rw [hform, hext, hlev]
  unfold SKSharp.clock
  rw [hreal]
  unfold SKSharp.blend
  rw [hS]
  field_simp
  ring

private theorem point_bound {P : Parameters} (G : ℕ) (X : SKSharp.Low.Sample P)
    (hG : SKSharp.Low.Sample.Geo X G) (x : ℝ) (hx : x ∈ X.region) (j : ℕ) (hj : j ≤ X.d)
    (hη : 2 * LowerFork.shift X.r j ≤ P.η) (z : ℝ)
    (hz : z ∈ Icc x (x + 2 * LowerFork.shift X.r j)) :
    |SKUpper.rightCurvature X.D (SKUpper.varianceMap X.D (SKSharp.Path.level z))| ≤
      2 ^ G * (101 * LowerFork.width X.r j) := by
  have hn0 : 0 < X.n := by have := X.hn; omega
  have hr : 0 < X.r := radius_pos hn0
  have hr1 : X.r ≤ 1 := radius_le hn0
  have hN : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have hρ : 0 < X.D.ρ := X.ht.1
  have hβ : 1 < P.β := P.hβ
  have hβD : X.D.β = P.β := X.hβ
  have hb : 1 ≤ X.b := X.hb
  have hRr : X.r / X.b ^ 3 ≤ X.r := div_le_self hr.le (one_le_pow₀ hb)
  have hK : (0:ℝ) ≤ 2 ^ G := by positivity
  have hWC : SKSharp.WeakClock X.D := X.hc
  have hspd : SKUpper.scalarSpeed X.D ∈ Icc (P.β ^ 2 / 2) (P.β ^ 2) := by
    have := speedBounds X.D hN
    rwa [hβD] at this
  obtain ⟨v, -, hT⟩ := hG.scalar
  have hzd : z ∈ Icc x (x + 2 * LowerFork.shift X.r X.d) :=
    ⟨hz.1, hz.2.trans (by linarith [shift_mono hr.le hj])⟩
  obtain ⟨hzc, hzf, hzk⟩ := hG.supp x hx z hzd
  obtain ⟨i, hi, hxi⟩ := LowerFork.retainedRegion_witness hx
  have hsep := LowerFork.retained_separation (D := X.D) hG.tiling hρ hr hr1 hG.buf hi hxi j hη
  have hmean : |SKSharp.realMean X.D X.D.profile z - z| ≤ 100 * LowerFork.width X.r j :=
    hsep.2.2 z hz
  have hw1 := width_ge hr.le j
  have hcb := hT.curvature_core z ⟨hzc.1.le, hzc.2.le⟩ ⟨hzk.1.le, hzk.2.le⟩
  have hcurv : |SKSharp.Scalar.curvature (SKUpper.scalarSpeed X.D) (SKUpper.imageProfile X.D)
      (SKSharp.clock X.D X.D.profile z)| ≤ 2 ^ G * (101 * LowerFork.width X.r j) := by
    refine hcb.trans (mul_le_mul_of_nonneg_left ?_ hK)
    linarith
  have hz0 : 0 ≤ z := (P.J.start.trans hzc.1).le
  have hz1 : z ≤ 1 := by linarith [hzc.2, P.J.interior, P.J.top.2]
  have hvar := variance_eq_clock X.D hWC ⟨hz0, hz1⟩ hzf
  have hlt1 : ((SKUpper.varianceMap X.D (SKSharp.Path.level z) : SKUpper.Level) : ℝ) < 1 := by
    rw [hvar]
    linarith [hzk.2, P.J.interior, P.J.top.2]
  have hlt : SKUpper.varianceMap X.D (SKSharp.Path.level z) < 1 := hlt1
  have htr : SKUpper.ActualCurvatureRightCurvatureTraceStatement :=
    SKUpper.actualCurvatureRightCurvatureTrace_of_deps SKUpper.actualCurvatureCurvatureInterval
  have hdiff := ((htr P.β hβ _ hspd (SKUpper.imageProfile X.D)).1 _ hlt).2
  have hrc : SKUpper.rightCurvature X.D (SKUpper.varianceMap X.D (SKSharp.Path.level z)) =
      SKSharp.Scalar.curvature (SKUpper.scalarSpeed X.D) (SKUpper.imageProfile X.D)
        ((SKUpper.varianceMap X.D (SKSharp.Path.level z) : SKUpper.Level) : ℝ) := by
    unfold SKUpper.actualScalarRightCurvature at hdiff
    simp only [hlt.ne, ↓reduceIte] at hdiff
    unfold SKUpper.rightCurvature SKUpper.imageMultiplier SKSharp.Scalar.curvature
    simp only [hlt.ne, ↓reduceIte]
    exact hdiff
  rw [hrc, hvar]
  exact hcurv

private theorem numeric (G m : ℕ) (hm : 1 ≤ m) {r : ℝ} (hr : 0 ≤ r) :
    (1/2:ℝ) * (2 ^ G * (101 * (r * 2 ^ (16 * m)))) ≤ 2 ^ ((G + 30) * m) * r := by
  have h1 : (2:ℝ) ^ G ≤ 2 ^ (G * m) :=
    pow_le_pow_right₀ (by norm_num) (le_mul_of_one_le_right (Nat.zero_le G) hm)
  have hp : (0:ℝ) ≤ 2 ^ (16 * m) := by positivity
  have h3 : (2:ℝ) ^ (G * m + 16 * m + 6) ≤ 2 ^ ((G + 30) * m) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith [hm])
  have h4 : (2:ℝ) ^ (G * m + 16 * m + 6) = 2 ^ (G * m) * 2 ^ (16 * m) * 64 := by
    rw [pow_add, pow_add]
    norm_num
  calc (1/2:ℝ) * (2 ^ G * (101 * (r * 2 ^ (16 * m))))
      = (101/2) * (2 ^ G * 2 ^ (16 * m)) * r := by ring
    _ ≤ 64 * (2 ^ (G * m) * 2 ^ (16 * m)) * r := by
        refine mul_le_mul_of_nonneg_right ?_ hr
        exact mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_right h1 hp) (by positivity)
          (by norm_num)
    _ = 2 ^ (G * m + 16 * m + 6) * r := by rw [h4]; ring
    _ ≤ 2 ^ ((G + 30) * m) * r := mul_le_mul_of_nonneg_right h3 hr

private theorem geo_bound {P : Parameters} (G : ℕ) (X : SKSharp.Low.Sample P)
    (hG : SKSharp.Low.Sample.Geo X G) :
    ∀ s : History.Word, s.length ≤ X.d → ∀ e x, x ∈ X.region →
      |X.coeff s e x| ≤ Sides.price (depth s) (G + 30) * X.r := by
  intro s hs e x hx
  have hd : depth s ≤ X.d := (Nat.sub_le _ _).trans hs
  have hn0 : 0 < X.n := by have := X.hn; omega
  have hr : 0 < X.r := radius_pos hn0
  have hρ : 0 < X.D.ρ := X.ht.1
  have hF : 2 * X.r ≤ P.η ∧
      ∀ i ≤ X.d, 2 * LowerFork.shift X.r i + 2 * LowerFork.width X.r i ≤ P.η := hG.fits
  have hηj : 2 * LowerFork.shift X.r (depth s) ≤ P.η := by
    have := hF.2 (depth s) hd
    linarith [width_nonneg hr.le (depth s)]
  obtain ⟨h0, h2⟩ := offset_range X hr.le s e
  have hpt := point_bound G X hG x hx (depth s) hd hηj (x + X.offset s e)
    ⟨by linarith, by linarith⟩
  have hmark : X.mark s e x = SKSharp.Path.level (x + X.offset s e) := rfl
  unfold SKSharp.Low.Sample.coeff
  rw [hmark]
  have hbl := blendRange X.D hρ
  have hsq : (SKSharp.blend X.D) ^ 2 ≤ 1 := by nlinarith [hbl.1, hbl.2]
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (SKSharp.blend X.D) ^ 2 / 2)]
  have hc := mul_le_mul (by linarith : (SKSharp.blend X.D) ^ 2 / 2 ≤ 1 / 2) hpt
    (abs_nonneg _) (by norm_num)
  refine hc.trans ?_
  have hm : 1 ≤ (depth s + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have key := numeric G ((depth s + 1) ^ 2) hm hr.le
  unfold Sides.price LowerFork.width
  exact key

public theorem CurrentCurvature : SKSharp.Low.CurrentCurvatureStatement := by
  intro h P
  obtain ⟨G, hG⟩ := h.geo P
  refine ⟨G + 30, ?_⟩
  unfold Along at hG ⊢
  exact Filter.Eventually.mono hG fun b hb =>
    Filter.Eventually.mono hb fun n hn X hXb hXn => geo_bound G X (hn X hXb hXn)

end SKSharp.Lower.Proofs
