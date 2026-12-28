module
public import SX.Lower.Statements.Secant
public import KSpanStability
public import ImageClock
public import GridLimit
public import LowerMarkList
public import LowerMarkMarginal
public import ExactOrder
public import Separation
public import FRSB.GammaPrime
public import HexagonPaper.ScalarVarianceMartingaleDecay

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter
open SKSharp SKSharp.Low SKUpper

private theorem secGap_shift_nonneg {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    0 ≤ LowerFork.shift r j := by
  unfold LowerFork.shift
  exact mul_nonneg (mul_nonneg (by norm_num) hr) (by positivity)

private theorem secGap_shift_mono {r : ℝ} (hr : 0 ≤ r) {i j : ℕ} (h : i ≤ j) :
    LowerFork.shift r i ≤ LowerFork.shift r j := by
  unfold LowerFork.shift
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hr)
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega) 2))

private theorem secGap_width_mul_shift (r : ℝ) (j : ℕ) :
    LowerFork.width r j * LowerFork.shift r j = 1024 * r ^ 2 * 2 ^ (48 * (j + 1) ^ 2) := by
  unfold LowerFork.width LowerFork.shift
  rw [show (48:ℕ) * (j + 1) ^ 2 = 16 * (j + 1) ^ 2 + 32 * (j + 1) ^ 2 by ring, pow_add]
  ring

private theorem secGap_num (G j : ℕ) :
    (2:ℝ) + 303 * 2 ^ G * 1024 * 2 ^ (48 * (j + 1) ^ 2) ≤ 2 ^ ((G + 68) * (j + 1) ^ 2) := by
  have hk : 1 ≤ (j + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos j)
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = (2:ℝ) ^ ((j + 1) ^ 2) := ⟨_, rfl⟩
  have hT : (2:ℝ) ≤ T := by
    rw [hTdef]
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((j + 1) ^ 2) := pow_le_pow_right₀ (by norm_num) hk
  have hT0 : (0:ℝ) ≤ T := by linarith
  have e1 : (2:ℝ) ^ (48 * (j + 1) ^ 2) = T ^ 48 := by
    rw [hTdef, ← pow_mul, mul_comm]
  have e2 : (2:ℝ) ^ ((G + 68) * (j + 1) ^ 2) = T ^ (G + 68) := by
    rw [hTdef, ← pow_mul, mul_comm]
  rw [e1, e2]
  have hG : (2:ℝ) ^ G ≤ T ^ G := pow_le_pow_left₀ (by norm_num) hT G
  have h19 : (2:ℝ) ^ 19 ≤ T ^ 19 := pow_le_pow_left₀ (by norm_num) hT 19
  have c1 : (303:ℝ) * 1024 * 2 ^ G ≤ T ^ 19 * T ^ G := by
    apply mul_le_mul _ hG (by positivity) (pow_nonneg hT0 19)
    norm_num at h19 ⊢
    linarith
  have hX : 303 * (2:ℝ) ^ G * 1024 * T ^ 48 ≤ T ^ (G + 67) := by
    calc 303 * (2:ℝ) ^ G * 1024 * T ^ 48 = (303 * 1024 * 2 ^ G) * T ^ 48 := by ring
      _ ≤ (T ^ 19 * T ^ G) * T ^ 48 := mul_le_mul_of_nonneg_right c1 (pow_nonneg hT0 48)
      _ = T ^ (G + 67) := by ring
  have h2 : (2:ℝ) ≤ T ^ (G + 67) := by
    calc (2:ℝ) ≤ T := hT
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ (G + 67) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : T * T ^ (G + 67) = T ^ (G + 68) := by ring
  have h4 : 2 * T ^ (G + 67) ≤ T * T ^ (G + 67) :=
    mul_le_mul_of_nonneg_right hT (pow_nonneg hT0 (G + 67))
  linarith

private theorem secGap_one_sub_blend (O : Trial) (hn : 2 ≤ O.N) (hβ : 1 < O.β)
    (hρ : 0 < O.ρ) : 0 ≤ 1 - blend O ∧ 1 - blend O ≤ 2 * O.ρ := by
  have hs := speedBounds O hn
  have hb := blendRange O hρ
  have hβ2 : 0 < O.β ^ 2 := pow_pos (by linarith) 2
  have hpos : 0 < scalarSpeed O := lt_of_lt_of_le (by linarith) hs.1
  have key : (1 - blend O) * scalarSpeed O = O.β ^ 2 * O.ρ := by
    unfold blend
    rw [sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
    unfold scalarSpeed fieldSpeed
    ring
  have ha : 0 ≤ 1 - blend O := by linarith [hb.2]
  refine ⟨ha, ?_⟩
  have h1 : (1 - blend O) * (O.β ^ 2 / 2) ≤ (1 - blend O) * scalarSpeed O :=
    mul_le_mul_of_nonneg_left hs.1 ha
  by_contra hcon
  have hcon' : 2 * O.ρ < 1 - blend O := not_le.mp hcon
  nlinarith [mul_lt_mul_of_pos_right hcon' hβ2]

private theorem secGap_Icc {P : SKSharp.Low.Parameters} {z : ℝ} (hz : z ∈ Ioo P.J.a P.J.c) :
    z ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith [P.J.start, hz.1], by linarith [P.J.interior, P.J.top.2, hz.2]⟩

private theorem secGap_depth_row (s : History.Word) : depth (row s) = s.length := by
  simp [depth, row]

private theorem secGap_offset_bounds {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (hr : 0 ≤ X.r) (s : History.Word) (e : Bool) :
    0 ≤ X.offset (row s) e ∧ X.offset (row s) e ≤ 2 * LowerFork.shift X.r s.length := by
  have h0 := secGap_shift_nonneg hr s.length
  have hoff : X.offset (row s) e =
      if e then 2 * LowerFork.shift X.r s.length else LowerFork.shift X.r s.length := by
    cases s with
    | nil => simp [row, SKSharp.Low.Sample.offset]
    | cons a t => simp [row, SKSharp.Low.Sample.offset]
  rw [hoff]
  split_ifs <;> constructor <;> linarith

private theorem secGap_jd_mono {D : Trial} {j : ℕ} {x : JointTimes j}
    (h : x ∈ jointDomain D j (· < ·)) : x ∈ jointDomain D j (· ≤ ·) := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨List.Pairwise.imp (fun hab => hab.le) h1, h2⟩

private theorem secGap_supp {P : SKSharp.Low.Parameters} {G : ℕ} (X : SKSharp.Low.Sample P)
    (hG : X.Geo G) (s : History.Word) (hs : s.length < X.d) (e : Bool) (x : ℝ)
    (hx : x ∈ X.region) :
    x + X.offset (row s) e ∈ Ioo P.J.a P.J.c ∧
      LowerFork.translatedMark (X.offset (row s) e) x ∈ freeSupport X.D ∧
      clock X.D X.D.profile (x + X.offset (row s) e) ∈ Ioo P.J.a P.J.c := by
  have hr0 : 0 ≤ X.r := (radius_pos (by have := X.hn; omega)).le
  have hoff := secGap_offset_bounds X hr0 s e
  have hsh := secGap_shift_mono hr0 (show s.length ≤ X.d by omega)
  have hzmem : x + X.offset (row s) e ∈ Icc x (x + 2 * LowerFork.shift X.r X.d) :=
    ⟨by linarith [hoff.1], by linarith [hoff.2, hsh]⟩
  exact hG.supp x hx _ hzmem

private theorem secGap_eq {P : SKSharp.Low.Parameters} {G : ℕ} (X : SKSharp.Low.Sample P)
    (hN : NormalizeStatement) (hG : X.Geo G) (s : History.Word) (hs : s.length < X.d)
    (e : Bool) (x : ℝ) (hx : x ∈ X.region) :
    oneSpinGap X.D (X.mark (row s) e x) =
      1 - blend X.D * imageMultiplier X.D (clock X.D X.D.profile (x + X.offset (row s) e)) := by
  have hsupp := secGap_supp X hG s hs e x hx
  have hfree : LowerFork.translatedMark (X.offset (row s) e) x ∈ freeSupport X.D := hsupp.2.1
  have hm : 0 < X.n - 1 := by have := X.hn; omega
  have hNd : X.D.N = X.n - 1 + 1 := by have := X.hn; rw [X.hN]; omega
  have hPN := hN.1 X.D (X.n - 1) hm hNd X.ht X.hc X.mass
  have hvc := hPN.2.2.2.2.2.2.2.2 _ hfree
  have hlev : (LowerFork.translatedMark (X.offset (row s) e) x : ℝ) = x + X.offset (row s) e :=
    LowerFork.translatedMark_val (secGap_Icc hsupp.1)
  have hmk : X.mark (row s) e x = LowerFork.translatedMark (X.offset (row s) e) x := rfl
  unfold oneSpinGap
  rw [hmk, hvc.1, hlev]

private theorem secGap_bound {P : SKSharp.Low.Parameters} {G : ℕ} (X : SKSharp.Low.Sample P)
    (hN : NormalizeStatement) (hG : X.Geo G) (s : History.Word) (hs : s.length < X.d)
    (e : Bool) (x : ℝ) (hx : x ∈ X.region) :
    |oneSpinGap X.D (X.mark (row s) e x)| ≤
      Sides.price s.length (G + 68) * (X.r ^ 2 + X.secOmega x) := by
  have hn0 : 0 < X.n := by have := X.hn; omega
  have hr0 : 0 < X.r := radius_pos hn0
  have hr1 : X.r ≤ 1 := radius_le hn0
  have hr0' : 0 ≤ X.r := hr0.le
  have hρ : 0 < X.D.ρ := X.ht.1
  have hρeq : X.D.ρ = X.r ^ 2 := X.hρ
  have hn2 : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have hβ : 1 < X.D.β := by rw [X.hβ]; exact P.hβ
  have hoff := secGap_offset_bounds X hr0' s e
  have hsh := secGap_shift_mono hr0' (show s.length ≤ X.d by omega)
  have hfit : 2 * LowerFork.shift X.r X.d ≤ P.η := X.fit
  have hshift : 2 * LowerFork.shift X.r s.length ≤ P.η := by linarith [hsh, hfit]
  rw [secGap_eq X hN hG s hs e x hx]
  obtain ⟨i, hi, hxi⟩ := LowerFork.retainedRegion_witness
    (show x ∈ LowerFork.retainedRegion X.D P.J X.t X.L X.r P.η from hx)
  obtain ⟨v, -, hsc⟩ := hG.scalar
  have hRle : X.r / X.b ^ 3 ≤ X.r := div_le_self hr0' (one_le_pow₀ X.hb)
  have hmon := LowerFork.retained_scalar_span hG.tiling hsc P.hβ X.hβ hn2 hρ
    (by positivity) hr0 hr1 hRle hG.buf hi hxi s.length hshift
  have hmono := (clockMono X.D X.D.profile hρ).monotone
  have hc1 : clock X.D X.D.profile x ≤ clock X.D X.D.profile (x + X.offset (row s) e) :=
    hmono (by linarith [hoff.1])
  have hc2 : clock X.D X.D.profile (x + X.offset (row s) e) ≤
      clock X.D X.D.profile (x + 2 * LowerFork.shift X.r s.length) :=
    hmono (by linarith [hoff.2])
  have hm := (hmon _ ⟨hc1, hc2⟩).2
  have hb01 := blendRange X.D hρ
  have hb0 : 0 ≤ blend X.D := hb01.1
  have hb1 : blend X.D ≤ 1 := hb01.2.le
  have hone := secGap_one_sub_blend X.D hn2 hβ hρ
  rw [hρeq] at hone
  have hdz : |imageMultiplier X.D (clock X.D X.D.profile (x + X.offset (row s) e)) -
      imageMultiplier X.D (clock X.D X.D.profile x)| ≤
      303 * 2 ^ G * 1024 * 2 ^ (48 * (s.length + 1) ^ 2) * X.r ^ 2 := by
    calc _ ≤ 303 * 2 ^ G * LowerFork.width X.r s.length * LowerFork.shift X.r s.length := hm
      _ = 303 * 2 ^ G * (LowerFork.width X.r s.length * LowerFork.shift X.r s.length) := by ring
      _ = 303 * 2 ^ G * 1024 * 2 ^ (48 * (s.length + 1) ^ 2) * X.r ^ 2 := by
        rw [secGap_width_mul_shift]; ring
  have hsec : X.secOmega x =
      |imageMultiplier X.D (clock X.D X.D.profile x) - 1| := rfl
  rw [hsec]
  unfold Sides.price
  set Mz := imageMultiplier X.D (clock X.D X.D.profile (x + X.offset (row s) e)) with hMz
  set Mc := imageMultiplier X.D (clock X.D X.D.profile x) with hMc
  set b := blend X.D with hbdef
  have key : 1 - b * Mz = (1 - b) - b * (Mz - Mc) - b * (Mc - 1) := by ring
  have htri : |1 - b * Mz| ≤ (1 - b) + |Mz - Mc| + |Mc - 1| := by
    rw [key]
    have t1 := abs_sub ((1 - b) - b * (Mz - Mc)) (b * (Mc - 1))
    have t2 := abs_sub (1 - b) (b * (Mz - Mc))
    have t3 : |b * (Mz - Mc)| ≤ |Mz - Mc| := by
      rw [abs_mul, abs_of_nonneg hb0]
      exact mul_le_of_le_one_left (abs_nonneg _) hb1
    have t4 : |b * (Mc - 1)| ≤ |Mc - 1| := by
      rw [abs_mul, abs_of_nonneg hb0]
      exact mul_le_of_le_one_left (abs_nonneg _) hb1
    have t5 : |1 - b| = 1 - b := abs_of_nonneg hone.1
    linarith
  have hP := secGap_num G s.length
  have hA0 : (0:ℝ) ≤ 303 * 2 ^ G * 1024 * 2 ^ (48 * (s.length + 1) ^ 2) := by positivity
  have hP1 : (1:ℝ) ≤ 2 ^ ((G + 68) * (s.length + 1) ^ 2) := by linarith
  have hr2 : 0 ≤ X.r ^ 2 := sq_nonneg _
  have h1 : (2 + 303 * 2 ^ G * 1024 * 2 ^ (48 * (s.length + 1) ^ 2)) * X.r ^ 2 ≤
      2 ^ ((G + 68) * (s.length + 1) ^ 2) * X.r ^ 2 := mul_le_mul_of_nonneg_right hP hr2
  have h2 : |Mc - 1| ≤ 2 ^ ((G + 68) * (s.length + 1) ^ 2) * |Mc - 1| :=
    le_mul_of_one_le_left (abs_nonneg _) hP1
  have h3 : 2 ^ ((G + 68) * (s.length + 1) ^ 2) * (X.r ^ 2 + |Mc - 1|) =
      2 ^ ((G + 68) * (s.length + 1) ^ 2) * X.r ^ 2 +
        2 ^ ((G + 68) * (s.length + 1) ^ 2) * |Mc - 1| := by ring
  have h4 : (2 + 303 * 2 ^ G * 1024 * 2 ^ (48 * (s.length + 1) ^ 2)) * X.r ^ 2 =
      2 * X.r ^ 2 + 303 * 2 ^ G * 1024 * 2 ^ (48 * (s.length + 1) ^ 2) * X.r ^ 2 := by ring
  have h5 : 1 - b ≤ 2 * X.r ^ 2 := hone.2
  rw [h3]
  linarith [htri, hdz, h1, h2, h4, h5]

private theorem secGap_left_cont {P : SKSharp.Low.Parameters} {G : ℕ}
    (X : SKSharp.Low.Sample P) (hN : NormalizeStatement) (hE : ExpandStatement)
    (hG : X.Geo G) (hC : X.Charts) (s : History.Word) (hs : s.length < X.d) (e : Bool) :
    ContinuousOn (X.left (row s) e) X.region := by
  have hn0 : 0 < X.n := by have := X.hn; omega
  have hρ : 0 < X.D.ρ := X.ht.1
  have hn2 : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have hβ : 1 < X.D.β := by rw [X.hβ]; exact P.hβ

  have hs2 := speedBounds X.D hn2
  have hβ2 : 0 < X.D.β ^ 2 / 2 := by
    have := pow_pos (show (0:ℝ) < X.D.β by linarith) 2
    linarith
  have hpos : 0 < scalarSpeed X.D := lt_of_lt_of_le hβ2 hs2.1
  have hMc : ContinuousOn (imageMultiplier X.D) (Icc (0:ℝ) 1) := by
    have h := FRSB.continuousOn_GammaPrime (Real.sqrt (scalarSpeed X.D))
      (Real.sqrt_pos.mpr hpos).ne' (imageProfile X.D)
    exact h.congr (fun t _ =>
      HexagonPaper.scalarVarianceK_eq_GammaPrime (scalarSpeed X.D) hpos (imageProfile X.D) t)
  have hcl : Continuous (fun x : ℝ => clock X.D X.D.profile (x + X.offset (row s) e)) :=
    (clockCont X.D X.D.profile).comp (continuous_id.add continuous_const)
  have hgapC : ContinuousOn (fun x : ℝ => 1 - blend X.D *
      imageMultiplier X.D (clock X.D X.D.profile (x + X.offset (row s) e))) X.region :=
    continuousOn_const.sub (continuousOn_const.mul
      (hMc.comp hcl.continuousOn
        (fun x hx => secGap_Icc (secGap_supp X hG s hs e x hx).2.2)))
  have hgap : ContinuousOn (fun x : ℝ => oneSpinGap X.D (X.mark (row s) e x)) X.region :=
    hgapC.congr (fun x hx => secGap_eq X hN hG s hs e x hx)

  have hRM : Continuous (realMean X.D X.D.profile) :=
    QuantitativeFollowup.continuous_vectorMeanOverlapReal X.D.profile.val X.D.β
      (oldTime X.D) X.D.s (oldTimeBound X.D)
  have hE' : Continuous (fun x : ℝ => expectedSelfOverlap X.D (X.mark (row s) e x)) :=
    hRM.comp (continuous_id.add continuous_const)
  have hEC : ContinuousOn (fun x : ℝ => expectedSelfOverlap X.D (X.mark (row s) e x))
      X.region := hE'.continuousOn

  have hTr : ∀ u : ℝ, Continuous (fun x : ℝ => LowerFork.translatedMark u x) := fun u =>
    continuous_projIcc.comp (continuous_id.add continuous_const)
  have hTimes : Continuous (fun x : ℝ => X.times (row s) e x) :=
    (continuous_pi fun i => hTr (X.offsets (row s) i)).prodMk (hTr (X.offset (row s) e))
  have hTestC : ∀ w, ContinuousOn (fun x => X.test (row s) x w) X.region := fun w =>
    hC.continuous (row s) (by rw [secGap_depth_row]; exact hs.le) w
  have hOver : ContinuousOn (fun x => Heat.Sites.timesOverlap (X.test (row s) x) (none, false) (none, true))
      X.region :=
    continuousOn_pi.mpr fun w => (hTestC w).mul continuousOn_const
  have hTestF : ContinuousOn (fun x => X.test (row s) x) X.region :=
    continuousOn_pi.mpr hTestC
  have hΦ1 : ContinuousOn (fun x => (X.times (row s) e x,
      Heat.Sites.timesOverlap (X.test (row s) x) (none, false) (none, true))) X.region :=
    hTimes.continuousOn.prodMk hOver
  have hΦ2 : ContinuousOn (fun x => (X.times (row s) e x, X.test (row s) x)) X.region :=
    hTimes.continuousOn.prodMk hTestF
  have hm : 0 < X.n - 1 := by have := X.hn; omega
  have hNd : X.D.N = X.n - 1 + 1 := by have := X.hn; rw [X.hN]; omega
  have hOT := hE.2.2.2.2 X.D (X.n - 1) hm hNd X.ht X.hc X.mass (row s).length 3
    ({0, 1, 2, 3} : Finset ℕ) (by norm_num) rfl
  have hOTc : ContinuousOn (fun z : JointTimes (row s).length × JointTest (row s).length X.D.N =>
      jointExpect X.D X.ht.1 (jointTree z.1) z.2)
      (jointDomain X.D (row s).length (· ≤ ·) ×ˢ univ) := hOT.2.1
  have hmaps : ∀ x ∈ X.region,
      X.times (row s) e x ∈ jointDomain X.D (row s).length (· ≤ ·) := fun x hx =>
    secGap_jd_mono (hC.strict (row s) (by rw [secGap_depth_row]; exact hs.le) e x hx)
  have hobsC0 := hOTc.comp hΦ1 (fun x hx => ⟨hmaps x hx, Set.mem_univ _⟩)
  have hYC0 := hOTc.comp hΦ2 (fun x hx => ⟨hmaps x hx, Set.mem_univ _⟩)
  have hobs' : ContinuousOn (fun x : ℝ => X.obs (row s) e x) X.region := hobsC0
  have hY' : ContinuousOn (fun x : ℝ => X.Y (row s) e x) X.region := hYC0
  have hfinal : ContinuousOn (fun x : ℝ => oneSpinGap X.D (X.mark (row s) e x) *
      (X.obs (row s) e x - expectedSelfOverlap X.D (X.mark (row s) e x) * X.Y (row s) e x))
      X.region :=
    hgap.mul (hobs'.sub (hEC.mul hY'))
  exact hfinal

public theorem SecantGap : SKSharp.Low.SecantGapStatement := by
  intro hN hE P G
  refine ⟨G + 68, ?_⟩
  intro X hG hC s hs e
  refine ⟨?_, ?_⟩
  · exact (secGap_left_cont X hN hE hG hC s hs e).aestronglyMeasurable
      (LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η)
  · intro x hx
    exact secGap_bound X hN hG s hs e x hx

end SKSharp.Lower.Proofs
