module
public import SX.Short.Statements.GrowthBlocks

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology
open SKSharp

private theorem nat_lt_two_pow' (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private theorem two_pow_geom_le (n : ℕ) : ∑ r ∈ Finset.range n, (2:ℝ) ^ r ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

private theorem sum_val_filter_le (h n : ℕ) (g : ℕ → ℝ) (hg : ∀ r, 0 ≤ g r) :
    ∑ j ∈ (Finset.univ : Finset (Fin (h + 1))).filter (fun j => j.val < n), g j.val ≤
      ∑ r ∈ Finset.range n, g r := by
  rw [← Finset.sum_image (f := g) (g := Fin.val)
    (s := (Finset.univ : Finset (Fin (h + 1))).filter (fun j => j.val < n))
    (fun x _ y _ hxy => Fin.ext hxy)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
    exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
  · intro r _ _
    exact hg r

private theorem aux_le_sq {X m : ℝ} (hX : 1 ≤ X) (hm : 1 ≤ m) : m * X ≤ m ^ 2 * X ^ 2 := by
  have h1 : X ≤ X ^ 2 := by nlinarith
  have h2 : m ≤ m ^ 2 := by nlinarith
  have h0 : 0 ≤ m := by linarith
  calc m * X ≤ m * X ^ 2 := mul_le_mul_of_nonneg_left h1 h0
    _ ≤ m ^ 2 * X ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)

private theorem pow_two_mul_le {U : ℝ} (hU : 1 ≤ U) (i h : ℕ) (hi : i ≤ h) :
    (2:ℝ) ^ i * U ^ i ≤ (2 * U) ^ h := by
  have hU0 : (0:ℝ) ≤ U := by linarith
  calc (2:ℝ) ^ i * U ^ i = (2 * U) ^ i := (mul_pow 2 U i).symm
    _ ≤ (2 * U) ^ h := pow_le_pow_right₀ (by linarith) hi

private theorem term_sq_le {U c : ℝ} {h : ℕ} (hU : 1 ≤ U) (i : ℕ) (hi : i ≤ h)
    (hc : |c| ≤ 2 ^ i * U ^ i) : c ^ 2 * (U ^ (h - i)) ^ 2 ≤ ((2 * U) ^ h) ^ 2 := by
  have hU0 : (0:ℝ) ≤ U := by linarith
  have hx : |c| * U ^ (h - i) ≤ (2 * U) ^ h := by
    calc |c| * U ^ (h - i) ≤ (2 ^ i * U ^ i) * U ^ (h - i) :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg hU0 _)
      _ = 2 ^ i * U ^ h := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]
      _ ≤ 2 ^ h * U ^ h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi)
          (pow_nonneg hU0 _)
      _ = (2 * U) ^ h := by rw [mul_pow]
  have hx0 : 0 ≤ |c| * U ^ (h - i) := mul_nonneg (abs_nonneg _) (pow_nonneg hU0 _)
  calc c ^ 2 * (U ^ (h - i)) ^ 2 = (|c| * U ^ (h - i)) ^ 2 := by rw [mul_pow, sq_abs]
    _ ≤ ((2 * U) ^ h) ^ 2 := pow_le_pow_left₀ hx0 hx 2

private theorem arith_bound (M : ℝ) (hM : 0 ≤ M) :
    ∃ k0 : ℕ, ∀ k n h : ℕ, k0 ≤ k → 1 ≤ n → h ≤ n + 1 →
      ((h:ℝ) + 1) ^ 2 * ((2 * (4 + 2 * M * ((2 * (h + 1) : ℕ) : ℝ) ^ 7)) ^ h) ^ 2
        ≤ (2:ℝ) ^ (k * n ^ 2) := by
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt ((8 + 4 * M) * 6 ^ 7) (by norm_num : (1:ℝ) < 2)
  refine ⟨4 * b + 34, fun k n h hk hn hh => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hX1 : (1:ℝ) ≤ ((2 * (h + 1) : ℕ) : ℝ) ^ 7 :=
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * (h + 1)))
  have hX2 : ((2 * (h + 1) : ℕ) : ℝ) ≤ 6 * (n:ℝ) := by
    exact_mod_cast (by omega : 2 * (h + 1) ≤ 6 * n)
  have hX3 : ((2 * (h + 1) : ℕ) : ℝ) ^ 7 ≤ (6 * (n:ℝ)) ^ 7 :=
    pow_le_pow_left₀ (by positivity) hX2 7
  set X := ((2 * (h + 1) : ℕ) : ℝ) ^ 7 with hXdef
  set A := 2 * (4 + 2 * M * X) with hAdef
  have hA0 : 0 ≤ A := by
    have : 0 ≤ M * X := mul_nonneg hM (by linarith)
    rw [hAdef]; linarith
  have hA1 : A ≤ (8 + 4 * M) * (6 * (n:ℝ)) ^ 7 := by
    rw [hAdef]
    nlinarith [mul_nonneg hM (sub_nonneg.2 hX3)]
  have hA2 : A ≤ (2:ℝ) ^ b * (n:ℝ) ^ 7 := by
    have hY : (8 + 4 * M) * (6 * (n:ℝ)) ^ 7 = ((8 + 4 * M) * 6 ^ 7) * (n:ℝ) ^ 7 := by ring
    rw [hY] at hA1
    exact le_trans hA1 (mul_le_mul_of_nonneg_right hb.le (by positivity))
  have hn2 : (n:ℝ) ≤ (2:ℝ) ^ n := by exact_mod_cast (nat_lt_two_pow' n).le
  have hA3 : A ≤ (2:ℝ) ^ (b + 7 * n) := by
    calc A ≤ (2:ℝ) ^ b * (n:ℝ) ^ 7 := hA2
      _ ≤ (2:ℝ) ^ b * ((2:ℝ) ^ n) ^ 7 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn2 7) (by positivity)
      _ = (2:ℝ) ^ (b + 7 * n) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hAh1 : A ^ h ≤ (2:ℝ) ^ ((b + 7 * n) * h) := by
    calc A ^ h ≤ ((2:ℝ) ^ (b + 7 * n)) ^ h := pow_le_pow_left₀ hA0 hA3 h
      _ = (2:ℝ) ^ ((b + 7 * n) * h) := by rw [← pow_mul]
  have hAh2 : (A ^ h) ^ 2 ≤ ((2:ℝ) ^ ((b + 7 * n) * h)) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hA0 h) hAh1 2
  have hAh3 : ((2:ℝ) ^ ((b + 7 * n) * h)) ^ 2 = (2:ℝ) ^ (2 * ((b + 7 * n) * h)) := by
    rw [← pow_mul, mul_comm]
  have hnat : (h + 1) ^ 2 ≤ 2 ^ (6 * n ^ 2) := by
    have hlt : h + 1 ≤ 2 ^ (h + 1) := (nat_lt_two_pow' (h + 1)).le
    have hsq : (h + 1) ^ 2 ≤ (2 ^ (h + 1)) ^ 2 := Nat.pow_le_pow_left hlt 2
    have e1 : (2 ^ (h + 1)) ^ 2 = 2 ^ (2 * (h + 1)) := by rw [← pow_mul, mul_comm]
    have e2 : 2 * (h + 1) ≤ 6 * n ^ 2 := by nlinarith
    calc (h + 1) ^ 2 ≤ 2 ^ (2 * (h + 1)) := e1 ▸ hsq
      _ ≤ 2 ^ (6 * n ^ 2) := Nat.pow_le_pow_right (by norm_num) e2
  have hh1 : ((h:ℝ) + 1) ^ 2 ≤ (2:ℝ) ^ (6 * n ^ 2) := by
    have : (((h + 1) ^ 2 : ℕ) : ℝ) ≤ ((2 ^ (6 * n ^ 2) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this
    exact this
  have hexp : 6 * n ^ 2 + 2 * ((b + 7 * n) * h) ≤ k * n ^ 2 := by
    have h2n : h ≤ 2 * n := by omega
    have h3 : (b + 7 * n) * h ≤ (b + 7 * n) * (2 * n) := Nat.mul_le_mul_left _ h2n
    have h4 : n ≤ n ^ 2 := by nlinarith
    have h5 : b * n ≤ b * n ^ 2 := Nat.mul_le_mul_left _ h4
    have h6 : (4 * b + 34) * n ^ 2 ≤ k * n ^ 2 := Nat.mul_le_mul_right _ hk
    nlinarith
  calc ((h:ℝ) + 1) ^ 2 * (A ^ h) ^ 2
      ≤ (2:ℝ) ^ (6 * n ^ 2) * (2:ℝ) ^ (2 * ((b + 7 * n) * h)) :=
        mul_le_mul hh1 (hAh2.trans hAh3.le) (by positivity) (by positivity)
    _ = (2:ℝ) ^ (6 * n ^ 2 + 2 * ((b + 7 * n) * h)) := (pow_add _ _ _).symm
    _ ≤ (2:ℝ) ^ (k * n ^ 2) := pow_le_pow_right₀ (by norm_num) hexp

private theorem spin_sum_je {D : Trial} (ht : 0 < D.ρ) {j : ℕ} (y : JointTimes j)
    {ι : Type} (I : Finset ι) (f : ι → JointTest j D.N) :
    jointExpect D ht (jointTree y) (fun w => ∑ i ∈ I, f i w) =
      ∑ i ∈ I, jointExpect D ht (jointTree y) (f i) := by
  unfold jointExpect Heat.CompactTree.namedEval
  dsimp only
  have := Heat.CompactShape.outcomeSingleton (S := Configuration D.N)
    (Heat.CompactShape.shapeOf (jointTree y)).1
  have := Heat.CompactShape.spinLaw_probability (Thermal.trialCompleted D ht) D.profile.val D.s
    (Heat.CompactShape.shapeOf (jointTree y)).1 (Heat.CompactShape.shapeOf (jointTree y)).2
  exact integral_finsetSum I (fun i _ => Integrable.of_finite)

private theorem spin_mul_je {D : Trial} (ht : 0 < D.ρ) {j : ℕ} (y : JointTimes j)
    (c : ℝ) (g : JointTest j D.N) :
    jointExpect D ht (jointTree y) (fun w => c * g w) = c * jointExpect D ht (jointTree y) g := by
  unfold jointExpect Heat.CompactTree.namedEval
  dsimp only
  exact integral_const_mul c _

private theorem spin_mono_je {D : Trial} (ht : 0 < D.ρ) {j : ℕ} (y : JointTimes j)
    (f g : JointTest j D.N) (hfg : ∀ w, f w ≤ g w) :
    jointExpect D ht (jointTree y) f ≤ jointExpect D ht (jointTree y) g := by
  unfold jointExpect Heat.CompactTree.namedEval
  dsimp only
  have := Heat.CompactShape.outcomeSingleton (S := Configuration D.N)
    (Heat.CompactShape.shapeOf (jointTree y)).1
  have := Heat.CompactShape.spinLaw_probability (Thermal.trialCompleted D ht) D.profile.val D.s
    (Heat.CompactShape.shapeOf (jointTree y)).1 (Heat.CompactShape.shapeOf (jointTree y)).2
  exact integral_mono Integrable.of_finite Integrable.of_finite (fun σ => hfg _)

private theorem clip_abs_le' {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : |SKUpper.clip b x| ≤ b := by
  unfold SKUpper.clip
  rw [abs_le]
  constructor
  · exact le_trans (by linarith) (le_max_left _ _)
  · exact max_le (by linarith) (min_le_left _ _)

private theorem real_singleton_sum_one {n : ℕ} (μ : Measure (Configuration n))
    [IsProbabilityMeasure μ] : ∑ σ, μ.real {σ} = 1 := by
  have h1 : ∑ σ : Configuration n, μ {σ} = 1 := by
    simp [sum_measure_singleton]
  have h2 : ∑ σ : Configuration n, μ.real {σ} = (∑ σ : Configuration n, μ {σ}).toReal := by
    rw [ENNReal.toReal_sum (fun σ _ => measure_ne_top μ _)]
    rfl
  rw [h2, h1]
  simp

private theorem restart_props (D : Trial) (q : Level) (z : Sample D) :
    (∀ σ, 0 ≤ jointSpinWeight D q z σ) ∧ ∑ σ, jointSpinWeight D q z σ = 1 := by
  constructor
  · intro σ
    unfold jointSpinWeight restartSpinWeight
    dsimp only
    exact measureReal_nonneg
  · unfold jointSpinWeight restartSpinWeight
    dsimp only
    exact real_singleton_sum_one _

private theorem pairClip_abs_le (D : Trial) (H : ℝ) (hH : 0 ≤ H) (q : Level) (z : Sample D) :
    |UpperFlank.pairClipAt D H q z| ≤ H := by
  obtain ⟨hw, hs⟩ := restart_props D q z
  unfold UpperFlank.pairClipAt
  have hterm : ∀ σ τ : Configuration D.N,
      |jointSpinWeight D q z σ * jointSpinWeight D q z τ *
        SKUpper.clip H (overlap D.N σ τ - expectedSelfOverlap D q)|
        ≤ jointSpinWeight D q z σ * jointSpinWeight D q z τ * H := by
    intro σ τ
    rw [abs_mul, abs_mul, abs_of_nonneg (hw σ), abs_of_nonneg (hw τ)]
    exact mul_le_mul_of_nonneg_left (clip_abs_le' hH _) (mul_nonneg (hw σ) (hw τ))
  have hsum : ∑ σ : Configuration D.N, ∑ τ : Configuration D.N,
      jointSpinWeight D q z σ * jointSpinWeight D q z τ * H
        = (∑ σ, jointSpinWeight D q z σ) * (∑ τ, jointSpinWeight D q z τ) * H := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
  calc _ ≤ ∑ σ : Configuration D.N, |∑ τ : Configuration D.N,
          jointSpinWeight D q z σ * jointSpinWeight D q z τ *
            SKUpper.clip H (overlap D.N σ τ - expectedSelfOverlap D q)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : Configuration D.N, ∑ τ : Configuration D.N, |jointSpinWeight D q z σ *
          jointSpinWeight D q z τ * SKUpper.clip H (overlap D.N σ τ - expectedSelfOverlap D q)| :=
        Finset.sum_le_sum (fun σ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ σ : Configuration D.N, ∑ τ : Configuration D.N,
          jointSpinWeight D q z σ * jointSpinWeight D q z τ * H :=
        Finset.sum_le_sum (fun σ _ => Finset.sum_le_sum (fun τ _ => hterm σ τ))
    _ = H := by rw [hsum, hs]; ring

private theorem clipMean_abs_le (D : Trial) (H : ℝ) (hH : 0 ≤ H) (q : Level) :
    |UpperFlank.clipMeanAt D H q| ≤ H := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hb : ∀ᵐ z ∂(physicalLaw D), ‖UpperFlank.pairClipAt D H q z‖ ≤ H :=
    Filter.Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs]; exact pairClip_abs_le D H hH q z)
  have key := norm_integral_le_of_norm_le_const hb
  unfold UpperFlank.clipMeanAt
  rw [← Real.norm_eq_abs]
  calc _ ≤ H * (physicalLaw D).real univ := key
    _ = H := by simp

private theorem slot_abs_le (D : Trial) (H W : ℝ) (hH : 0 < H) (flag : Bool) (q : Level) (u : ℝ) :
    |shortGrowthSlot D H W flag q u| ≤ 2 * (1 + |u / W|) := by
  unfold shortGrowthSlot
  by_cases hf : flag = true
  · simp only [hf, ↓reduceIte]
    have h1 := abs_le.1 (clip_abs_le' hH.le u)
    have h2 := abs_le.1 (clipMean_abs_le D H hH.le q)
    have hA : |SKUpper.clip H u - UpperFlank.clipMeanAt D H q| ≤ 2 * H :=
      abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have hB : 2 * H ≤ 2 * (1 + |u / W|) * H := by
      nlinarith [abs_nonneg (u / W)]
    rw [abs_div, abs_of_pos hH, div_le_iff₀ hH]
    nlinarith [abs_nonneg (u / W)]
  · simp only [Bool.not_eq_true] at hf
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    linarith [abs_nonneg (u / W)]

private theorem prod_slot_abs_le {h : ℕ} (S : Finset (Fin h)) (s a : Fin h → ℝ)
    (hs : ∀ j, |s j| ≤ 2 * a j) (ha : ∀ j, 1 ≤ a j) :
    |∏ j ∈ S, s j| ≤ 2 ^ h * ∏ j, a j := by
  have ha0 : ∀ j, 0 ≤ a j := fun j => by linarith [ha j]
  rw [Finset.abs_prod]
  have hcard : (2:ℝ) ^ S.card ≤ 2 ^ h :=
    pow_le_pow_right₀ (by norm_num) ((Finset.card_le_univ S).trans (by simp))
  have hsub : ∏ j ∈ S, a j ≤ ∏ j, a j :=
    Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ S) (fun j _ => ha0 j)
      (fun j _ _ => ha j)
  calc ∏ j ∈ S, |s j| ≤ ∏ j ∈ S, (2 * a j) :=
        Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hs j)
    _ = 2 ^ S.card * ∏ j ∈ S, a j := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ 2 ^ h * ∏ j ∈ S, a j :=
        mul_le_mul_of_nonneg_right hcard (Finset.prod_nonneg (fun j _ => ha0 j))
    _ ≤ 2 ^ h * ∏ j, a j :=
        mul_le_mul_of_nonneg_left hsub (by positivity)

private theorem prod_abs_le_pow {h : ℕ} (S : Finset (Fin h)) (s : Fin h → ℝ) {L : ℝ}
    (hL : 1 ≤ L) (hs : ∀ j, |s j| ≤ L) : |∏ j ∈ S, s j| ≤ L ^ h := by
  rw [Finset.abs_prod]
  calc ∏ j ∈ S, |s j| ≤ ∏ _j ∈ S, L :=
        Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hs j)
    _ = L ^ S.card := Finset.prod_const L
    _ ≤ L ^ h := pow_le_pow_right₀ hL ((Finset.card_le_univ S).trans (by simp))

private theorem ev_sum_fun {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) {ι : Type} (I : Finset ι) (f : ι → JointTest w.h R.D.N) :
    w.ev z (fun t => ∑ i ∈ I, f i t) = ∑ i ∈ I, w.ev z (f i) :=
  spin_sum_je w.ht.1 (w.times z) I f

private theorem ev_mul_fun {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (c : ℝ) (g : JointTest w.h R.D.N) :
    w.ev z (fun t => c * g t) = c * w.ev z g :=
  spin_mul_je w.ht.1 (w.times z) c g

private theorem ev_mono_fun {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (f g : JointTest w.h R.D.N) (hfg : ∀ t, f t ≤ g t) :
    w.ev z f ≤ w.ev z g :=
  spin_mono_je w.ht.1 (w.times z) f g hfg

private theorem coeff_bound {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (U : ℝ) (hU : 1 ≤ U)
    (hexp : ∀ l, l ≤ w.h → ∀ t, w.partialTest z l t =
      ∑ i ∈ (Finset.univ : Finset (Fin (w.h + 1))).filter (fun i => i.val < l),
        w.coeff z i * ∏ j ∈ w.range i.val l, w.oldSlot z j t + if l = 0 then 1 else 0)
    (hprod : ∀ i l : ℕ, i ≤ l → l ≤ w.h →
      |w.ev z (fun t => ∏ j ∈ w.range i l, w.oldSlot z j t)| ≤ U ^ (l - i)) :
    ∀ n : ℕ, ∀ i : Fin (w.h + 1), i.val = n → |w.coeff z i| ≤ 2 ^ n * U ^ n := by
  have hU0 : (0:ℝ) ≤ U := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i hi
  have hcoeff : w.coeff z i = if i.val = 0 then 1 else
      if (i.val < w.seed ∨ (i.val = w.h ∧ w.centered = false)) then 0
      else -w.ev z (w.partialTest z i.val) := rfl
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · have h0 : i.val = 0 := by omega
    simp [hcoeff, h0, hn0]
  · have h0 : i.val ≠ 0 := by omega
    rw [hcoeff]
    simp only [h0, ↓reduceIte]
    by_cases hc : (i.val < w.seed ∨ (i.val = w.h ∧ w.centered = false))
    · simp only [hc, ↓reduceIte, abs_zero]
      exact mul_nonneg (by positivity) (pow_nonneg hU0 _)
    · simp only [hc, ↓reduceIte]
      rw [abs_neg, hi]
      have hnh : n ≤ w.h := by have := i.isLt; omega
      have hfun : w.partialTest z n = fun t => ∑ j ∈ (Finset.univ : Finset (Fin (w.h + 1))).filter
          (fun j => j.val < n), w.coeff z j * ∏ r ∈ w.range j.val n, w.oldSlot z r t := by
        funext t
        rw [hexp n hnh t]
        simp only [show n ≠ 0 by omega, ↓reduceIte, add_zero]
      have hev : w.ev z (w.partialTest z n) = ∑ j ∈ (Finset.univ : Finset (Fin (w.h + 1))).filter
          (fun j => j.val < n), w.coeff z j *
            w.ev z (fun t => ∏ r ∈ w.range j.val n, w.oldSlot z r t) := by
        rw [hfun, ev_sum_fun]
        apply Finset.sum_congr rfl
        intro j _
        rw [ev_mul_fun]
      rw [hev]
      calc |∑ j ∈ (Finset.univ : Finset (Fin (w.h + 1))).filter (fun j => j.val < n),
              w.coeff z j * w.ev z (fun t => ∏ r ∈ w.range j.val n, w.oldSlot z r t)|
          ≤ ∑ j ∈ (Finset.univ : Finset (Fin (w.h + 1))).filter (fun j => j.val < n),
              (2 ^ j.val * U ^ j.val) * U ^ (n - j.val) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j hj => ?_))
            have hjn : j.val < n := (Finset.mem_filter.1 hj).2
            rw [abs_mul]
            exact mul_le_mul (ih j.val hjn j rfl) (hprod j.val n (by omega) hnh)
              (abs_nonneg _) (by positivity)
        _ = ∑ j ∈ (Finset.univ : Finset (Fin (w.h + 1))).filter (fun j => j.val < n),
              (2:ℝ) ^ j.val * U ^ n := by
            apply Finset.sum_congr rfl
            intro j hj
            have hjn : j.val < n := (Finset.mem_filter.1 hj).2
            rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega : j.val ≤ n)]
        _ = (∑ j ∈ (Finset.univ : Finset (Fin (w.h + 1))).filter (fun j => j.val < n),
              (2:ℝ) ^ j.val) * U ^ n := by rw [Finset.sum_mul]
        _ ≤ 2 ^ n * U ^ n :=
            mul_le_mul_of_nonneg_right
              ((sum_val_filter_le w.h n (fun r => (2:ℝ) ^ r) (fun r => by positivity)).trans
                (two_pow_geom_le n))
              (pow_nonneg hU0 _)

private theorem coeff_sum_le {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (U : ℝ) (hU : 1 ≤ U)
    (hcb : ∀ i : Fin (w.h + 1), |w.coeff z i| ≤ 2 ^ i.val * U ^ i.val) :
    ∑ i : Fin (w.h + 1), |w.coeff z i| ≤ ((w.h:ℝ) + 1) * (2 * U) ^ w.h := by
  calc ∑ i : Fin (w.h + 1), |w.coeff z i|
      ≤ ∑ _i : Fin (w.h + 1), (2 * U) ^ w.h :=
        Finset.sum_le_sum (fun i _ => (hcb i).trans
          (pow_two_mul_le hU i.val w.h (by have := i.isLt; omega)))
    _ = ((w.h:ℝ) + 1) * (2 * U) ^ w.h := by
        simp [Finset.sum_const, Finset.card_univ]

private theorem second_moment_bound {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N}
    (w : GrowthInput R) (z : p.T) (U : ℝ) (hU : 1 ≤ U)
    (hfull : ∀ t, w.full z t = ∑ i : Fin (w.h + 1),
      w.coeff z i * ∏ j ∈ w.range i.val w.h, w.oldSlot z j t)
    (hcb : ∀ i : Fin (w.h + 1), |w.coeff z i| ≤ 2 ^ i.val * U ^ i.val)
    (hprod2 : ∀ i l : ℕ, i ≤ l → l ≤ w.h →
      w.ev z (fun t => (∏ j ∈ w.range i l, w.oldSlot z j t) ^ 2) ≤ (U ^ (l - i)) ^ 2) :
    w.ev z (fun t => (w.full z t) ^ 2) ≤ ((w.h:ℝ) + 1) ^ 2 * ((2 * U) ^ w.h) ^ 2 := by
  have hpt : ∀ t, (w.full z t) ^ 2 ≤ ((w.h:ℝ) + 1) * ∑ i : Fin (w.h + 1),
      (w.coeff z i) ^ 2 * (∏ j ∈ w.range i.val w.h, w.oldSlot z j t) ^ 2 := by
    intro t
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (w.h + 1))))
      (f := fun i : Fin (w.h + 1) => w.coeff z i * ∏ j ∈ w.range i.val w.h, w.oldSlot z j t)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 : ∀ i : Fin (w.h + 1), (w.coeff z i * ∏ j ∈ w.range i.val w.h, w.oldSlot z j t) ^ 2
        = (w.coeff z i) ^ 2 * (∏ j ∈ w.range i.val w.h, w.oldSlot z j t) ^ 2 :=
      fun i => mul_pow _ _ _
    simp only [h2] at h1
    rw [hfull t]
    push_cast at h1 ⊢
    exact h1
  calc w.ev z (fun t => (w.full z t) ^ 2)
      ≤ w.ev z (fun t => ((w.h:ℝ) + 1) * ∑ i : Fin (w.h + 1),
          (w.coeff z i) ^ 2 * (∏ j ∈ w.range i.val w.h, w.oldSlot z j t) ^ 2) :=
        ev_mono_fun w z _ _ hpt
    _ = ((w.h:ℝ) + 1) * ∑ i : Fin (w.h + 1),
          (w.coeff z i) ^ 2 * w.ev z (fun t => (∏ j ∈ w.range i.val w.h, w.oldSlot z j t) ^ 2) := by
        rw [ev_mul_fun, ev_sum_fun]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [ev_mul_fun]
    _ ≤ ((w.h:ℝ) + 1) * ∑ _i : Fin (w.h + 1), ((2 * U) ^ w.h) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro i _
        have hi : i.val ≤ w.h := by have := i.isLt; omega
        calc (w.coeff z i) ^ 2 * w.ev z (fun t => (∏ j ∈ w.range i.val w.h, w.oldSlot z j t) ^ 2)
            ≤ (w.coeff z i) ^ 2 * (U ^ (w.h - i.val)) ^ 2 :=
              mul_le_mul_of_nonneg_left (hprod2 i.val w.h hi le_rfl) (sq_nonneg _)
          _ ≤ ((2 * U) ^ w.h) ^ 2 := term_sq_le hU i.val hi (hcb i)
    _ = ((w.h:ℝ) + 1) ^ 2 * ((2 * U) ^ w.h) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ]
        ring

private theorem cut_abs_le {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (L : ℝ) (hL0 : 0 ≤ L) (hL1 : 1 ≤ L)
    (cutE : ∀ t, w.cut z t = w.poly z (fun i => SKUpper.clip L (w.cutSlot z i t)))
    (t : JointName w.h → Configuration w.n) :
    |w.cut z t| ≤ (∑ i : Fin (w.h + 1), |w.coeff z i|) * L ^ w.h := by
  rw [cutE]
  unfold GrowthInput.poly
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (prod_abs_le_pow _ _ hL1 (fun j => clip_abs_le' hL0 _)) (abs_nonneg _)

private theorem full_abs_le {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (hH : 0 < R.H) (t : JointName w.h → Configuration R.D.N)
    (hfull : ∀ t, w.full z t = ∑ i : Fin (w.h + 1),
      w.coeff z i * ∏ j ∈ w.range i.val w.h, w.oldSlot z j t) :
    |w.full z t| ≤ (∑ i : Fin (w.h + 1), |w.coeff z i|) * 2 ^ w.h *
      ∏ j : Fin w.h, (1 + |w.charge z j t / R.W|) := by
  rw [hfull t, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [abs_mul]
  have hP := prod_slot_abs_le (w.range i.val w.h) (fun j => w.oldSlot z j t)
    (fun j => 1 + |w.charge z j t / R.W|)
    (fun j => slot_abs_le R.D R.H R.W hH (w.flag j) ((w.times z).1 j) (w.charge z j t))
    (fun j => by linarith [abs_nonneg (w.charge z j t / R.W)])
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hP (abs_nonneg _)

private theorem row_growth {p : GrowthSetup} {N : ℕ} (R : GrowthRow p N) (lev k : ℕ)
    (hbound : ∀ n h : ℕ, 1 ≤ n → h ≤ n + 1 →
      ((h:ℝ) + 1) ^ 2 * ((2 * (4 + 2 * UpperFlank.momentConstant p.top p.C *
        ((2 * (h + 1) : ℕ) : ℝ) ^ 7)) ^ h) ^ 2 ≤ (2:ℝ) ^ (k * n ^ 2))
    (hb : growthBase R lev) (he : growthExpansion R lev) (hp : growthProducts R lev) :
    growthCoefficients R k := by
  obtain ⟨⟨hsc, -⟩, ⟨hor, -⟩⟩ := hb
  obtain ⟨-, -, -, -, -, -, -, -, -, hH, -⟩ := hsc
  obtain ⟨-, -, -, -, -, hL, -⟩ := hor
  have hL0 : (0:ℝ) ≤ R.L := by linarith
  have hL1 : (1:ℝ) ≤ R.L := by linarith
  have hM : 0 ≤ UpperFlank.momentConstant p.top p.C :=
    le_of_lt (UpperFlank.momentConstant_pos _ _)
  unfold growthCoefficients
  intro w
  filter_upwards [hp w] with z hz
  obtain ⟨hexp1, hexp2, hexp3, -⟩ := he w z
  have hprod : ∀ i l : ℕ, i ≤ l → l ≤ w.h →
      |w.ev z (fun t => ∏ j ∈ w.range i l, w.oldSlot z j t)|
          ≤ GrowthInput.num (p := p) w.degree ^ (l - i) ∧
        w.ev z (fun t => (∏ j ∈ w.range i l, w.oldSlot z j t) ^ 2)
          ≤ (GrowthInput.num (p := p) w.degree ^ (l - i)) ^ 2 :=
    fun i l h1 h2 => hz i l h1 h2
  have hUeq : GrowthInput.num (p := p) w.degree
      = 4 + 2 * UpperFlank.momentConstant p.top p.C * ((2 * (w.h + 1) : ℕ) : ℝ) ^ 7 := rfl
  have hU1 : (1:ℝ) ≤ GrowthInput.num (p := p) w.degree := by
    rw [hUeq]
    have : 0 ≤ UpperFlank.momentConstant p.top p.C * ((2 * (w.h + 1) : ℕ) : ℝ) ^ 7 :=
      mul_nonneg hM (by positivity)
    linarith
  have hseed : w.seed ≤ 2 := by rcases w.kind with h | ⟨h, -⟩ <;> omega
  have hhdef : w.h = R.m + w.seed := rfl
  have hh : w.h ≤ (R.m + 1) + 1 := by omega
  have hbnd := hbound (R.m + 1) w.h (by omega) hh
  have hXY : ((w.h:ℝ) + 1) ^ 2 * ((2 * GrowthInput.num (p := p) w.degree) ^ w.h) ^ 2
      ≤ R.price k := by
    rw [hUeq]
    exact hbnd
  have hcb : ∀ i : Fin (w.h + 1), |w.coeff z i|
      ≤ 2 ^ i.val * GrowthInput.num (p := p) w.degree ^ i.val :=
    fun i => coeff_bound w z _ hU1 hexp1 (fun i l h1 h2 => (hprod i l h1 h2).1) i.val i rfl
  have hfull : ∀ t, w.full z t = ∑ i : Fin (w.h + 1),
      w.coeff z i * ∏ j ∈ w.range i.val w.h, w.oldSlot z j t := fun t => hexp2 t
  have hsumc := coeff_sum_le w z _ hU1 hcb
  have hX : (1:ℝ) ≤ (2 * GrowthInput.num (p := p) w.degree) ^ w.h :=
    one_le_pow₀ (by linarith)
  have hm : (1:ℝ) ≤ (w.h:ℝ) + 1 := by
    have : (0:ℝ) ≤ w.h := Nat.cast_nonneg _
    linarith
  have hsum_price : ∑ i : Fin (w.h + 1), |w.coeff z i| ≤ R.price k := by
    refine hsumc.trans ?_
    calc ((w.h:ℝ) + 1) * (2 * GrowthInput.num (p := p) w.degree) ^ w.h
        ≤ ((w.h:ℝ) + 1) ^ 2 * ((2 * GrowthInput.num (p := p) w.degree) ^ w.h) ^ 2 :=
          aux_le_sq hX hm
      _ ≤ R.price k := hXY
  have h2h : (∑ i : Fin (w.h + 1), |w.coeff z i|) * 2 ^ w.h ≤ R.price k := by
    have hp2 : (2:ℝ) ^ w.h ≤ (2 * GrowthInput.num (p := p) w.degree) ^ w.h :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    calc (∑ i : Fin (w.h + 1), |w.coeff z i|) * 2 ^ w.h
        ≤ (((w.h:ℝ) + 1) * (2 * GrowthInput.num (p := p) w.degree) ^ w.h) *
            (2 * GrowthInput.num (p := p) w.degree) ^ w.h :=
          mul_le_mul hsumc hp2 (pow_nonneg (by norm_num) _)
            (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
      _ = ((w.h:ℝ) + 1) * ((2 * GrowthInput.num (p := p) w.degree) ^ w.h) ^ 2 := by ring
      _ ≤ ((w.h:ℝ) + 1) ^ 2 * ((2 * GrowthInput.num (p := p) w.degree) ^ w.h) ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ R.price k := hXY
  refine ⟨hsum_price, ?_, ?_, ?_⟩
  · exact (second_moment_bound w z _ hU1 hfull hcb
      (fun i l h1 h2 => (hprod i l h1 h2).2)).trans hXY
  · intro t
    exact (cut_abs_le w z R.L hL0 hL1 hexp3 t).trans
      (mul_le_mul_of_nonneg_right hsum_price (pow_nonneg hL0 _))
  · intro t
    refine (full_abs_le w z hH t hfull).trans ?_
    exact mul_le_mul_of_nonneg_right h2h
      (Finset.prod_nonneg (fun j _ => by linarith [abs_nonneg (w.charge z j t / R.W)]))

public theorem GrowthCoefficients : SKSharp.GrowthCoefficientsStatement := by
  intro p lev
  obtain ⟨k0, hk0⟩ := arith_bound (UpperFlank.momentConstant p.top p.C)
    (le_of_lt (UpperFlank.momentConstant_pos _ _))
  filter_upwards [eventually_ge_atTop k0] with k hk
  refine Eventually.of_forall (fun N R hF => ?_)
  obtain ⟨hb, he, hp⟩ := hF
  exact row_growth R lev k (fun n h hn hh => hk0 k n h hk hn hh) hb he hp

end SKSharp.Short.Proofs
