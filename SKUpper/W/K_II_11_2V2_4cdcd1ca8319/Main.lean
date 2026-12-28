module
public import SKUpper.Statements.II.DepartureProjectionV2

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SKUpper

private theorem norm_two_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ x ∂P, ‖f x‖ ≤ C) :
    lpNorm f 2 P ≤ C := by
  have h : eLpNorm f 2 P ≤ ENNReal.ofReal C := by
    simpa using eLpNorm_le_of_ae_bound (p := 2) hf hb
  simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal hC] using
    ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := C)) h

private theorem norm_product_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    lpNorm (f * g) 1 P ≤ lpNorm f 2 P * lpNorm g 2 P := by
  have h : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hf' : MemLp f (ENNReal.ofReal 2) P := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal 2) P := by simpa using hg
  rw [lpNorm_one_eq_integral_norm (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable),
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hg.aestronglyMeasurable]
  simpa [norm_mul, one_div] using integral_mul_norm_le_Lp_mul_Lq h hf' hg'

private theorem norm_two_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    lpNorm f 2 P ^ 2 = ∫ x, f x ^ 2 ∂P := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← one_div, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (f x))

section Energy

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration Paper.Overlap m} {Z : Ω → ℝ}

private noncomputable def projectionEnergy (P : Measure Ω) (F : Filtration Paper.Overlap m)
    (Z : Ω → ℝ) (q : Paper.Overlap) : ℝ :=
  lpNorm (P[Z | F q]) 2 P ^ 2

private theorem projection_energy_step (hZ : MemLp Z 2 P) {a b : Paper.Overlap} (hab : a ≤ b) :
    lpNorm (P[Z | F b] - P[Z | F a]) 2 P ^ 2 =
      projectionEnergy P F Z b - projectionEnergy P F Z a := by
  let U := P[Z | F a]
  let V := P[Z | F b]
  have hU : MemLp U 2 P := hZ.condExp one_le_two
  have hV : MemLp V 2 P := hZ.condExp one_le_two
  have hUV : Integrable (U * V) P := hU.integrable_mul hV
  have hUV' : Integrable (fun x => U x * V x) P := hUV
  have hUU : Integrable (fun x => U x ^ 2) P := by
    simp only [pow_two]
    exact hU.integrable_mul hU
  have hVV : Integrable (fun x => V x ^ 2) P := by
    simp only [pow_two]
    exact hV.integrable_mul hV
  have hpull : P[U * V | F a] =ᵐ[P] U * U :=
    (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hUV
      integrable_condExp).trans
      ((F.condExp_condExp Z hab).mono fun x hx => congrArg (U x * ·) hx)
  have hcross : (∫ x, U x * V x ∂P) = ∫ x, U x ^ 2 ∂P := by
    simpa only [pow_two, Pi.mul_apply, integral_condExp (F.le a)] using integral_congr_ae hpull
  change lpNorm (V - U) 2 P ^ 2 = lpNorm V 2 P ^ 2 - lpNorm U 2 P ^ 2
  rw [norm_two_sq_eq_integral (hV.sub hU).aestronglyMeasurable,
    norm_two_sq_eq_integral hV.aestronglyMeasurable,
    norm_two_sq_eq_integral hU.aestronglyMeasurable]
  simp only [Pi.sub_apply]
  calc
    (∫ x, (V x - U x) ^ 2 ∂P) =
        ∫ x, V x ^ 2 - 2 * (U x * V x) + U x ^ 2 ∂P :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    _ = (∫ x, V x ^ 2 ∂P) - (∫ x, U x ^ 2 ∂P) := by
      have hi : Integrable (fun x => V x ^ 2 - 2 * (U x * V x)) P :=
        hVV.sub (hUV'.const_mul 2)
      rw [integral_add hi hUU, integral_sub hVV (hUV'.const_mul 2),
        integral_const_mul, hcross]
      ring

private theorem projection_energy_mono (hZ : MemLp Z 2 P) :
    Monotone (projectionEnergy P F Z) := by
  intro a b hab
  apply sub_nonneg.mp
  rw [← projection_energy_step (F := F) hZ hab]
  positivity

omit [IsFiniteMeasure P] in
private theorem projection_energy_le (hZ : MemLp Z 2 P) (q : Paper.Overlap) :
    projectionEnergy P F Z q ≤ lpNorm Z 2 P ^ 2 :=
  pow_le_pow_left₀ lpNorm_nonneg (hZ.lpNorm_condExp_le_lpNorm one_le_two) 2

private theorem projection_energy_distance (hZ : MemLp Z 2 P) (a b : Paper.Overlap) :
    lpNorm (P[Z | F a] - P[Z | F b]) 2 P ^ 2 =
      |projectionEnergy P F Z a - projectionEnergy P F Z b| := by
  rcases le_total b a with hab | hab
  · rw [projection_energy_step hZ hab, abs_of_nonneg (sub_nonneg.mpr
      (projection_energy_mono (F := F) hZ hab))]
  · rw [lpNorm_sub_comm, projection_energy_step hZ hab, abs_of_nonpos (sub_nonpos.mpr
      (projection_energy_mono (F := F) hZ hab))]
    ring

end Energy

private theorem departure_grid {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration Paper.Overlap m} {Z : Ω → ℝ}
    (hZ : MemLp Z 2 P) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hZB : lpNorm Z 2 P ≤ B) : ∃ G, DepartureGridOn P F Z ε B G := by
  classical
  let e := projectionEnergy P F Z
  let δ := (ε * B) ^ 2
  let last := ⌈ε⁻¹ ^ 2⌉₊
  let bin (q : Paper.Overlap) := ⌊e q / δ⌋₊
  have hnonneg (q) : 0 ≤ e q := sq_nonneg _
  have heB (q) : e q ≤ B ^ 2 :=
    (projection_energy_le (F := F) hZ q).trans (pow_le_pow_left₀ lpNorm_nonneg hZB 2)
  have hδ : 0 ≤ δ := sq_nonneg _
  have hbinMono : Monotone bin := fun _ _ hab =>
    Nat.floor_mono (div_le_div_of_nonneg_right (projection_energy_mono hZ hab) hδ)
  have hbinBound (q) : bin q ≤ last := by
    by_cases hpos : 0 < δ
    · have hscale : ε⁻¹ ^ 2 * δ = B ^ 2 := by
        dsimp [δ]
        field_simp
      have hb : e q / δ ≤ ε⁻¹ ^ 2 := (div_le_iff₀ hpos).2 (hscale ▸ heB q)
      exact (Nat.floor_mono hb).trans (Nat.floor_le_ceil _)
    · have heq : δ = 0 := le_antisymm (le_of_not_gt hpos) hδ
      simp [bin, heq]
  let rep (k : ℕ) : Paper.Overlap :=
    if hk : ∃ q, bin q = k then Classical.choose hk else ⊥
  have hrep (k) (hk : ∃ q, bin q = k) : bin (rep k) = k := by
    simpa only [rep, dite_eq_left hk] using Classical.choose_spec hk

  let time (k : Fin (last + 1)) := (Finset.range (k.val + 1)).sup rep
  have htime : Monotone time := by
    intro a b hab
    exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hab))
  let select (q : Paper.Overlap) : Fin (last + 1) := ⟨bin q, Nat.lt_succ_of_le (hbinBound q)⟩
  have hselect : Measurable select := by
    apply measurable_to_countable'
    intro k
    have hset : select ⁻¹' {k} = bin ⁻¹' {k.val} := by
      ext q
      simp [select, Fin.ext_iff]
    rw [hset]
    exact hbinMono.measurable (measurableSet_singleton _)
  have htime_rep (q) : time (select q) = rep (bin q) := by
    have hq : ∃ r, bin r = bin q := ⟨q, rfl⟩
    apply le_antisymm
    · apply Finset.sup_le
      intro j hj
      have hjq : j ≤ bin q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hj' : ∃ r, bin r = j
      · by_contra! h
        have hle := hbinMono h.le
        rw [hrep _ hq, hrep _ hj'] at hle
        have heq : j = bin q := le_antisymm hjq hle
        exact h.ne (congrArg rep heq).symm
      · have hjbot : rep j = ⊥ := by
          simp only [rep, dite_eq_right hj']
        rw [hjbot]
        exact bot_le
    · exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self (bin q)))
  have hbinGap (a b : Paper.Overlap) (hab : bin a = bin b) : e a - e b ≤ δ := by
    by_cases hpos : 0 < δ
    · have ha : e a < ((bin a : ℝ) + 1) * δ :=
        (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
      have hb : (bin b : ℝ) * δ ≤ e b :=
        (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg (hnonneg b) hδ))
      rw [hab, add_mul, one_mul] at ha
      linarith
    · have hzero : ε * B = 0 := by
        have heq : δ = 0 := le_antisymm (le_of_not_gt hpos) hδ
        exact sq_eq_zero_iff.mp heq
      have hBzero : B = 0 := (mul_eq_zero.mp hzero).resolve_left hε.ne'
      have ha := heB a
      rw [hBzero, zero_pow (by decide : 2 ≠ 0)] at ha
      linarith [hnonneg b]
  refine ⟨⟨last, time, htime, select, hselect⟩, Nat.le_succ _, ?_⟩
  intro q
  change lpNorm (P[Z | F (time (select q))] - P[Z | F q]) 2 P ≤ ε * B
  apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg hε.le hB)).mp
  rw [projection_energy_distance hZ, htime_rep]
  have heq := hrep (bin q) ⟨q, rfl⟩
  exact abs_le.mpr ⟨by linarith [hbinGap q (rep (bin q)) heq.symm],
    hbinGap (rep (bin q)) q heq⟩

private theorem norm_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (h : f =ᵐ[P] g) (p : ℝ≥0∞) : lpNorm f p P = lpNorm g p P :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae h)

section Departures

variable {I Ω : Type*} [MeasurableSpace I] [m : MeasurableSpace Ω]
  {μ : Measure I} [IsFiniteMeasure μ] {P : Measure Ω} [IsFiniteMeasure P]
  {A : I → Ω → ℝ} {Amax : ℝ}

private noncomputable def departureIntegral (μ : Measure I) (A : I → Ω → ℝ)
    (V : Paper.Overlap → Ω → ℝ) (d : I → Paper.Overlap) (x : Ω) : ℝ :=
  ∫ i, A i x * V (d i) x ∂μ

private theorem departure_integrable_prod (hA : Measurable (Function.uncurry A))
    (hAP : ∀ᵐ z ∂μ.prod P, |A z.1 z.2| ≤ Amax) (hAmax : 0 ≤ Amax)
    {V : Paper.Overlap → Ω → ℝ} {B : ℝ} (hV : Measurable (Function.uncurry V))
    (hVB : ∀ q x, |V q x| ≤ B) {d : I → Paper.Overlap} (hd : Measurable d) :
    Integrable (fun z : I × Ω => A z.1 z.2 * V (d z.1) z.2) (μ.prod P) := by
  have hm : Measurable (fun z : I × Ω => V (d z.1) z.2) :=
    hV.comp ((hd.comp measurable_fst).prodMk measurable_snd)
  refine (integrable_const (Amax * B)).mono' (hA.mul hm).aestronglyMeasurable ?_
  filter_upwards [hAP] with z hz
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hz (hVB (d z.1) z.2) (abs_nonneg _) hAmax

private theorem masked_integral_memLp (hA : Measurable (Function.uncurry A))
    (hAx : ∀ᵐ x ∂P, ∀ᵐ i ∂μ, |A i x| ≤ Amax) (E : Set I) :
    MemLp (fun x => ∫ i in E, A i x ∂μ) 2 P := by
  have hm : StronglyMeasurable (fun x => ∫ i in E, A i x ∂μ) :=
    hA.stronglyMeasurable.integral_prod_left
  apply MemLp.of_bound hm.aestronglyMeasurable (Amax * (μ.restrict E).real univ)
  filter_upwards [hAx] with x hx
  exact norm_integral_le_of_norm_le_const
    (ae_restrict_of_ae (hx.mono fun i hi => by simpa only [Real.norm_eq_abs] using hi))

private theorem masked_sum_le (hA : Measurable (Function.uncurry A))
    (hAx : ∀ᵐ x ∂P, ∀ᵐ i ∂μ, |A i x| ≤ Amax)
    {R L : ℝ} (hpin : MaskedPinBound μ P A R) (hL : 0 ≤ L)
    {n : ℕ} (E : Fin n → Set I) (hE : ∀ j, MeasurableSet (E j))
    (hdisj : Pairwise (fun j k => Disjoint (E j) (E k)))
    (D : Fin n → Ω → ℝ) (hD : ∀ j, MemLp (D j) 2 P)
    (hSq : (∑ j, lpNorm (D j) 2 P ^ 2) ≤ L ^ 2) :
    lpNorm (∑ j, (fun x => ∫ i in E j, A i x ∂μ) * D j) 1 P ≤ R * L := by
  let c (j : Fin n) := fun x => ∫ i in E j, A i x ∂μ
  have hc (j) : MemLp (c j) 2 P := masked_integral_memLp hA hAx _
  have hcs : (∑ j, lpNorm (c j) 2 P ^ 2) ≤ R ^ 2 := hpin.2 n E hE hdisj
  calc
    lpNorm (∑ j, c j * D j) 1 P ≤ ∑ j, lpNorm (c j * D j) 1 P :=
      lpNorm_sum_le (fun j _ => (hc j).mul (hD j)) le_rfl
    _ ≤ ∑ j, lpNorm (c j) 2 P * lpNorm (D j) 2 P :=
      Finset.sum_le_sum fun j _ => norm_product_le (hc j) (hD j)
    _ ≤ R * L := by
      apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => mul_nonneg lpNorm_nonneg lpNorm_nonneg)
        (mul_nonneg hpin.1 hL)).mp
      rw [mul_pow]
      exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
        (mul_le_mul hcs hSq (by positivity) (sq_nonneg R))

end Departures

private theorem prefixValueV2_apply {Ω : Type} (f : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) :
    prefixValueV2 f n x = prefixValueV2 (fun k => f k x) n := by
  cases n <;> rfl

section ChronologicalDepartures

variable {I Ω : Type} [MeasurableSpace I] [m : MeasurableSpace Ω]
  {μ : Measure I} [IsFiniteMeasure μ] {P : Measure Ω} [IsFiniteMeasure P]
  {A : I → Ω → ℝ} {Amax : ℝ}

private theorem chronology_projection_square_sum {F : Filtration Level m} {Z : Ω → ℝ}
    (hZ : MemLp Z 2 P) {V : Level → Ω → ℝ}
    (hVae : ∀ q, V q =ᵐ[P] P[Z | F q])
    (t : ℕ → Level) (ht : Monotone t) (j n : ℕ) :
    (∑ b : Fin n,
      lpNorm (prefixValueV2 (V ∘ t) (b.val * 2 ^ (j + 1) + 2 ^ j) -
        prefixValueV2 (V ∘ t) (b.val * 2 ^ (j + 1))) 2 P ^ 2) ≤ lpNorm Z 2 P ^ 2 := by
  let e := prefixValueV2 (projectionEnergy P F Z ∘ t)
  let start (b : ℕ) := b * 2 ^ (j + 1)
  let stop (b : ℕ) := start b + 2 ^ j
  have he_mono : Monotone e := by
    intro a b hab
    cases a <;> cases b
    · exact le_rfl
    · exact sq_nonneg _
    · omega
    · exact projection_energy_mono (F := F) hZ (ht (Nat.le_of_succ_le_succ hab))
  have he_bound (a : ℕ) : e a ≤ lpNorm Z 2 P ^ 2 := by
    cases a with
    | zero => exact sq_nonneg _
    | succ a => exact projection_energy_le hZ (t a)
  have hstep (a b : ℕ) (hab : a ≤ b) :
      lpNorm (prefixValueV2 (V ∘ t) b - prefixValueV2 (V ∘ t) a) 2 P ^ 2 = e b - e a := by
    cases a with
    | zero =>
      cases b with
      | zero => simp [e, prefixValueV2]
      | succ b =>
        simp only [prefixValueV2, Function.comp_apply, sub_zero, e, projectionEnergy]
        rw [norm_congr (hVae (t b)) 2]
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [e, prefixValueV2, Function.comp_apply]
        rw [norm_congr ((hVae (t b)).sub (hVae (t a))) 2]
        exact projection_energy_step hZ (ht (Nat.le_of_succ_le_succ hab))
  have hspace (b : ℕ) : stop b ≤ start (b + 1) := by
    dsimp [stop, start]
    rw [Nat.add_mul, one_mul]
    apply Nat.add_le_add_left
    rw [pow_succ]
    omega
  have hsum (k : ℕ) :
      (∑ b ∈ Finset.range k, (e (stop b) - e (start b))) ≤ e (start k) := by
    induction k with
    | zero => simp [start, e, prefixValueV2]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [he_mono (hspace k)]
  calc
    _ = ∑ b : Fin n, (e (stop b.val) - e (start b.val)) := by
      apply Finset.sum_congr rfl
      intro b _
      exact hstep (start b.val) (stop b.val) (Nat.le_add_right _ _)
    _ = ∑ b ∈ Finset.range n, (e (stop b) - e (start b)) :=
      Fin.sum_univ_eq_sum_range (fun b => e (stop b) - e (start b)) n
    _ ≤ lpNorm Z 2 P ^ 2 := (hsum n).trans (he_bound (start n))

private theorem chronological_departure_bound (hChronology : DepartureGridChronologyV2Statement)
    (hA : Measurable (Function.uncurry A))
    (hAx : ∀ᵐ x ∂P, ∀ᵐ i ∂μ, |A i x| ≤ Amax)
    {R : ℝ} (hpin : MaskedPinBound μ P A R)
    {F : Filtration Level m} {Z : Ω → ℝ} (hZ : MemLp Z 2 P)
    {V : Level → Ω → ℝ} (hVae : ∀ q, V q =ᵐ[P] P[Z | F q])
    (G : DepartureGrid) (d : I → Level) (hd : Measurable d) :
    lpNorm (departureIntegral μ A V (fun i => G.time (G.select (d i)))) 1 P ≤
      (↑(Nat.log2 (G.last + 1) + 1) : ℝ) * R * lpNorm Z 2 P := by
  classical
  let t := G.representative
  have ht : Monotone t := fun _ _ h => G.timeMono (min_le_min_right _ h)
  let L := Nat.log2 (G.last + 1) + 1
  let sel (i : I) (j : ℕ) := chronologicalBlock ((G.select (d i)).val + 1) j
  have hChrono := (hChronology I Ω P F Z G d hd).2
  let E (j : ℕ) (b : Fin (G.last + 1)) : Set I := {i | sel i j = some b.val}
  have hE (j : ℕ) (b : Fin (G.last + 1)) : MeasurableSet (E j b) := (hChrono j).1 b.val
  have hdisj (j : ℕ) : Pairwise (fun b c => Disjoint (E j b) (E j c)) := by
    intro b c hbc
    exact (hChrono j).2.1 (fun eq => hbc (Fin.ext eq))
  let D (j : ℕ) (b : Fin (G.last + 1)) : Ω → ℝ :=
    prefixValueV2 (V ∘ t) (b.val * 2 ^ (j + 1) + 2 ^ j) -
      prefixValueV2 (V ∘ t) (b.val * 2 ^ (j + 1))
  have hD_eq (j : ℕ) (b : Fin (G.last + 1)) (x : Ω) :
      D j b x = chronologyIncrementV2 (fun n => V (t n) x) j b.val := by
    simp only [D, Pi.sub_apply, chronologyIncrementV2, prefixValueV2_apply, Function.comp_apply]
  have hV_mem (n : ℕ) : MemLp (prefixValueV2 (V ∘ t) n) 2 P := by
    cases n with
    | zero => exact MemLp.zero
    | succ n => exact (memLp_congr_ae (hVae (t n))).mpr (hZ.condExp one_le_two)
  have hD (j : ℕ) (b : Fin (G.last + 1)) : MemLp (D j b) 2 P :=
    (hV_mem _).sub (hV_mem _)
  let S (j : ℕ) : Ω → ℝ := ∑ b, (fun x => ∫ i in E j b, A i x ∂μ) * D j b
  have hS (j : ℕ) : MemLp (S j) 1 P :=
    memLp_finsetSum' _ (fun b _ => (masked_integral_memLp hA hAx (E j b)).mul (hD j b))
  have hS_bound (j : ℕ) : lpNorm (S j) 1 P ≤ R * lpNorm Z 2 P :=
    masked_sum_le hA hAx hpin lpNorm_nonneg (E j) (hE j) (hdisj j) (D j) (hD j)
      (chronology_projection_square_sum hZ hVae t ht j (G.last + 1))
  have hAint : ∀ᵐ x ∂P, Integrable (fun i => A i x) μ := by
    filter_upwards [hAx] with x hx
    exact (integrable_const Amax).mono'
      (hA.comp measurable_prodMk_right).aestronglyMeasurable
      (hx.mono fun i hi => by simpa only [Real.norm_eq_abs] using hi)
  have hV_expand (i : I) (x : Ω) :
      (∑ j ∈ Finset.range L, match sel i j with
        | none => 0
        | some b => chronologyIncrementV2 (fun n => V (t n) x) j b) =
      V (G.time (G.select (d i))) x := by
    have hi := Nat.le_of_lt_succ (G.select (d i)).isLt
    have htime : t (G.select (d i)).val = G.time (G.select (d i)) := by
      apply congrArg G.time
      exact Fin.ext (min_eq_left hi)
    exact (chronologyExpansionV2 (fun n => V (t n) x) G.last _ hi).trans
      (congrArg (fun q => V q x) htime)
  have hterm (i : I) (x : Ω) (j : ℕ) :
      A i x * (match sel i j with
        | none => 0
        | some b => chronologyIncrementV2 (fun n => V (t n) x) j b) =
      ∑ b : Fin (G.last + 1), (E j b).indicator (fun l => A l x * D j b x) i := by
    cases hsel : sel i j with
    | none => simp [E, Set.indicator, hsel]
    | some b =>
      have hend : b * 2 ^ (j + 1) + 2 ^ j ≤ G.last + 1 := (hChrono j).2.2 i b hsel
      have hstart : b ≤ b * 2 ^ (j + 1) := by
        have hpow : 0 < 2 ^ (j + 1) := by positivity
        simpa using Nat.mul_le_mul_left b (Nat.succ_le_of_lt hpow)
      have hhalf : 0 < 2 ^ j := by positivity
      let index : Fin (G.last + 1) := ⟨b, by omega⟩
      rw [Finset.sum_eq_single index]
      · rw [Set.indicator_of_mem (show i ∈ E j index from hsel), hD_eq]
      · intro other _ hne
        apply Set.indicator_of_notMem
        intro hmem
        apply hne
        exact Fin.ext (Option.some.inj (hmem.symm.trans hsel))
      · simp
  have hpoint (i : I) (x : Ω) :
      A i x * V (G.time (G.select (d i))) x =
      ∑ j ∈ Finset.range L, ∑ b : Fin (G.last + 1),
        (E j b).indicator (fun l => A l x * D j b x) i := by
    rw [← hV_expand i x, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hterm i x j)
  have hsum : departureIntegral μ A V (fun i => G.time (G.select (d i))) =ᵐ[P]
      ∑ j ∈ Finset.range L, S j := by
    filter_upwards [hAint] with x hx
    have hmasked (j : ℕ) (b : Fin (G.last + 1)) :
        Integrable ((E j b).indicator (fun i => A i x * D j b x)) μ :=
      (hx.mul_const _).indicator (hE j b)
    simp only [departureIntegral, Finset.sum_apply, S, Pi.mul_apply]
    calc
      _ = ∫ i, ∑ j ∈ Finset.range L, ∑ b : Fin (G.last + 1),
          (E j b).indicator (fun l => A l x * D j b x) i ∂μ :=
        integral_congr_ae (Eventually.of_forall fun i => hpoint i x)
      _ = _ := by
        rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun b _ => hmasked j b))]
        apply Finset.sum_congr rfl
        intro j _
        rw [integral_finsetSum _ (fun b _ => hmasked j b)]
        exact Finset.sum_congr rfl fun b _ => by
          rw [integral_indicator (hE j b), integral_mul_const]
  rw [norm_congr hsum 1]
  calc
    _ ≤ ∑ j ∈ Finset.range L, lpNorm (S j) 1 P :=
      lpNorm_sum_le (fun j _ => hS j) le_rfl
    _ ≤ ∑ _j ∈ Finset.range L, R * lpNorm Z 2 P :=
      Finset.sum_le_sum (fun j _ => hS_bound j)
    _ = _ := by simp [L, mul_assoc]

end ChronologicalDepartures

private theorem departure_error {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    {μ : Measure I} [IsFiniteMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : I → Ω → ℝ} {Amax : ℝ} (hA : Measurable (Function.uncurry A))
    (hAi : ∀ i, ∀ᵐ x ∂P, |A i x| ≤ Amax) (hAmax : 0 ≤ Amax)
    {V : Paper.Overlap → Ω → ℝ} (hVm : ∀ q, MemLp (V q) 2 P)
    {d g : I → Paper.Overlap}
    (hdp : Integrable (fun z : I × Ω => A z.1 z.2 * V (d z.1) z.2) (μ.prod P))
    (hgp : Integrable (fun z : I × Ω => A z.1 z.2 * V (g z.1) z.2) (μ.prod P))
    {δ : ℝ} (hclose : ∀ i, lpNorm (V (g i) - V (d i)) 2 P ≤ δ) :
    lpNorm (departureIntegral μ A V g - departureIntegral μ A V d) 1 P ≤
      Amax * δ * μ.real univ := by
  let K (i : I) (x : Ω) := A i x * (V (g i) x - V (d i) x)
  have hK : Integrable (fun z : I × Ω => K z.1 z.2) (μ.prod P) := by
    refine (hgp.sub hdp).congr (Eventually.of_forall fun z => ?_)
    simp only [K, Pi.sub_apply, mul_sub]
  have heq : departureIntegral μ A V g - departureIntegral μ A V d
      =ᵐ[P] fun x => ∫ i, K i x ∂μ := by
    filter_upwards [hgp.prod_left_ae, hdp.prod_left_ae] with x hx hy
    simp only [departureIntegral, Pi.sub_apply, K, mul_sub]
    exact (integral_sub hx hy).symm
  rw [norm_congr heq 1, lpNorm_one_eq_integral_norm hK.integral_prod_right.aestronglyMeasurable]
  calc
    (∫ x, ‖∫ i, K i x ∂μ‖ ∂P) ≤ ∫ x, ∫ i, ‖K i x‖ ∂μ ∂P :=
      integral_mono hK.integral_prod_right.norm hK.integral_norm_prod_right
        (fun x => norm_integral_le_integral_norm (fun i => K i x))
    _ = ∫ i, ∫ x, ‖K i x‖ ∂P ∂μ :=
      (integral_integral_swap (f := fun i x => ‖K i x‖) hK.norm).symm
    _ ≤ ∫ _, Amax * δ ∂μ := by
      apply integral_mono hK.integral_norm_prod_left (integrable_const _)
      intro i
      have hi : AEStronglyMeasurable (A i) P :=
        (hA.comp measurable_prodMk_left).aestronglyMeasurable
      have hb : ∀ᵐ x ∂P, ‖A i x‖ ≤ Amax := hAi i
      have hAi₂ : MemLp (A i) 2 P := MemLp.of_bound hi Amax hb
      have hdiff := (hVm (g i)).sub (hVm (d i))
      calc
        (∫ x, ‖K i x‖ ∂P) = lpNorm (A i * (V (g i) - V (d i))) 1 P :=
          (lpNorm_one_eq_integral_norm (hi.mul hdiff.aestronglyMeasurable)).symm
        _ ≤ lpNorm (A i) 2 P * lpNorm (V (g i) - V (d i)) 2 P := norm_product_le hAi₂ hdiff
        _ ≤ Amax * δ := mul_le_mul (norm_two_bound hi hAmax hb) (hclose i) lpNorm_nonneg hAmax
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

public theorem departureProjectionDepartureSquareSumV2_of_deps :
    DepartureProjectionDepartureSquareSumV2Statement := by
  intro hChronology I Ω _ _ μ _ P _ F _ A R Amax hA hAmax hAi hpin Z B ε hZ hB hZB hε _ V hV hVB hVae
  have hZ₂ : MemLp Z 2 P := MemLp.of_bound hZ.aestronglyMeasurable B hZB
  obtain ⟨G, hG⟩ := departure_grid (F := F) hZ₂ hB hε
    (norm_two_bound hZ.aestronglyMeasurable hB hZB)
  have hAb : MeasurableSet {z : I × Ω | |A z.1 z.2| ≤ Amax} :=
    measurableSet_le hA.abs measurable_const
  have hAia : ∀ᵐ i ∂μ, ∀ᵐ x ∂P, |A i x| ≤ Amax := Eventually.of_forall hAi
  have hAP : ∀ᵐ z ∂μ.prod P, |A z.1 z.2| ≤ Amax := (Measure.ae_prod_iff_ae_ae hAb).mpr hAia
  have hAx : ∀ᵐ x ∂P, ∀ᵐ i ∂μ, |A i x| ≤ Amax := (Measure.ae_ae_comm hAb).mp hAia
  have hVm (q) : MemLp (V q) 2 P :=
    (memLp_congr_ae (hVae q)).mpr (hZ₂.condExp one_le_two)
  refine ⟨G, hG, ?_⟩
  intro d hd
  let g (i : I) := G.time (G.select (d i))
  have hg : Measurable g := ((measurable_of_finite G.time).comp G.selectMeasurable).comp hd
  have hdp := departure_integrable_prod hA hAP hAmax hV hVB hd
  have hgp := departure_integrable_prod hA hAP hAmax hV hVB hg
  have hdi : Integrable (departureIntegral μ A V d) P := hdp.integral_prod_right
  have hgi : Integrable (departureIntegral μ A V g) P := hgp.integral_prod_right
  have hprec := departure_error hA hAi hAmax hVm hdp hgp (δ := ε * B) (by
    intro i
    rw [norm_congr ((hVae (g i)).sub (hVae (d i))) 2]
    exact hG.2 (d i))
  have hgrid := chronological_departure_bound hChronology hA hAx hpin hZ₂ hVae G d hd
  have htotal : lpNorm (departureIntegral μ A V d) 1 P ≤
      (↑(Nat.log2 (G.last + 1) + 1) : ℝ) * R * lpNorm Z 2 P +
        ε * Amax * B * μ.real univ := by
    calc
      _ ≤ lpNorm (departureIntegral μ A V g) 1 P +
          lpNorm (departureIntegral μ A V g - departureIntegral μ A V d) 1 P :=
        lpNorm_le_lpNorm_add_lpNorm_sub (memLp_one_iff_integrable.mpr hgi) le_rfl
      _ ≤ _ := by
        have h := add_le_add hgrid hprec
        convert h using 1
        ring
  refine ⟨hdi, htotal, ?_⟩
  intro W C hW hWC
  have hC : 0 ≤ C := by
    obtain ⟨x, hx⟩ := hWC.exists
    exact (abs_nonneg (W x)).trans hx
  have hWC' : ∀ᵐ x ∂P, ‖W x‖ ≤ C := hWC
  let H := departureIntegral μ A V d
  have hWH : Integrable (fun x => W x * H x) P := by
    simpa only [mul_comm] using hdi.mul_bdd hW.aestronglyMeasurable hWC'
  refine ⟨hWH, ?_⟩
  change |∫ x, W x * H x ∂P| ≤ _
  calc
    |∫ x, W x * H x ∂P| ≤ ∫ x, C * ‖H x‖ ∂P := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (hdi.norm.const_mul C)
      filter_upwards [hWC'] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = C * lpNorm H 1 P := by
      rw [integral_const_mul, lpNorm_one_eq_integral_norm hdi.aestronglyMeasurable]
    _ ≤ _ := mul_le_mul_of_nonneg_left htotal hC

end SKUpper

namespace SKUpper.W.K_II_11_2V2_4cdcd1ca8319

public theorem main : SKUpper.DepartureProjectionDepartureSquareSumV2Statement :=
  SKUpper.departureProjectionDepartureSquareSumV2_of_deps

end SKUpper.W.K_II_11_2V2_4cdcd1ca8319
