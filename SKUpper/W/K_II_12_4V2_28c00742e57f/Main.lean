module
public import SKUpper.Statements.II.RankCoefficientExpansionV2

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal Classical
namespace SKUpper

private theorem bounded_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (p : ℝ≥0∞) : MemLp f p μ :=
  MemLp.of_bound hf.aestronglyMeasurable B (.of_forall hB)

private theorem bounded_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  memLp_one_iff_integrable.mp (bounded_memLp hf hB 1)

private theorem sum_cells (u : Option ℕ) (f : ℕ → ℝ) :
    (∑ j : Fin (rankCells u).length, f j.val) = ((rankCells u).map f).sum := by
  rw [← Fin.sum_univ_fun_getElem]
  cases u with
  | none => simp [rankCells]
  | some j => simp [rankCells]

private theorem cell_mem (u : Option ℕ) (j : Fin (rankCells u).length) :
    j.val ∈ rankCells u := by
  cases u with
  | none => simpa [rankCells] using (show j.val = 0 by have := j.isLt; simp [rankCells] at this; omega)
  | some n => simpa [rankCells] using j.isLt

private theorem freeRanks_finite (D : Trial) : IsFiniteMeasure (freeRanks D.s) := by
  constructor
  rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

private theorem freeRanks_mass (D : Trial) : (freeRanks D.s).real univ ≤ 1 := by
  rw [Measure.real, freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
  linarith [D.floorRange.1]

private theorem rank_band_measurable (D : Trial) (band : ℕ) :
    MeasurableSet {w | freeQuantile D w ∈ cdfBand D band} := by
  let f : ℝ → ℝ := fun w => cdf D (freeQuantile D w)
  have hf : Measurable f :=
    (Paper.parisiCDF_measurable D.profile.val).comp
      (measurable_subtype_coe.comp
        (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s))
  change MeasurableSet {w | bandValue D.s band ≤ 1 ∧ bandValue D.s band ≤ f w ∧
    (f w < 2 * bandValue D.s band ∨ (1 < 2 * bandValue D.s band ∧ f w = 1))}
  exact (MeasurableSet.const _).inter ((measurableSet_le measurable_const hf).inter
    ((measurableSet_lt hf measurable_const).union
      ((MeasurableSet.const _).inter (measurableSet_eq_fun hf measurable_const))))

private theorem rank_basis_measurable (D : Trial) (band : ℕ) (u : Option ℕ) (h : ℕ) :
    Measurable (rankBasis D band u h) := by
  unfold rankBasis
  apply Measurable.ite (rank_band_measurable D band).compl measurable_const
  cases u
  · exact Measurable.ite measurableSet_Ioo measurable_const measurable_const
  · exact Measurable.ite measurableSet_Ioo measurable_const
      (Measurable.ite measurableSet_Ioo measurable_const measurable_const)

private theorem rank_basis_abs (D : Trial) (band : ℕ) (u : Option ℕ) (h : ℕ) (w : ℝ) :
    |rankBasis D band u h w| ≤ 1 := by
  unfold rankBasis
  split
  · norm_num
  · cases u <;> dsimp <;> split <;> try norm_num
    split <;> norm_num

private theorem rank_basis_squares (D : Trial) (band : ℕ) (u : Option ℕ) (w : ℝ) :
    (∑ j : Fin (rankCells u).length, (rankBasis D band u j.val w) ^ 2) ≤
      if freeQuantile D w ∈ cdfBand D band then 1 else 0 := by
  classical
  by_cases hw : freeQuantile D w ∈ cdfBand D band
  · rw [ite_eq_left hw]
    have hsq (i : ℕ) : (rankBasis D band u i w)^2 ≤ 1 := by
      nlinarith [abs_le.mp (rank_basis_abs D band u i w)]
    by_cases hi : ∃ j : Fin (rankCells u).length, rankBasis D band u j.val w ≠ 0
    · obtain ⟨j, hj⟩ := hi
      rw [Finset.sum_eq_single j]
      · exact hsq _
      · intro i _ hij
        suffices rankBasis D band u i.val w = 0 by rw [this, zero_pow (by decide)]
        cases u with
        | none =>
          exfalso
          have isub : Subsingleton (Fin (rankCells none).length) := by
            simpa [rankCells] using (inferInstance : Subsingleton (Fin 1))
          exact hij (Subsingleton.elim i j)
        | some n =>
          let L : ℝ := (1-D.s)/(2:ℝ)^n
          have hL : 0 < L := div_pos (by linarith [D.floorRange.2]) (by positivity)
          have hloc {h : ℕ} (hn : rankBasis D band (some n) h w ≠ 0) :
              (h:ℝ)*L < w ∧ w < (h:ℝ)*L + L := by
            simp only [rankBasis, ite_eq_right (not_not_intro hw)] at hn
            change (if w ∈ Ioo ((h:ℝ)*L) ((h:ℝ)*L+L/2) then (1:ℝ)
              else if w ∈ Ioo ((h:ℝ)*L+L/2) ((h:ℝ)*L+L) then -1 else 0) ≠ 0 at hn
            split at hn <;> rename_i H
            · exact ⟨H.1, by linarith [H.2]⟩
            · split at hn <;> rename_i H'
              · exact ⟨by linarith [H'.1], H'.2⟩
              · exact (hn rfl).elim
          by_contra hn
          have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
          rcases lt_or_gt_of_ne hne with h | h
          · have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
            have hh := mul_le_mul_of_nonneg_right hij' hL.le
            linarith [(hloc hn).2, (hloc hj).1]
          · have hji' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt h
            have hh := mul_le_mul_of_nonneg_right hji' hL.le
            linarith [(hloc hj).2, (hloc hn).1]
      · simp
    · push Not at hi
      simp [hi]
  · simp [hw, rankBasis]

private theorem sum_sSup_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (A : ι → Set ℝ) (hne : ∀ i, (A i).Nonempty) (r : ℝ)
    (hr : ∀ v : ι → ℝ, (∀ i, v i ∈ A i) → ∑ i ∈ s, v i ≤ r) :
    ∑ i ∈ s, sSup (A i) ≤ r := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    choose v hv using hne
    simpa using hr v hv
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← le_sub_iff_add_le]
    apply csSup_le (hne i)
    intro a ha
    rw [le_sub_iff_add_le]
    have hs : ∑ j ∈ s, sSup (A j) ≤ r - a := by
      apply ih
      intro v hv
      let w := Function.update v i a
      have hw : ∀ j, w j ∈ A j := by
        intro j
        by_cases hj : j = i
        · subst j; simpa [w] using ha
        · simpa [w, Function.update_of_ne hj] using hv j
      have H := hr w hw
      rw [Finset.sum_insert hi] at H
      have he : ∑ j ∈ s, w j = ∑ j ∈ s, v j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
      rw [he] at H
      have hw' : w i = a := Function.update_self i a v
      linarith
    linarith

private theorem masked_costs {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) (P : Measure Ω) (A : X → Ω → ℝ) {n : ℕ}
    (c : Fin n → X → ℝ) (hc : ∀ h, Measurable (c h))
    (φ : ℝ → ℝ) (hφ : ∀ a, 0 ≤ φ a) (hzero : φ 0 = 0) (cap : X → ℝ) (R : ℝ)
    (hcCap : ∀ x, ∑ h, φ (c h x) ≤ cap x)
    (hp : ∀ m (a : Fin m → X → ℝ), (∀ j, Measurable (a j)) →
      (∀ x, ∑ j, φ (a j x) ≤ cap x) →
      (∑ j, lpNorm (fun x => ∫ i, a j i * A i x ∂μ) 2 P ^ 2) ≤ R^2) :
    ∃ r : Fin n → ℝ,
      (∀ h, MaskedPinBound μ P (fun i x => c h i * A i x) (r h)) ∧
      (∑ h, (r h)^2) ≤ R^2 := by
  classical
  let cost (h : Fin n) : Set ℝ := {t | ∃ (m : ℕ) (E : Fin m → Set X),
    (∀ j, MeasurableSet (E j)) ∧ Pairwise (fun j k => Disjoint (E j) (E k)) ∧
    t = ∑ j, lpNorm (fun x => ∫ i, c h i * A i x ∂μ.restrict (E j)) 2 P ^ 2}
  have hzeroCost (h) : 0 ∈ cost h := by
    refine ⟨0, fun j => j.elim0, fun j => j.elim0, ?_, by simp⟩
    intro j
    exact j.elim0
  have hsum (v : Fin n → ℝ) (hv : ∀ h, v h ∈ cost h) : ∑ h, v h ≤ R^2 := by
    choose m E hE hdis hv' using hv
    let e := Fintype.equivFin (Σ h, Fin (m h))
    let a (j : (Σ h, Fin (m h))) := (E j.1 j.2).indicator (c j.1)
    have hmass (x : X) : ∑ j, φ (a j x) ≤ cap x := by
      rw [Fintype.sum_sigma]
      refine le_trans (Finset.sum_le_sum fun h _ => ?_) (hcCap x)
      by_cases hx : ∃ b, x ∈ E h b
      · obtain ⟨b, hb⟩ := hx
        rw [Finset.sum_eq_single b]
        · simp [a, hb]
        · intro j _ hj
          have hn : x ∉ E h j := fun hmem => Set.disjoint_left.mp (hdis h hj) hmem hb
          simp [a, hn, hzero]
        · simp
      · push Not at hx
        simpa [a, hx, hzero] using hφ (c h x)
    have hout := hp _ (a ∘ e.symm)
      (fun j => (hc _).indicator (hE _ _))
      (fun x => (Fintype.sum_equiv e (fun j => φ (a j x))
        (fun j => φ (a (e.symm j) x)) (by simp)).ge.trans (hmass x))
    have heq (j : (Σ h, Fin (m h))) (x : Ω) :
        (∫ i, a j i * A i x ∂μ) = ∫ i, c j.1 i * A i x ∂μ.restrict (E j.1 j.2) := by
      rw [← integral_indicator (hE _ _)]
      congr 1
      funext i
      by_cases hi : i ∈ E j.1 j.2 <;> simp [a, hi]
    calc
      ∑ h, v h = ∑ j : (Σ h, Fin (m h)),
          lpNorm (fun x => ∫ i, a j i * A i x ∂μ) 2 P ^ 2 := by
        rw [Fintype.sum_sigma]
        simp only [heq, hv']
      _ = ∑ j, lpNorm (fun x => ∫ i, (a ∘ e.symm) j i * A i x ∂μ) 2 P ^ 2 :=
        Fintype.sum_equiv e _ _ (by simp)
      _ ≤ R^2 := hout
  have hbdd (h : Fin n) : BddAbove (cost h) := by
    refine ⟨R^2, fun a ha => ?_⟩
    let v (j : Fin n) : ℝ := if j = h then a else 0
    have H := hsum v (fun j => by
      by_cases hj : j = h
      · subst j; simpa [v] using ha
      · simpa [v, hj] using hzeroCost j)
    simpa [v] using H
  have hnonneg (h : Fin n) : 0 ≤ sSup (cost h) := le_csSup (hbdd h) (hzeroCost h)
  let r (h : Fin n) := Real.sqrt (sSup (cost h))
  have hr (h) : (r h)^2 = sSup (cost h) := Real.sq_sqrt (hnonneg h)
  refine ⟨r, fun h => ⟨Real.sqrt_nonneg _, ?_⟩, ?_⟩
  · intro m E hE hdis
    rw [hr]
    exact le_csSup (hbdd h) ⟨m, E, hE, hdis, rfl⟩
  · simpa only [hr] using sum_sSup_le Finset.univ cost (fun h => ⟨0, hzeroCost h⟩) _ hsum

private theorem weighted_scale {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} {P : Measure Ω} {A : X → Ω → ℝ} {R B : ℝ}
    (h : WeightedPinBound μ P A R) (hB : 0 ≤ B)
    (n : ℕ) (a : Fin n → X → ℝ) (ha : ∀ j, Measurable (a j))
    (hc : ∀ x, ∑ j, |a j x| ≤ B) :
    (∑ j, lpNorm (fun x => ∫ i, a j i * A i x ∂μ) 2 P ^ 2) ≤ (B*R)^2 := by
  let c (j : Fin n) (x : X) := a j x / B
  have hc' (x) : ∑ j, |c j x| ≤ 1 := by
    by_cases hB' : B = 0
    · simp [c, hB']
    · simp only [c, abs_div, abs_of_nonneg hB, ← Finset.sum_div]
      exact (div_le_iff₀ (lt_of_le_of_ne hB (Ne.symm hB'))).2 (by simpa using hc x)
  have heq (j) : (fun x => ∫ i, a j i * A i x ∂μ) =
      B • (fun x => ∫ i, c j i * A i x ∂μ) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
    congr 1
    funext i
    have hh : |a j i| ≤ B := (Finset.single_le_sum (fun k _ => abs_nonneg (a k i))
      (Finset.mem_univ j)).trans (hc i)
    by_cases hz : B = 0
    · have := (abs_le.mp hh)
      have h0 : a j i = 0 := by linarith
      simp [h0, hz]
    · dsimp [c]
      field_simp
  calc
    _ = B^2 * ∑ j, lpNorm (fun x => ∫ i, c j i * A i x ∂μ) 2 P ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [heq, lpNorm_const_smul]
      simp [Real.norm_eq_abs, abs_of_nonneg hB, mul_pow]
    _ ≤ B^2 * R^2 := mul_le_mul_of_nonneg_left
      (h.2 n c (fun j => (ha j).div_const _) (.of_forall hc')) (sq_nonneg B)
    _ = (B*R)^2 := (mul_pow B R 2).symm

private theorem unmasked_cost {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} {P : Measure Ω} {A : X → Ω → ℝ} {R : ℝ}
    (h : MaskedPinBound μ P A R) : lpNorm (fun x => ∫ i, A i x ∂μ) 2 P ^ 2 ≤ R^2 := by
  have H := h.2 1 (fun _ => univ) (fun _ => MeasurableSet.univ)
    (fun i j hij => (hij (Subsingleton.elim _ _)).elim)
  simpa using H

private theorem lpNorm_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (h : f =ᵐ[μ] g) (p : ℝ≥0∞) : lpNorm f p μ = lpNorm g p μ :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae h)

private def clipTerminal {X Ω : Type*} (A : X → Ω → ℝ) (B : ℝ) (i : X) (x : Ω) : ℝ :=
  if |A i x| ≤ B then A i x else 0

private theorem clip_measurable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {A : X → Ω → ℝ} (hA : Measurable (Function.uncurry A)) (B : ℝ) :
    Measurable (Function.uncurry (clipTerminal A B)) :=
  Measurable.ite (measurableSet_le hA.abs measurable_const) hA measurable_const

private theorem clip_bound {X Ω : Type*} (A : X → Ω → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∀ i x, |clipTerminal A B i x| ≤ B := by
  intro i x
  unfold clipTerminal
  split <;> simp [*]

private theorem clip_label_ae {X Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : X → Ω → ℝ} {B : ℝ} (hA : ∀ i, ∀ᵐ x ∂P, |A i x| ≤ B) (i : X) :
    clipTerminal A B i =ᵐ[P] A i :=
  (hA i).mono (fun x hx => by simp [clipTerminal, hx])

private theorem clip_sample_ae {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} [IsFiniteMeasure μ] {P : Measure Ω} [IsFiniteMeasure P]
    {A : X → Ω → ℝ} {B : ℝ} (hA : Measurable (Function.uncurry A))
    (hB : ∀ i, ∀ᵐ x ∂P, |A i x| ≤ B) : ∀ᵐ x ∂P, ∀ᵐ i ∂μ, clipTerminal A B i x = A i x := by
  let E := {z : X × Ω | clipTerminal A B z.1 z.2 = A z.1 z.2}
  have hE : MeasurableSet E := measurableSet_eq_fun (clip_measurable hA B) hA
  have H : ∀ᵐ z ∂μ.prod P, z ∈ E :=
    (Measure.ae_prod_mem_iff_ae_ae_mem hE).2 (.of_forall (clip_label_ae hB))
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := P) (ν := μ)).quasiMeasurePreserving.ae H)

private theorem clip_integral_ae {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} {P : Measure Ω} {A : X → Ω → ℝ} {B : ℝ}
    (hA : ∀ᵐ x ∂P, ∀ᵐ i ∂μ, clipTerminal A B i x = A i x) (a : X → ℝ) :
    (fun x => ∫ i, a i * clipTerminal A B i x ∂μ) =ᵐ[P] (fun x => ∫ i, a i * A i x ∂μ) :=
  hA.mono fun _ hx => integral_congr_ae (hx.mono fun i hi => congrArg (a i * ·) hi)

private theorem clip_joint {X Ω : Type*} [MeasurableSpace X] [m : MeasurableSpace Ω]
    {μ : Measure X} {P : Measure Ω} {F : Filtration Level m}
    {A : X → Ω → ℝ} {B : ℝ} {W : X → Level → Ω → ℝ}
    (hA : ∀ i, ∀ᵐ x ∂P, |A i x| ≤ B)
    (hW : JointProjectionVersion μ P F (clipTerminal A B) B W) :
    JointProjectionVersion μ P F A B W := by
  refine ⟨hW.1, hW.2.1, hW.2.2.mono fun i hi => ⟨fun q => ?_, hi.2⟩⟩
  exact (hi.1 q).trans (condExp_congr_ae (clip_label_ae hA i))

private def onRankBand (D : Trial) (band : ℕ) {T : Type*} (f : ℝ → T → ℝ)
    (w : ℝ) (x : T) : ℝ :=
  if freeQuantile D w ∈ cdfBand D band then f w x else 0

private theorem band_joint {Ω : Type} [m : MeasurableSpace Ω] (D : Trial) (band : ℕ)
    {P : Measure Ω} {F : Filtration Level m} {V : ℝ → Ω → ℝ} {B : ℝ}
    {W : ℝ → Level → Ω → ℝ} (hB : 0 ≤ B)
    (hV : ∀ w, freeQuantile D w ∉ cdfBand D band → ∀ x, V w x = 0)
    (hW : JointProjectionVersion (freeRanks D.s) P F V B W) :
    JointProjectionVersion (freeRanks D.s) P F V B
      (fun w q x => onRankBand D band (fun w (z : Level × Ω) => W w z.1 z.2) w (q,x)) := by
  refine ⟨Measurable.ite (measurable_fst (rank_band_measurable D band)) hW.1 measurable_const,
    fun w q x => ?_, hW.2.2.mono fun w hw => ?_⟩
  · by_cases h : freeQuantile D w ∈ cdfBand D band <;>
      simp [onRankBand, h, hW.2.1 w q x, hB]
  · by_cases h : freeQuantile D w ∈ cdfBand D band
    · simpa only [onRankBand, ite_eq_left h] using hw
    · have hz : V w = 0 := funext (hV w h)
      refine ⟨fun q => ?_, .of_forall fun x q => ?_⟩
      · simp [onRankBand, h, hz, Pi.zero_def]
      · simpa only [onRankBand, ite_eq_right h] using
          (continuousWithinAt_const : ContinuousWithinAt (fun _ : Level => (0:ℝ)) (Ici q) q)

private def weightedTerminal {X Ω : Type*} [MeasurableSpace X]
    (μ : Measure X) (a : X → ℝ) (U : X → Ω → ℝ) (x : Ω) : ℝ :=
  ∫ i, a i * U i x ∂μ

private theorem terminal_measurable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} [IsFiniteMeasure μ] {a : X → ℝ} {U : X → Ω → ℝ}
    (ha : Measurable a) (hU : Measurable (Function.uncurry U)) :
    Measurable (weightedTerminal μ a U) :=
  ((ha.comp measurable_fst).mul hU).stronglyMeasurable.integral_prod_left'.measurable

private theorem terminal_bound {X Ω : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {a : X → ℝ} {U : X → Ω → ℝ} {A B : ℝ}
    (ha : ∀ i, |a i| ≤ A) (hU : ∀ i x, |U i x| ≤ B) (hA : 0 ≤ A) (x : Ω) :
    |weightedTerminal μ a U x| ≤ A * B * μ.real univ := by
  rw [← Real.norm_eq_abs, weightedTerminal]
  apply norm_integral_le_of_norm_le_const
  exact .of_forall fun i => by
    simpa only [Real.norm_eq_abs, abs_mul] using mul_le_mul (ha i) (hU i x) (abs_nonneg _) hA

private theorem sum_mul_le_of_squares {n : ℕ} {a b : Fin n → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∑ j, (a j)^2 ≤ A^2)
    (hb : ∑ j, (b j)^2 ≤ B^2) : ∑ j, a j * b j ≤ A * B := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hmul := mul_le_mul ha hb (Finset.sum_nonneg fun j _ => sq_nonneg (b j)) (sq_nonneg A)
  have h := hh.trans hmul
  rw [← mul_pow] at h
  exact (abs_le_of_sq_le_sq' h (mul_nonneg hA hB)).2

private theorem lpNorm_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    lpNorm (fun x => f x * g x) 1 P ≤ lpNorm f 2 P * lpNorm g 2 P := by
  have hp : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq hp
    (by simpa using hf : MemLp f (ENNReal.ofReal 2) P)
    (by simpa using hg : MemLp g (ENNReal.ofReal 2) P)
  change lpNorm (f * g) 1 P ≤ _
  rw [lpNorm_one_eq_integral_norm (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable),
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  simpa only [Pi.mul_apply, norm_mul, ENNReal.toReal_ofNat, one_div] using h

private theorem sum_norm_bound {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (a : ι → ℝ)
    (hf : ∀ j ∈ s, Integrable (f j) P) (ha : ∀ j ∈ s, lpNorm (f j) 1 P ≤ a j) :
    Integrable (fun x => ∑ j ∈ s, f j x) P ∧
      lpNorm (fun x => ∑ j ∈ s, f j x) 1 P ≤ ∑ j ∈ s, a j := by
  refine ⟨integrable_finsetSum s hf, ?_⟩
  have heq : (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, f j := by
    funext x
    simp only [Finset.sum_apply]
  rw [heq]
  exact (lpNorm_sum_le (fun j hj => memLp_one_iff_integrable.mpr (hf j hj)) le_rfl).trans
    (Finset.sum_le_sum ha)

private theorem fixed_depth {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (f g : Fin n → Ω → ℝ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ j, MemLp (f j) 2 P) (hg : ∀ j, MemLp (g j) 2 P)
    (hfa : ∑ j, lpNorm (f j) 2 P ^ 2 ≤ A^2) (hgb : ∑ j, lpNorm (g j) 2 P ^ 2 ≤ B^2) :
    Integrable (fun x => ∑ j, f j x * g j x) P ∧
      lpNorm (fun x => ∑ j, f j x * g j x) 1 P ≤ A * B := by
  have hInt (j) : Integrable (fun x => f j x * g j x) P := (hf j).integrable_mul (hg j)
  obtain ⟨h, h'⟩ := sum_norm_bound Finset.univ (fun j x => f j x * g j x)
    (fun j => lpNorm (f j) 2 P * lpNorm (g j) 2 P) (fun j _ => hInt j)
    (fun j _ => lpNorm_mul_le (hf j) (hg j))
  exact ⟨h, h'.trans (sum_mul_le_of_squares hA hB hfa hgb)⟩

private def gridPrecision (J : ℕ) : ℝ := ((2:ℝ)^(2*J))⁻¹

private theorem gridPrecision_pos (J : ℕ) : 0 < gridPrecision J := by
  unfold gridPrecision
  positivity

private theorem gridPrecision_le_one (J : ℕ) : gridPrecision J ≤ 1 := by
  unfold gridPrecision
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))

private theorem gridPrecision_mul (J : ℕ) : (2:ℝ)^J * gridPrecision J = (2:ℝ)^(-(J:ℝ)) := by
  rw [gridPrecision, Real.rpow_neg (by norm_num), Real.rpow_natCast, two_mul, pow_add]
  have h : (2:ℝ)^J ≠ 0 := by positivity
  field_simp

private theorem grid_log_bound (J n : ℕ) (hn : 0 < n)
    (h : n ≤ ⌈(gridPrecision J)⁻¹ ^ 2⌉₊ + 2) :
    n.log2 + 1 ≤ 4*J + 4 := by
  have hh : (gridPrecision J)⁻¹ ^ 2 = ((2^(4*J) : ℕ) : ℝ) := by
    rw [gridPrecision, inv_inv, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    omega
  rw [hh, Nat.ceil_natCast] at h
  rw [Nat.log2_eq_log_two]
  have hsize : n < 2^(4*J+2) := by
    rw [pow_add]
    have hp : 0 < (2:ℕ)^(4*J) := by positivity
    omega
  have hl := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.ne_of_gt hn)).2 hsize
  omega

private theorem projected_depth {X Ω : Type} [MeasurableSpace X] [m : MeasurableSpace Ω]
    (departure : DepartureProjectionV2Statement) (μ : Measure X)
    [IsFiniteMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration Level m)
    (hF : UsualProjectionFiltration P F) {n J : ℕ} (hn : n ≤ 2^J)
    (d : X → Level) (hd : Measurable d) (A : Fin n → X → Ω → ℝ)
    (Z : Fin n → Ω → ℝ) (T : Fin n → Level → Ω → ℝ) (r : Fin n → ℝ)
    (R S Amax Bmax : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (hA : 0 ≤ Amax) (hB : 0 ≤ Bmax)
    (hAm : ∀ j, Measurable (Function.uncurry (A j))) (hAb : ∀ j i x, |A j i x| ≤ Amax)
    (hZm : ∀ j, Measurable (Z j)) (hZb : ∀ j x, |Z j x| ≤ Bmax)
    (hTm : ∀ j, Measurable (Function.uncurry (T j))) (hTb : ∀ j q x, |T j q x| ≤ Bmax)
    (hT : ∀ j q, T j q =ᵐ[P] P[Z j | F q])
    (hmask : ∀ j, MaskedPinBound μ P (A j) (r j)) (hr : ∑ j, (r j)^2 ≤ R^2)
    (hZ : ∑ j, lpNorm (Z j) 2 P ^ 2 ≤ S^2) :
    let H := fun x => ∑ j, ∫ i, A j i x * T j (d i) x ∂μ
    Integrable H P ∧ lpNorm H 1 P ≤
      (4*(J:ℝ) + 4) * (R*S) + (2:ℝ)^(-(J:ℝ)) * Amax * Bmax * μ.real univ := by
  dsimp only
  let ε := gridPrecision J
  let err := ε * Amax * Bmax * μ.real univ
  have hcell (j : Fin n) :
      Integrable (fun x => ∫ i, A j i x * T j (d i) x ∂μ) P ∧
      lpNorm (fun x => ∫ i, A j i x * T j (d i) x ∂μ) 1 P ≤
        (4*(J:ℝ)+4) * (r j * lpNorm (Z j) 2 P) + err := by
    obtain ⟨G, hG, hest⟩ := departure.2.2 departure.2.1 X Ω μ P F hF (A j) (r j) Amax (hAm j)
      hA (fun i => .of_forall (hAb j i)) (hmask j) (Z j) Bmax ε (hZm j)
      hB (.of_forall (hZb j)) (gridPrecision_pos J) (gridPrecision_le_one J)
      (T j) (hTm j) (hTb j) (hT j)
    have hGlog := grid_log_bound J (G.last + 1) (by omega) hG.1
    have hl : ((G.last + 1).log2 + 1 : ℕ) ≤ 4*J+4 := hGlog
    have hl' : (((G.last + 1).log2 + 1 : ℕ) : ℝ) ≤ 4*(J:ℝ)+4 := by exact_mod_cast hl
    have hest' := hest d hd
    refine ⟨hest'.1, hest'.2.1.trans ?_⟩
    dsimp only [err]
    rw [mul_assoc _ (r j)]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hl'
      (mul_nonneg (hmask j).1 (show 0 ≤ lpNorm (Z j) 2 P from lpNorm_nonneg))) _
  obtain ⟨hInt, hnorm⟩ := sum_norm_bound Finset.univ
    (fun j x => ∫ i, A j i x * T j (d i) x ∂μ)
    (fun j => (4*(J:ℝ)+4) * (r j * lpNorm (Z j) 2 P) + err)
    (fun j _ => (hcell j).1) (fun j _ => (hcell j).2)
  refine ⟨hInt, hnorm.trans ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hrs := sum_mul_le_of_squares hR hS hr hZ
  apply add_le_add (mul_le_mul_of_nonneg_left hrs (by positivity))
  have hn' : (n:ℝ) ≤ (2:ℝ)^J := by exact_mod_cast hn
  calc
    (n:ℝ) * err ≤ (2:ℝ)^J * err := mul_le_mul_of_nonneg_right hn'
      (by dsimp [err, ε]; positivity [gridPrecision_pos J])
    _ = _ := by simp only [err, ε, ← mul_assoc, gridPrecision_mul]

private theorem ae_bound_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {B : ℝ} (h : ∀ᵐ x ∂P, |f x| ≤ B) :
    0 ≤ B := by
  obtain ⟨x, hx⟩ := h.exists
  exact (abs_nonneg (f x)).trans hx

private theorem make_price {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    (μ : Measure I) (ν : Measure ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (k A B) {price : ℝ} {H : Ω → ℝ}
    (he : (fun x => ∫ i, ∫ w, k i w * A i w x * B i w x ∂ν ∂μ) =ᵐ[P] H)
    (hH : Integrable H P) (hprice : lpNorm H 1 P ≤ price) :
    RankProjectionPriceOn μ ν P k A B price := by
  dsimp only [RankProjectionPriceOn]
  have hInt := hH.congr he.symm
  refine ⟨hInt, (lpNorm_ae he 1).le.trans hprice, fun W C hW hb => ?_⟩
  have hC := ae_bound_nonneg hb
  refine ⟨hInt.bdd_mul hW.aestronglyMeasurable (.mono hb fun _ hx => hx), ?_⟩
  have hh := norm_integral_le_of_norm_le (hInt.norm.const_mul C)
    (f := fun x => W x * (∫ i, ∫ w, k i w * A i w x * B i w x ∂ν ∂μ))
    (hb.mono fun x hx => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  rw [integral_const_mul, ← lpNorm_one_eq_integral_norm hInt.aestronglyMeasurable,
    Real.norm_eq_abs, lpNorm_ae he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hprice hC)

private def rankForm {I Ω : Type*} [MeasurableSpace I] (μ : Measure I) (ν : Measure ℝ)
    (k : I → ℝ → ℝ) (Q : I → ℝ → Ω → ℝ) (x : Ω) : ℝ :=
  ∫ z : I × ℝ, k z.1 z.2 * Q z.1 z.2 x ∂μ.prod ν

private theorem form_measurable {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    (μ : Measure I) [IsFiniteMeasure μ] (ν : Measure ℝ) [IsFiniteMeasure ν]
    {k : I → ℝ → ℝ} {Q : I → ℝ → Ω → ℝ}
    (hk : Measurable (Function.uncurry k))
    (hQ : Measurable (fun z : I × (ℝ × Ω) => Q z.1 z.2.1 z.2.2)) :
    Measurable (rankForm μ ν k Q) := by
  have hm : Measurable (fun z : (I × ℝ) × Ω => k z.1.1 z.1.2 * Q z.1.1 z.1.2 z.2) :=
    (hk.comp measurable_fst).mul
      (hQ.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

private theorem form_integrable_slice {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    {μ : Measure I} [IsFiniteMeasure μ] {ν : Measure ℝ} [IsFiniteMeasure ν]
    {k : I → ℝ → ℝ} {Q : I → ℝ → Ω → ℝ} {B M : ℝ} (hB : 0 ≤ B)
    (hk : Measurable (Function.uncurry k)) (hkb : ∀ i w, |k i w| ≤ B)
    (hQ : Measurable (fun z : I × (ℝ × Ω) => Q z.1 z.2.1 z.2.2))
    (hQb : ∀ i w x, |Q i w x| ≤ M) (x : Ω) :
    Integrable (fun z : I × ℝ => k z.1 z.2 * Q z.1 z.2 x) (μ.prod ν) := by
  apply bounded_integrable (B := B*M)
    (hk.mul (hQ.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))))
  exact fun z => by
    change |k z.1 z.2 * Q z.1 z.2 x| ≤ B*M
    rw [abs_mul]
    exact mul_le_mul (hkb _ _) (hQb _ _ _) (abs_nonneg _) hB

private theorem form_forward {I Ω : Type*} [MeasurableSpace I]
    (μ : Measure I) [IsFiniteMeasure μ] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (a : I → ℝ) (b : ℝ → ℝ) (U : I → Ω → ℝ) (V : I → ℝ → Ω → ℝ)
    (hi : ∀ x, Integrable (fun z : I × ℝ => (a z.1 * b z.2) * (U z.1 x * V z.1 z.2 x))
      (μ.prod ν)) :
    rankForm μ ν (fun i w => a i * b w) (fun i w x => U i x * V i w x) =
      (fun x => ∫ i, (a i * U i x) * weightedTerminal ν b (V i) x ∂μ) := by
  funext x
  rw [rankForm, integral_prod _ (hi x)]
  apply integral_congr_ae
  refine .of_forall fun i => ?_
  change (∫ w, (a i * b w) * (U i x * V i w x) ∂ν) =
    (a i * U i x) * (∫ w, b w * V i w x ∂ν)
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall (fun _ => by dsimp; ring)

private theorem form_reverse {I Ω : Type*} [MeasurableSpace I]
    (μ : Measure I) [IsFiniteMeasure μ] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (a : I → ℝ) (b : ℝ → ℝ) (U : I → ℝ → Ω → ℝ) (V : ℝ → Ω → ℝ)
    (hi : ∀ x, Integrable (fun z : I × ℝ => (a z.1 * b z.2) * (U z.1 z.2 x * V z.2 x))
      (μ.prod ν)) :
    rankForm μ ν (fun i w => a i * b w) (fun i w x => U i w x * V w x) =
      (fun x => ∫ w, (b w * V w x) * weightedTerminal μ a (fun i => U i w) x ∂ν) := by
  funext x
  rw [rankForm, integral_prod_symm _ (hi x)]
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  change (∫ i, (a i * b w) * (U i w x * V w x) ∂μ) =
    (b w * V w x) * (∫ i, a i * U i w x ∂μ)
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall (fun _ => by dsimp; ring)

private theorem form_sum {I Ω : Type*} [MeasurableSpace I]
    (μ : Measure I) (ν : Measure ℝ) {ι : Type*} [Fintype ι]
    (k : ι → I → ℝ → ℝ) (Q : I → ℝ → Ω → ℝ)
    (hi : ∀ j x, Integrable (fun z : I × ℝ => k j z.1 z.2 * Q z.1 z.2 x) (μ.prod ν)) :
    rankForm μ ν (fun i w => ∑ j, k j i w) Q =
      (fun x => ∑ j, rankForm μ ν (k j) Q x) := by
  funext x
  simp only [rankForm, Finset.sum_mul]
  exact integral_finsetSum _ (fun j _ => hi j x)

private def depthCoefficient (D : Trial) (band : ℕ) (u : Option ℕ) {I : Type}
    (k : I → ℝ → ℝ) (i : I) (w : ℝ) : ℝ :=
  ∑ j : Fin (rankCells u).length, rankContrast D.s k u j.val i * rankBasis D band u j.val w

private def haarDepths (J : ℕ) : List (Option ℕ) := none :: (List.range J).map some

private theorem haar_depth_length (J : ℕ) : (haarDepths J).length = J+1 := by
  simp [haarDepths]

private theorem cell_count (J : ℕ) {u : Option ℕ} (hu : u ∈ haarDepths J) :
    (rankCells u).length ≤ 2^J := by
  cases u with
  | none => simp [rankCells, Nat.one_le_pow]
  | some j =>
    have hj : j < J := by simpa [haarDepths] using hu
    simpa only [rankCells, List.length_range] using Nat.pow_le_pow_right (by decide : 0 < 2) hj.le

private theorem depth_coefficient_bound (D : Trial) (band : ℕ) (u : Option ℕ) {I : Type}
    (k : I → ℝ → ℝ) {b₀ : ℝ}
    (hs : ∀ i, ((rankCells u).map fun h => |rankContrast D.s k u h i|).sum ≤ b₀)
    (i : I) (w : ℝ) : |depthCoefficient D band u k i w| ≤ b₀ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh := (sum_cells u (fun h => |rankContrast D.s k u h i|)).le.trans (hs i)
  refine (Finset.sum_le_sum fun j _ => ?_).trans hh
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (rank_basis_abs D band u j.val w)

private theorem rank_expansion_as_sum (D : Trial) (band J : ℕ) {I : Type}
    (k : I → ℝ → ℝ) (i : I) (w : ℝ) :
    rankExpansion D band J k i w =
      ∑ j : Fin (haarDepths J).length, depthCoefficient D band (haarDepths J)[j.val] k i w := by
  rw [Fin.sum_univ_fun_getElem (haarDepths J) (fun u => depthCoefficient D band u k i w)]
  change ((haarDepths J).map fun u => ((rankCells u).map fun h =>
    rankContrast D.s k u h i * rankBasis D band u h w).sum).sum = _
  congr 1
  apply List.map_congr_left
  intro u _
  exact (sum_cells u (fun h => rankContrast D.s k u h i * rankBasis D band u h w)).symm

private theorem truncation_bound {I Ω : Type} [MeasurableSpace I] [MeasurableSpace Ω]
    (D : Trial) (band J : ℕ) (μ : Measure I) [IsFiniteMeasure μ]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : I → ℝ → ℝ) (b₀ : ℝ)
    (hb₀ : 0 ≤ b₀) (hk : Measurable (Function.uncurry k)) (hkb : ∀ i w, |k i w| ≤ b₀)
    (hm : ∀ u h, h ∈ rankCells u → Measurable (rankContrast D.s k u h))
    (hs : ∀ u i, ((rankCells u).map fun h => |rankContrast D.s k u h i|).sum ≤ b₀)
    (ht : ∀ i, (∫ w, |(if freeQuantile D w ∈ cdfBand D band then k i w else 0) -
      rankExpansion D band J k i w| ∂freeRanks D.s) ≤ b₀ * (2:ℝ)^(-(J:ℝ)))
    (Q : I → ℝ → Ω → ℝ) (M L : ℝ) (hM : 0 ≤ M)
    (hQ : Measurable (fun z : I × (ℝ × Ω) => Q z.1 z.2.1 z.2.2))
    (hQb : ∀ i w x, |Q i w x| ≤ M)
    (hQ0 : ∀ i w, freeQuantile D w ∉ cdfBand D band → ∀ x, Q i w x = 0)
    (hdepth : ∀ u ∈ haarDepths J,
      Integrable (rankForm μ (freeRanks D.s) (depthCoefficient D band u k) Q) P ∧
      lpNorm (rankForm μ (freeRanks D.s) (depthCoefficient D band u k) Q) 1 P ≤ L) :
    Integrable (rankForm μ (freeRanks D.s) k Q) P ∧
    lpNorm (rankForm μ (freeRanks D.s) k Q) 1 P ≤
      ((J:ℝ)+1) * L + b₀ * (2:ℝ)^(-(J:ℝ)) * M * μ.real univ := by
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ν := freeRanks_finite D
  let expansion := rankExpansion D band J k
  let kb (i : I) (w : ℝ) := if freeQuantile D w ∈ cdfBand D band then k i w else 0
  let diff (i : I) (w : ℝ) := kb i w - expansion i w
  let δ := (2:ℝ)^(-(J:ℝ))
  let c (j : Fin (haarDepths J).length) :=
    depthCoefficient D band (haarDepths J)[j.val] k
  have hcm (j) : Measurable (Function.uncurry (c j)) := by
    unfold c depthCoefficient Function.uncurry
    refine Finset.measurable_fun_sum _ (fun h _ => ?_)
    exact ((hm _ _ (cell_mem _ h)).comp measurable_fst).mul
      ((rank_basis_measurable D band _ _).comp measurable_snd)
  have hcb (j) : ∀ i w, |c j i w| ≤ b₀ :=
    depth_coefficient_bound D band _ k (hs _)
  have hce (i w) : expansion i w = ∑ j, c j i w := rank_expansion_as_sum D band J k i w
  have hEm : Measurable (Function.uncurry expansion) := by
    rw [show Function.uncurry expansion = (fun z : I × ℝ => ∑ j, c j z.1 z.2) from
      funext fun z => hce z.1 z.2]
    exact Finset.measurable_fun_sum _ (fun j _ => hcm j)
  have hEb (i w) : |expansion i w| ≤ ((J:ℝ)+1)*b₀ := by
    rw [hce]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ j, |c j i w| ≤ ∑ _ : Fin (haarDepths J).length, b₀ :=
        Finset.sum_le_sum (fun j _ => hcb j i w)
      _ = _ := by simp [haar_depth_length]
  have hdm : Measurable (Function.uncurry diff) :=
    (Measurable.ite (measurable_snd (rank_band_measurable D band)) hk measurable_const).sub hEm
  have hdb (i w) : |diff i w| ≤ b₀ + ((J:ℝ)+1)*b₀ := by
    have H : |diff i w| ≤ |kb i w| + |expansion i w| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (kb i w) 0 (expansion i w)
    refine H.trans (add_le_add ?_ (hEb i w))
    by_cases hw : freeQuantile D w ∈ cdfBand D band
    · simpa [kb, hw] using hkb i w
    · simpa [kb, hw] using hb₀
  have hb : 0 ≤ b₀ + ((J:ℝ)+1)*b₀ := by positivity
  have hiD : Integrable (fun z : I × ℝ => |diff z.1 z.2|) (μ.prod ν) :=
    bounded_integrable hdm.abs (fun z => by simpa using hdb z.1 z.2)
  have hErrB (x : Ω) : |rankForm μ ν diff Q x| ≤ b₀ * δ * M * μ.real univ := by
    have hI := form_integrable_slice (μ := μ) (ν := ν) hb hdm hdb hQ hQb x
    calc
      |rankForm μ ν diff Q x| ≤ ∫ z : I × ℝ, |diff z.1 z.2 * Q z.1 z.2 x| ∂μ.prod ν := by
        simpa only [Real.norm_eq_abs, rankForm] using
          norm_integral_le_integral_norm (μ := μ.prod ν) (fun z : I × ℝ => diff z.1 z.2 * Q z.1 z.2 x)
      _ ≤ ∫ z : I × ℝ, |diff z.1 z.2| * M ∂μ.prod ν :=
        integral_mono hI.abs (hiD.mul_const M) (fun z => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hQb _ _ _) (abs_nonneg _))
      _ = (∫ i, ∫ w, |diff i w| ∂ν ∂μ) * M := by
        rw [integral_mul_const, integral_prod _ hiD]
      _ ≤ (∫ _ : I, b₀ * δ ∂μ) * M :=
        mul_le_mul_of_nonneg_right
          (integral_mono hiD.integral_prod_left (integrable_const _) ht) hM
      _ = b₀ * δ * M * μ.real univ := by rw [integral_const, smul_eq_mul]; ring
  have hErr : Integrable (rankForm μ ν diff Q) P :=
    bounded_integrable (form_measurable μ ν hdm hQ) hErrB
  have hErrN : lpNorm (rankForm μ ν diff Q) 1 P ≤ b₀ * δ * M * μ.real univ := by
    rw [lpNorm_one_eq_integral_norm hErr.aestronglyMeasurable]
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hErr.norm (integrable_const _) hErrB
  have hExpand : rankForm μ ν expansion Q = (fun x => ∑ j, rankForm μ ν (c j) Q x) := by
    have he : expansion = (fun i w => ∑ j, c j i w) := funext fun i => funext (hce i)
    rw [he]
    exact form_sum μ ν c Q (fun j x =>
      form_integrable_slice hb₀ (hcm j) (hcb j) hQ hQb x)
  have hcell (j : Fin (haarDepths J).length) :=
    hdepth (haarDepths J)[j.val] (List.getElem_mem (l := haarDepths J) j.isLt)
  obtain ⟨heInt, heNorm⟩ := sum_norm_bound Finset.univ (fun j => rankForm μ ν (c j) Q)
    (fun _ => L) (fun j _ => (hcell j).1) (fun j _ => (hcell j).2)
  have hEn : lpNorm (rankForm μ ν expansion Q) 1 P ≤ ((J:ℝ)+1)*L := by
    rw [hExpand]
    simpa [haar_depth_length] using heNorm
  rw [← hExpand] at heInt
  have heq : rankForm μ ν k Q = rankForm μ ν expansion Q + rankForm μ ν diff Q := by
    funext x
    simp only [Pi.add_apply, rankForm]
    rw [← integral_add (form_integrable_slice (μ := μ) (ν := ν)
      (by positivity) hEm hEb hQ hQb x) (form_integrable_slice hb hdm hdb hQ hQb x)]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    by_cases h : freeQuantile D z.2 ∈ cdfBand D band
    · dsimp [diff, kb]
      rw [ite_eq_left h]
      ring
    · simp [hQ0 _ _ h]
  rw [heq]
  exact ⟨heInt.add hErr, (lpNorm_add_le (memLp_one_iff_integrable.mpr heInt)
    (g := rankForm μ ν diff Q) le_rfl).trans (add_le_add hEn hErrN)⟩

private def truncationDepth (K : ℝ) (N : ℕ) : ℕ := ⌈K * Real.log (N:ℝ) / Real.log 2⌉₊

private theorem truncation_precision (K : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    (2:ℝ)^(-(truncationDepth K N:ℝ)) ≤ (N:ℝ)^(-K) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h := (div_le_iff₀ hlog).mp (Nat.le_ceil (K * Real.log (N:ℝ) / Real.log 2))
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.rpow_def_of_pos hN']
  apply Real.exp_le_exp.mpr
  unfold truncationDepth
  linarith

private theorem truncation_size (K : ℝ) (hK : 0 < K) (N : ℕ) (hN : 2 ≤ N) :
    (truncationDepth K N:ℝ) + 1 ≤ (K / Real.log 2 + 2) * logSize N := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hn : 0 < Real.log (N:ℝ) := Real.log_pos (by linarith)
  have hl : Real.log (N:ℝ) ≤ Real.log (2 + (N:ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsize : 1 ≤ logSize N := by unfold logSize; linarith
  have hp : 0 ≤ K / Real.log 2 := div_nonneg hK.le hlog.le
  have hc := Nat.ceil_lt_add_one (show 0 ≤ K * Real.log (N:ℝ) / Real.log 2 from
    div_nonneg (mul_nonneg hK.le hn.le) hlog.le)
  have hx : Real.log (N:ℝ) ≤ logSize N := by unfold logSize; linarith
  have ht := mul_le_mul_of_nonneg_left hx hp
  change (truncationDepth K N:ℝ) < _ at hc
  rw [mul_div_right_comm] at hc
  nlinarith

private theorem combine_budget {z c l b m e δ t : ℝ}
    (hz : 1 ≤ z) (hzc : z ≤ c*l)
    (hb : 0 ≤ b) (hm : 0 ≤ m) (he : 0 ≤ e) (hδ : 0 ≤ δ) (hδt : δ ≤ t) :
    z * ((4*z) * (b*m) + δ*(b*e)) + b*δ*e ≤
      (4*c^2)*l^2*b*(m + t*e) := by
  have hz' : 0 ≤ z := by linarith
  have hzz : z + 1 ≤ 4*z^2 := by nlinarith [mul_nonneg hz' (sub_nonneg.mpr hz)]
  have hsq : z^2 ≤ (c*l)^2 := pow_le_pow_left₀ hz' hzc _
  calc
    _ = 4*z^2*(b*m) + (z+1)*(b*δ*e) := by ring
    _ ≤ 4*z^2*(b*m) + 4*z^2*(b*δ*e) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hzz (by positivity))
    _ = (4*z^2) * b * (m + δ*e) := by ring
    _ ≤ (4*(c*l)^2) * b * (m + t*e) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hb)
        (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hδt he))
        (by positivity) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
public theorem rankCoefficientExpansionJointDepthBoundV2_of_deps :
    SKUpper.RankCoefficientExpansionJointDepthBoundV2Statement := by
  intro departure forward reverse _chronology K hK
  let c := K / Real.log 2 + 2
  have hc : 0 < c := add_pos_of_nonneg_of_pos
    (div_nonneg hK.le (Real.log_nonneg (by norm_num))) (by norm_num)
  let C := 4*c^2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro D band I Ω mI mΩ μ hμ P hP S k b₀ U V Amax Bmax R₁ R₂ hN hk hUm hVm
    hUb hVb hVoff hUpin hVpin
  dsimp only
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ν := freeRanks_finite D
  let price := C * (logSize D.N)^2 * b₀ *
    (R₁*R₂ + (D.N:ℝ)^(-K)*Amax*Bmax*μ.real univ)
  obtain ⟨kb, kv, hkb, hkv, hkB, hkBound, _⟩ := hk.2.2.2
  have hb₀ : 0 ≤ b₀ := (add_nonneg hkb hkv).trans hkB
  have hkb₀ (i w) : |k i w| ≤ b₀ := (hkBound i w).trans (by linarith)
  have hB : 0 ≤ Bmax := ae_bound_nonneg (hVb 0)
  have hR₁ := hUpin.1
  have hR₂ := hVpin.1
  cases isEmpty_or_nonempty I with
  | inl hI =>
    let _ : IsEmpty I := hI
    have hμ0 := Measure.eq_zero_of_isEmpty μ
    have hprice : 0 ≤ price := by
      dsimp [price, C]
      rw [hμ0]
      simp only [measureReal_zero_apply, mul_zero, add_zero]
      positivity
    have hzero (A B : I → ℝ → Ω → ℝ) : RankProjectionPriceOn μ ν P k A B price := by
      apply make_price μ ν P k A B (H := 0)
      · simp [hμ0, Pi.zero_def]
      · exact integrable_zero _ _ _
      · simpa using hprice
    refine ⟨hzero _ _, fun F hF => ⟨?_, ?_⟩⟩
    · intro d hd
      obtain ⟨W, hW⟩ := departure.1 ℝ Ω ν P F hF V Bmax hB hVm hVb
      exact ⟨W, hW, hzero _ _⟩
    · intro d hd
      refine ⟨fun _ _ _ => 0, ⟨measurable_const, fun i => isEmptyElim i,
        .of_forall fun i => isEmptyElim i⟩, hzero _ _⟩
  | inr hI =>
    have hA : 0 ≤ Amax := ae_bound_nonneg (hUb hI.some)
    let Uc := clipTerminal U Amax
    let Vc := clipTerminal V Bmax
    have hUcm : Measurable (Function.uncurry Uc) := clip_measurable hUm Amax
    have hVcm : Measurable (Function.uncurry Vc) := clip_measurable hVm Bmax
    have hUcb : ∀ i x, |Uc i x| ≤ Amax := clip_bound U hA
    have hVcb : ∀ w x, |Vc w x| ≤ Bmax := clip_bound V hB
    have hVcoff (w) (hw : freeQuantile D w ∉ cdfBand D band) (x) : Vc w x = 0 := by
      simp [Vc, clipTerminal, hVoff w hw x]
    have hUae := clip_sample_ae (μ := μ) hUm hUb
    have hVae := clip_sample_ae (μ := ν) hVm hVb
    have hUint (a : I → ℝ) : lpNorm (weightedTerminal μ a Uc) 2 P =
        lpNorm (weightedTerminal μ a U) 2 P := lpNorm_ae (clip_integral_ae hUae a) 2
    have hVint (b : ℝ → ℝ) : lpNorm (weightedTerminal ν b Vc) 2 P =
        lpNorm (weightedTerminal ν b V) 2 P := lpNorm_ae (clip_integral_ae hVae b) 2
    have hUpin' : WeightedPinBound μ P Uc R₁ := by
      refine ⟨hR₁, fun n a ham ha => ?_⟩
      change (∑ j, lpNorm (weightedTerminal μ (a j) Uc) 2 P ^ 2) ≤ R₁^2
      have H := hUpin.2 n a ham ha
      change (∑ j, lpNorm (weightedTerminal μ (a j) U) 2 P ^ 2) ≤ R₁^2 at H
      simpa only [hUint] using H
    have hVpin' : RankPinBound D band P Vc R₂ := by
      refine ⟨hR₂, fun n a ham ha => ?_⟩
      change (∑ j, lpNorm (weightedTerminal ν (a j) Vc) 2 P ^ 2) ≤ R₂^2
      have H := hVpin.2 n a ham ha
      change (∑ j, lpNorm (weightedTerminal ν (a j) V) 2 P ^ 2) ≤ R₂^2 at H
      simpa only [hVint] using H
    obtain ⟨hcontrast, hsum, hhaar⟩ := forward.1 D band I S k b₀ hk
    let a (u : Option ℕ) (j : Fin (rankCells u).length) := rankContrast D.s k u j.val
    let b (u : Option ℕ) (j : Fin (rankCells u).length) := rankBasis D band u j.val
    have ham (u) (j) : Measurable (a u j) := hcontrast u j.val (cell_mem u j)
    have hbm (u) (j) : Measurable (b u j) := rank_basis_measurable D band u j.val
    have hsum' (u) (i) : ∑ j, |a u j i| ≤ b₀ := (sum_cells u _).le.trans (hsum u i)
    have hab (u) (j) (i) : |a u j i| ≤ b₀ :=
      (Finset.single_le_sum (fun j _ => abs_nonneg (a u j i)) (Finset.mem_univ j)).trans (hsum' u i)
    have hbb (u) (j) (w) : |b u j w| ≤ 1 := rank_basis_abs D band u j.val w
    have hra (u) := masked_costs μ P Uc (a u) (ham u) abs abs_nonneg abs_zero
      (fun _ => b₀) (b₀*R₁) (hsum' u) (weighted_scale hUpin' hb₀)
    have hrb (u) := masked_costs ν P Vc (b u) (hbm u) (fun x => x^2) sq_nonneg
      (by norm_num) (fun w => if freeQuantile D w ∈ cdfBand D band then 1 else 0) R₂
      (rank_basis_squares D band u) (fun n e hem he => hVpin'.2 n e hem (.of_forall he))
    choose ra hraMask hraSq using hra
    choose rb hrbMask hrbSq using hrb
    let Z₁ (u : Option ℕ) (j : Fin (rankCells u).length) := weightedTerminal μ (a u j) Uc
    let Z₂ (u : Option ℕ) (j : Fin (rankCells u).length) := weightedTerminal ν (b u j) Vc
    have hZ₁m (u) (j) : Measurable (Z₁ u j) := terminal_measurable (ham u j) hUcm
    have hZ₂m (u) (j) : Measurable (Z₂ u j) := terminal_measurable (hbm u j) hVcm
    have hZ₁b (u) (j) (x) : |Z₁ u j x| ≤ b₀*Amax*μ.real univ :=
      terminal_bound (hab u j) hUcb hb₀ x
    have rank_avg_bound (f : ℝ → Ω → ℝ) (hf : ∀ w x, |f w x| ≤ Bmax) (u) (j) (x) :
        |weightedTerminal ν (b u j) f x| ≤ Bmax := by
      calc
        |weightedTerminal ν (b u j) f x| ≤ 1 * Bmax * ν.real univ :=
          terminal_bound (μ := ν) (hbb u j) hf zero_le_one x
        _ ≤ Bmax := by
          rw [one_mul]
          exact mul_le_of_le_one_right hB (freeRanks_mass D)
    have hZ₂b (u) (j) (x) : |Z₂ u j x| ≤ Bmax := rank_avg_bound Vc hVcb u j x
    have hZ₁sq (u) : ∑ j, lpNorm (Z₁ u j) 2 P ^ 2 ≤ (b₀*R₁)^2 :=
      (Finset.sum_le_sum fun j _ => unmasked_cost (hraMask u j)).trans (hraSq u)
    have hZ₂sq (u) : ∑ j, lpNorm (Z₂ u j) 2 P ^ 2 ≤ R₂^2 :=
      (Finset.sum_le_sum fun j _ => unmasked_cost (hrbMask u j)).trans (hrbSq u)
    have hPaid₁m (u) (j) : Measurable (Function.uncurry (fun i x => a u j i * Uc i x)) :=
      ((ham u j).comp measurable_fst).mul hUcm
    have hPaid₂m (u) (j) : Measurable (Function.uncurry (fun w x => b u j w * Vc w x)) :=
      ((hbm u j).comp measurable_fst).mul hVcm
    have hPaid₁b (u) (j) (i) (x) : |a u j i * Uc i x| ≤ b₀*Amax := by
      rw [abs_mul]
      exact mul_le_mul (hab u j i) (hUcb i x) (abs_nonneg _) hb₀
    have hPaid₂b (u) (j) (w) (x) : |b u j w * Vc w x| ≤ Bmax := by
      rw [abs_mul, ← one_mul Bmax]
      exact mul_le_mul (hbb u j w) (hVcb w x) (abs_nonneg _) zero_le_one
    let J := truncationDepth K D.N
    let δ := (2:ℝ)^(-(J:ℝ))
    let L := (4*(J:ℝ)+4) * ((b₀*R₁)*R₂) + δ * (b₀*Amax) * Bmax * μ.real univ
    have hL : ((J:ℝ)+1) * L + b₀*δ*(Amax*Bmax)*μ.real univ ≤ price := by
      have H := combine_budget (z := (J:ℝ)+1) (c := c) (l := logSize D.N)
        (b := b₀) (m := R₁*R₂) (e := Amax*Bmax*μ.real univ)
        (by simp) (truncation_size K hK D.N hN)
        hb₀ (mul_nonneg hR₁ hR₂) (by positivity) (show 0 ≤ δ by dsimp [δ]; positivity)
        (truncation_precision K D.N hN)
      convert H using 1 <;> dsimp [L, price, C] <;> ring
    have finish (A B Q : I → ℝ → Ω → ℝ)
        (hQm : Measurable (fun z : I × (ℝ × Ω) => Q z.1 z.2.1 z.2.2))
        (hQb : ∀ i w x, |Q i w x| ≤ Amax*Bmax)
        (hQoff : ∀ i w, freeQuantile D w ∉ cdfBand D band → ∀ x, Q i w x = 0)
        (hQeq : ∀ᵐ x ∂P, ∀ᵐ i ∂μ, ∀ᵐ w ∂ν, A i w x * B i w x = Q i w x)
        (hdepth : ∀ u ∈ haarDepths J,
          Integrable (rankForm μ ν (depthCoefficient D band u k) Q) P ∧
            lpNorm (rankForm μ ν (depthCoefficient D band u k) Q) 1 P ≤ L) :
        RankProjectionPriceOn μ ν P k A B price := by
      obtain ⟨hi, hn⟩ := truncation_bound D band J μ P k b₀ hb₀ hk.2.1 hkb₀
        hcontrast hsum (hhaar J) Q (Amax*Bmax) L (mul_nonneg hA hB) hQm hQb hQoff hdepth
      refine make_price μ ν P k A B ?_ hi (hn.trans hL)
      filter_upwards [hQeq] with x hx
      rw [rankForm, integral_prod _ (form_integrable_slice hb₀ hk.2.1 hkb₀ hQm hQb x)]
      apply integral_congr_ae
      filter_upwards [hx] with i hi
      apply integral_congr_ae
      filter_upwards [hi] with w hw
      exact (mul_assoc _ _ _).trans (congrArg (k i w * ·) hw)
    have product_bound {y z : ℝ} (hy : |y| ≤ Amax) (hz : |z| ≤ Bmax) :
        |y*z| ≤ Amax*Bmax := by
      rw [abs_mul]
      exact mul_le_mul hy hz (abs_nonneg _) hA
    have slice (u) (j) {Q : I → ℝ → Ω → ℝ}
        (hQm : Measurable (fun z : I × (ℝ × Ω) => Q z.1 z.2.1 z.2.2))
        (hQb : ∀ i w x, |Q i w x| ≤ Amax*Bmax) (x : Ω) :
        Integrable (fun z : I × ℝ => (a u j z.1 * b u j z.2) * Q z.1 z.2 x)
          (μ.prod ν) := by
      refine form_integrable_slice (μ := μ) (ν := ν) (k := fun i w => a u j i * b u j w)
        hb₀ ?_ ?_ hQm hQb x
      · exact ((ham u j).comp measurable_fst).mul ((hbm u j).comp measurable_snd)
      · intro i w
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hbb u j w)).trans (hab u j i)
    have depth_form (u) {Q : I → ℝ → Ω → ℝ}
        (hQm : Measurable (fun z : I × (ℝ × Ω) => Q z.1 z.2.1 z.2.2))
        (hQb : ∀ i w x, |Q i w x| ≤ Amax*Bmax) :
        rankForm μ ν (depthCoefficient D band u k) Q =
          (fun x => ∑ j, rankForm μ ν (fun i w => a u j i * b u j w) Q x) :=
      form_sum μ ν (fun j i w => a u j i * b u j w) Q (fun j => slice u j hQm hQb)
    have hUtr : Measurable (fun z : I × (ℝ × Ω) => Uc z.1 z.2.2) :=
      hUcm.comp (measurable_fst.prodMk measurable_snd.snd)
    have hVtr : Measurable (fun z : I × (ℝ × Ω) => Vc z.2.1 z.2.2) :=
      hVcm.comp measurable_snd
    refine ⟨?_, fun F hF => ⟨?_, ?_⟩⟩
    · let Q (i : I) (w : ℝ) (x : Ω) := Uc i x * Vc w x
      have hQm : Measurable (fun z : I × (ℝ × Ω) => Q z.1 z.2.1 z.2.2) := hUtr.mul hVtr
      have hQb (i w x) : |Q i w x| ≤ Amax*Bmax := product_bound (hUcb i x) (hVcb w x)
      refine finish _ _ Q hQm hQb (fun i w hw x => by simp [Q, hVcoff w hw x]) ?_ ?_
      · filter_upwards [hUae, hVae] with x hu hv
        exact hu.mono fun i hi => hv.mono fun w hw => by
          change U i x * V w x = clipTerminal U Amax i x * clipTerminal V Bmax w x
          rw [hi, hw]
      · intro u _
        have he (j : Fin (rankCells u).length) :
            rankForm μ ν (fun i w => a u j i * b u j w) Q =
              (fun x => Z₁ u j x * Z₂ u j x) := by
          rw [form_forward μ ν (a u j) (b u j) Uc (fun _ => Vc) (slice u j hQm hQb)]
          funext x
          exact integral_mul_const _ _
        simp_rw [depth_form u hQm hQb, he]
        obtain ⟨hi, hn⟩ := fixed_depth (Z₁ u) (Z₂ u) (b₀*R₁) R₂ (mul_nonneg hb₀ hR₁) hR₂
          (fun j => bounded_memLp (hZ₁m u j) (hZ₁b u j) 2)
          (fun j => bounded_memLp (hZ₂m u j) (hZ₂b u j) 2) (hZ₁sq u) (hZ₂sq u)
        refine ⟨hi, hn.trans ?_⟩
        have h₀ : (1:ℝ) ≤ 4*(J:ℝ)+4 := by linarith [Nat.cast_nonneg (α := ℝ) J]
        have h₁ : 0 ≤ δ * (b₀*Amax) * Bmax * μ.real univ := by dsimp [δ]; positivity
        exact (le_mul_of_one_le_left (by positivity) h₀).trans (le_add_of_nonneg_right h₁)
    · intro d hd
      obtain ⟨W₀, hW₀⟩ := departure.1 ℝ Ω ν P F hF Vc Bmax hB hVcm
        (fun w => .of_forall (hVcb w))
      obtain ⟨W, hW, hWoff⟩ : ∃ W : ℝ → Level → Ω → ℝ,
          JointProjectionVersion ν P F Vc Bmax W ∧
          ∀ w, freeQuantile D w ∉ cdfBand D band → ∀ q x, W w q x = 0 := by
        refine ⟨_, band_joint D band hB hVcoff hW₀, fun w hw q x => ?_⟩
        simp [onRankBand, hw]
      have hWm : Measurable (fun z : ℝ × (Level × Ω) => W z.1 z.2.1 z.2.2) := hW.1
      refine ⟨W, clip_joint hVb hW, ?_⟩
      let Q (i : I) (w : ℝ) (x : Ω) := Uc i x * W w (d i) x
      have hmap : Measurable (fun z : I × (ℝ × Ω) => (z.2.1, (d z.1, z.2.2))) :=
        measurable_snd.fst.prodMk ((hd.comp measurable_fst).prodMk measurable_snd.snd)
      have hWtr : Measurable (fun z : I × (ℝ × Ω) => W z.2.1 (d z.1) z.2.2) :=
        Measurable.comp (f := fun z : I × (ℝ × Ω) => (z.2.1, (d z.1, z.2.2)))
          (g := fun z : ℝ × (Level × Ω) => W z.1 z.2.1 z.2.2) hWm hmap
      have hQm : Measurable (fun z : I × (ℝ × Ω) => Q z.1 z.2.1 z.2.2) := by
        change Measurable ((fun z : I × (ℝ × Ω) => Uc z.1 z.2.2) *
          (fun z : I × (ℝ × Ω) => W z.2.1 (d z.1) z.2.2))
        exact hUtr.mul hWtr
      have hQb (i w x) : |Q i w x| ≤ Amax*Bmax :=
        product_bound (hUcb i x) (hW.2.1 w (d i) x)
      refine finish _ _ Q hQm hQb (fun i w hw x => by simp [Q, hWoff w hw (d i) x]) ?_ ?_
      · exact hUae.mono fun x hx => hx.mono fun i hi =>
          .of_forall fun w => by
            change U i x * W w (d i) x = clipTerminal U Amax i x * W w (d i) x
            rw [hi]
      · intro u hu
        let T (j : Fin (rankCells u).length) (q : Level) :=
          weightedTerminal ν (b u j) (fun w => W w q)
        have hTm (j) : Measurable (Function.uncurry (T j)) :=
          terminal_measurable (μ := ν) (U := fun w (z : Level × Ω) => W w z.1 z.2)
            (hbm u j) hWm
        have hTb j q x : |T j q x| ≤ Bmax :=
          rank_avg_bound (fun w => W w q) (fun w => hW.2.1 w q) u j x
        have hT j q : T j q =ᵐ[P] P[Z₂ u j | F q] :=
          forward.2 D band Ω P F Vc W Bmax hVcm (fun w => .of_forall (hVcb w))
            hW u j.val (cell_mem u j) q
        have hcell (j : Fin (rankCells u).length) :
            rankForm μ ν (fun i w => a u j i * b u j w) Q =
              (fun x => ∫ i, (a u j i * Uc i x) * T j (d i) x ∂μ) :=
          form_forward μ ν (a u j) (b u j) Uc (fun i w => W w (d i)) (slice u j hQm hQb)
        have hdepth_eq : rankForm μ ν (depthCoefficient D band u k) Q =
            (fun x => ∑ j, ∫ i, (a u j i * Uc i x) * T j (d i) x ∂μ) := by
          rw [depth_form u hQm hQb]
          funext x
          exact Finset.sum_congr rfl (fun j _ => congrFun (hcell j) x)
        rw [hdepth_eq]
        have H := projected_depth departure μ P F hF (cell_count J hu) d hd
          (fun j i x => a u j i * Uc i x) (Z₂ u) T (ra u) (b₀*R₁) R₂ (b₀*Amax) Bmax
          (mul_nonneg hb₀ hR₁) hR₂ (mul_nonneg hb₀ hA) hB (hPaid₁m u) (hPaid₁b u)
          (hZ₂m u) (hZ₂b u) hTm hTb hT (hraMask u) (hraSq u) (hZ₂sq u)
        exact H
    · intro d hd
      obtain ⟨W, hW⟩ := departure.1 I Ω μ P F hF Uc Amax hA hUcm
        (fun i => .of_forall (hUcb i))
      have hWm : Measurable (fun z : I × (Level × Ω) => W z.1 z.2.1 z.2.2) := hW.1
      refine ⟨W, clip_joint hUb hW, ?_⟩
      let Q (i : I) (w : ℝ) (x : Ω) := W i (d w) x * Vc w x
      have hmap : Measurable (fun z : I × (ℝ × Ω) => (z.1, (d z.2.1, z.2.2))) :=
        measurable_fst.prodMk ((hd.comp measurable_snd.fst).prodMk measurable_snd.snd)
      have hWtr : Measurable (fun z : I × (ℝ × Ω) => W z.1 (d z.2.1) z.2.2) :=
        Measurable.comp (f := fun z : I × (ℝ × Ω) => (z.1, (d z.2.1, z.2.2)))
          (g := fun z : I × (Level × Ω) => W z.1 z.2.1 z.2.2) hWm hmap
      have hQm : Measurable (fun z : I × (ℝ × Ω) => Q z.1 z.2.1 z.2.2) := by
        change Measurable ((fun z : I × (ℝ × Ω) => W z.1 (d z.2.1) z.2.2) *
          (fun z : I × (ℝ × Ω) => Vc z.2.1 z.2.2))
        exact hWtr.mul hVtr
      have hQb (i w x) : |Q i w x| ≤ Amax*Bmax :=
        product_bound (hW.2.1 i (d w) x) (hVcb w x)
      refine finish _ _ Q hQm hQb (fun i w hw x => by simp [Q, hVcoff w hw x]) ?_ ?_
      · exact hVae.mono fun x hx => .of_forall fun i =>
          hx.mono fun w hw => by
            change W i (d w) x * V w x = W i (d w) x * clipTerminal V Bmax w x
            rw [hw]
      · intro u hu
        let T (j : Fin (rankCells u).length) (q : Level) :=
          weightedTerminal μ (a u j) (fun i => W i q)
        have hTm j : Measurable (Function.uncurry (T j)) :=
          terminal_measurable (μ := μ) (U := fun i (z : Level × Ω) => W i z.1 z.2)
            (ham u j) hWm
        have hTb j q x : |T j q x| ≤ b₀*Amax*μ.real univ :=
          terminal_bound (μ := μ) (hab u j) (fun i => hW.2.1 i q) hb₀ x
        have hT j q : T j q =ᵐ[P] P[Z₁ u j | F q] :=
          reverse D I Ω μ P F S k b₀ hk Uc W Amax hUcm (fun i => .of_forall (hUcb i))
            hW u j.val (cell_mem u j) q
        have hcell (j : Fin (rankCells u).length) :
            rankForm μ ν (fun i w => a u j i * b u j w) Q =
              (fun x => ∫ w, (b u j w * Vc w x) * T j (d w) x ∂ν) :=
          form_reverse μ ν (a u j) (b u j) (fun i w => W i (d w)) Vc (slice u j hQm hQb)
        have hdepth_eq : rankForm μ ν (depthCoefficient D band u k) Q =
            (fun x => ∑ j, ∫ w, (b u j w * Vc w x) * T j (d w) x ∂ν) := by
          rw [depth_form u hQm hQb]
          funext x
          exact Finset.sum_congr rfl (fun j _ => congrFun (hcell j) x)
        rw [hdepth_eq]
        obtain ⟨hi, hnorm⟩ := projected_depth departure ν P F hF (cell_count J hu) d hd
          (fun j w x => b u j w * Vc w x) (Z₁ u) T (rb u) R₂ (b₀*R₁) Bmax (b₀*Amax*μ.real univ)
          hR₂ (mul_nonneg hb₀ hR₁) hB (by positivity) (hPaid₂m u) (hPaid₂b u)
          (hZ₁m u) (hZ₁b u) hTm hTb hT (hrbMask u) (hrbSq u) (hZ₁sq u)
        refine ⟨hi, hnorm.trans ?_⟩
        calc
          _ ≤ (4*(J:ℝ)+4) * (R₂*(b₀*R₁)) + δ * Bmax * (b₀*Amax*μ.real univ) :=
            add_le_add (le_refl _) (mul_le_of_le_one_right
              (by dsimp [δ]; positivity) (freeRanks_mass D))
          _ = L := by dsimp [L]; ring

end SKUpper

namespace SKUpper.W.K_II_12_4V2_28c00742e57f

public theorem main : SKUpper.RankCoefficientExpansionJointDepthBoundV2Statement :=
  SKUpper.rankCoefficientExpansionJointDepthBoundV2_of_deps

end SKUpper.W.K_II_12_4V2_28c00742e57f
