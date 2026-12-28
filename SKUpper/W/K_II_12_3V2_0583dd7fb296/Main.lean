module

public import SKUpper.Statements.II.RankCoefficientExpansionV2
public import SKUpper.Statements.II.PortablePremises

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Classical

namespace SKUpper

universe uEnergy wEnergy

private theorem condExp_map_measurableEquiv
    {Ω Ω' : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Ω']
    (e : Ω ≃ᵐ Ω') (P : Measure Ω) [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hY : Integrable Y P) (G : MeasurableSpace Ω) (hG : G ≤ m) :
    letI : MeasurableSpace Ω := m
    P[Y | G] ∘ e.symm =ᵐ[P.map e] (P.map e)[Y ∘ e.symm | G.comap e.symm] := by
  let _ambient : MeasurableSpace Ω := m
  have hG' : G.comap e.symm ≤ m' :=
    (MeasurableSpace.comap_mono hG).trans e.symm.measurable.comap_le
  have hcomp (f : Ω → ℝ) : (f ∘ e.symm) ∘ e = f := by
    funext x
    simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  have hYi : Integrable (Y ∘ e.symm) (P.map e) := by
    apply (integrable_map_equiv e (Y ∘ e.symm)).2
    rwa [hcomp]
  have hPi : Integrable (P[Y | G] ∘ e.symm) (P.map e) := by
    apply (integrable_map_equiv e (P[Y | G] ∘ e.symm)).2
    rw [hcomp]
    exact integrable_condExp
  have hgm : StronglyMeasurable[G.comap e.symm] (P[Y | G] ∘ e.symm) :=
    stronglyMeasurable_condExp.comp_measurable (Measurable.of_comap_le le_rfl)
  refine ae_eq_condExp_of_forall_setIntegral_eq hG' hYi (fun _ _ _ => hPi.integrableOn) ?_
    hgm.aestronglyMeasurable
  intro S hS _
  obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  rw [setIntegral_map_equiv, setIntegral_map_equiv]
  have hpre : e ⁻¹' (e.symm ⁻¹' T) = T := by ext x; simp
  simpa only [hpre, Function.comp_apply, MeasurableEquiv.symm_apply_apply] using
    setIntegral_condExp hG hY hT

private theorem scalarEnergy_of_portable
    (energy : PortableIIConditionalEnergyIncrementStatement.{uEnergy,wEnergy})
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G F : MeasurableSpace Ω) (hGF : G ≤ F) (hF : F ≤ m)
    {Y : Ω → ℝ} (hY : letI : MeasurableSpace Ω := m; MemLp Y 2 P) :
    letI : MeasurableSpace Ω := m
    (∫ x, ‖P[Y | F] x - P[Y | G] x‖ ^ 2 ∂P) =
      (∫ x, ‖P[Y | F] x‖ ^ 2 ∂P) - (∫ x, ‖P[Y | G] x‖ ^ 2 ∂P) := by
  let _ambient : MeasurableSpace Ω := m
  let e : Ω ≃ᵐ ULift.{uEnergy} Ω := MeasurableEquiv.ulift.symm
  let Q := P.map e
  let H := EuclideanSpace ℝ (ULift.{wEnergy} (Fin 1))
  let v : H := EuclideanSpace.single (ULift.up (0 : Fin 1)) 1
  let j : ℝ →L[ℝ] H := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hv : ‖v‖ = 1 := by
    change ‖(PiLp.single 2 (ULift.up (0 : Fin 1)) (1 : ℝ) : H)‖ = 1
    rw [PiLp.norm_single, norm_one]
  have hj (r : ℝ) : ‖j r‖ = ‖r‖ := by
    change ‖r • v‖ = ‖r‖
    rw [norm_smul, hv, mul_one]
  have hQ : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (P.map e))
  let Z := Y ∘ e.symm
  have hZ : MemLp Z 2 Q := by
    apply e.memLp_map_measure_iff.2
    have hZe : Z ∘ e = Y := by funext x; simp [Z]
    rwa [hZe]
  have hZlift : MemLp (j ∘ Z) 2 Q := hZ.continuousLinearMap_comp j
  have hCe (A : MeasurableSpace Ω) (hA : A ≤ m) :
      letI : MeasurableSpace Ω := m
      (fun x => j (P[Y | A] (e.symm x))) =ᵐ[Q] Q[j ∘ Z | A.comap e.symm] := by
    let _ambient : MeasurableSpace Ω := m
    have hmap := condExp_map_measurableEquiv e P (hY.integrable (by norm_num)) A hA
    have hjmap : (fun x => j (P[Y | A] (e.symm x))) =ᵐ[Q] j ∘ Q[Z | A.comap e.symm] := by
      filter_upwards [hmap] with x hx
      exact congrArg j hx
    exact hjmap.trans
      (j.comp_condExp_comm (m := A.comap e.symm) (hZ.integrable (by norm_num)))
  have hAtom (A : MeasurableSpace Ω) (hA : A ≤ m) :
      letI : MeasurableSpace Ω := m
      (∫ x, ‖Q[j ∘ Z | A.comap e.symm] x‖ ^ 2 ∂Q) = ∫ x, ‖P[Y | A] x‖ ^ 2 ∂P := by
    let _ambient : MeasurableSpace Ω := m
    calc
      _ = ∫ x, ‖P[Y | A] (e.symm x)‖ ^ 2 ∂Q := by
        apply integral_congr_ae
        filter_upwards [hCe A hA] with x hx
        rw [← hx, hj]
      _ = _ := by
        change (∫ x, ‖P[Y | A] (e.symm x)‖ ^ 2 ∂P.map e) = _
        rw [integral_map_equiv]
        simp only [MeasurableEquiv.symm_apply_apply]
  have hGap : (∫ x,
      ‖Q[j ∘ Z | F.comap e.symm] x - Q[j ∘ Z | G.comap e.symm] x‖ ^ 2 ∂Q) =
        ∫ x, ‖P[Y | F] x - P[Y | G] x‖ ^ 2 ∂P := by
    calc
      _ = ∫ x, ‖P[Y | F] (e.symm x) - P[Y | G] (e.symm x)‖ ^ 2 ∂Q := by
        apply integral_congr_ae
        filter_upwards [hCe F hF, hCe G (hGF.trans hF)] with x hxF hxG
        rw [← hxF, ← hxG, ← map_sub, hj]
      _ = _ := by
        change (∫ x, ‖P[Y | F] (e.symm x) - P[Y | G] (e.symm x)‖ ^ 2 ∂P.map e) = _
        rw [integral_map_equiv]
        simp only [MeasurableEquiv.symm_apply_apply]
  have h := energy Q (G.comap e.symm) (F.comap e.symm) (j ∘ Z)
    (MeasurableSpace.comap_mono hGF)
    ((MeasurableSpace.comap_mono hF).trans e.symm.measurable.comap_le) hZlift
  rw [hGap, hAtom F hF, hAtom G (hGF.trans hF)] at h
  exact h

private theorem norm_two_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    lpNorm f 2 P ^ 2 = ∫ x, f x ^ 2 ∂P := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← one_div, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (f x))

private theorem projectionEnergyStep
    (energy : PortableIIConditionalEnergyIncrementStatement.{uEnergy,wEnergy})
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Level m) {Y : Ω → ℝ} (hY : MemLp Y 2 P) {a b : Level} (hab : a ≤ b) :
    lpNorm (P[Y | F b] - P[Y | F a]) 2 P ^ 2 =
      lpNorm (P[Y | F b]) 2 P ^ 2 - lpNorm (P[Y | F a]) 2 P ^ 2 := by
  have ha : MemLp (P[Y | F a]) 2 P := hY.condExp one_le_two
  have hb : MemLp (P[Y | F b]) 2 P := hY.condExp one_le_two
  rw [norm_two_sq_eq_integral (hb.sub ha).aestronglyMeasurable,
    norm_two_sq_eq_integral hb.aestronglyMeasurable,
    norm_two_sq_eq_integral ha.aestronglyMeasurable]
  simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
    scalarEnergy_of_portable energy P (F a) (F b) (F.mono hab) (F.le b) hY

private theorem sumMap_mono {α : Type*} {L : List α} {f g : α → ℝ}
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem sumMap_sublist {α : Type*} {L L' : List α} (hsub : L.Sublist L')
    (f : α → ℝ) (hn : ∀ a, 0 ≤ f a) : (L.map f).sum ≤ (L'.map f).sum := by
  induction hsub with
  | slnil => simp
  | cons a _ ih => simpa only [List.map_cons, List.sum_cons] using ih.trans (le_add_of_nonneg_left (hn a))
  | cons_cons a _ ih => simpa only [List.map_cons, List.sum_cons] using add_le_add le_rfl ih

private theorem sumMap_flatMap {α β : Type*} (L : List α) (K : α → List β) (f : β → ℝ) :
    ((L.flatMap K).map f).sum = (L.map fun a => ((K a).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

private theorem prefixSquares_oneCell
    (energy : PortableIIConditionalEnergyIncrementStatement.{uEnergy,wEnergy})
    {I Ω : Type} [m : MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (F : Filtration Level m) (B : ChronologyChoice I)
    (u : Option ℕ) (h j : ℕ) (Y : Ω → ℝ) (hY : MemLp Y 2 (P : Measure Ω)) :
    ((B.completeBlocks u h j).map (fun b =>
      lpNorm (prefixChronologyIncrement (P : Measure Ω) F B u h j b Y) 2 (P : Measure Ω) ^ 2)).sum
      ≤ lpNorm Y 2 (P : Measure Ω) ^ 2 := by
  let Q := (P : Measure Ω)
  let projection (a : ℕ) := Q[Y | F (B.level u h a)]
  let e (a : ℕ) := lpNorm (prefixValueV2 projection a) 2 Q ^ 2
  let start (b : ℕ) := b * 2 ^ (j + 1)
  let stop (b : ℕ) := start b + 2 ^ j
  have hstep (a b : ℕ) (hab : a ≤ b) :
      lpNorm (prefixValueV2 projection b - prefixValueV2 projection a) 2 Q ^ 2 = e b - e a := by
    cases a with
    | zero => simp [e, prefixValueV2]
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        exact projectionEnergyStep energy Q F hY (B.levelMono u h (Nat.le_of_succ_le_succ hab))
  have he : Monotone e := by
    intro a b hab
    apply sub_nonneg.mp
    rw [← hstep a b hab]
    positivity
  have he_bound (a : ℕ) : e a ≤ lpNorm Y 2 Q ^ 2 := by
    cases a with
    | zero => simp [e, prefixValueV2]
    | succ a => exact pow_le_pow_left₀ lpNorm_nonneg (hY.lpNorm_condExp_le_lpNorm one_le_two) 2
  have hspace (b : ℕ) : stop b ≤ start (b + 1) := by
    dsimp [stop, start]
    rw [Nat.add_mul, one_mul]
    apply Nat.add_le_add_left
    rw [pow_succ]
    omega
  have hsum (n : ℕ) :
      (∑ b ∈ Finset.range n, (e (stop b) - e (start b))) ≤ e (start n) := by
    induction n with
    | zero => simp [start, e, prefixValueV2]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [he (hspace n)]
  let N := (B.prefixLengthsV2.count u h j)
  let inc b := lpNorm (prefixChronologyIncrement Q F B u h j b Y) 2 Q ^ 2
  change ((B.completeBlocks u h j).map inc).sum ≤ lpNorm Y 2 Q ^ 2
  calc
    _ ≤ ((List.range N).map inc).sum := by
      unfold ChronologyChoice.completeBlocks
      exact sumMap_sublist List.filter_sublist inc (fun b => sq_nonneg _)
    _ = ∑ b ∈ Finset.range N, (e (stop b) - e (start b)) := by
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      apply Finset.sum_congr rfl
      intro b _
      have hInc : prefixChronologyIncrement Q F B u h j b Y =
          prefixValueV2 projection (stop b) - prefixValueV2 projection (start b) := by
        funext x
        have heval (a : ℕ) : prefixValueV2 projection a x =
            prefixValueV2 (fun l => projection l x) a := by cases a <;> rfl
        change prefixValueIncrement (fun l => projection l x) j b =
          prefixValueV2 projection (stop b) x - prefixValueV2 projection (start b) x
        simp only [prefixValueIncrement_eq, chronologyIncrementV2, stop, start, heval]
      exact (congrArg (fun f => lpNorm f 2 Q ^ 2) hInc).trans
        (hstep (start b) (stop b) (Nat.le_add_right _ _))
    _ ≤ _ := (hsum N).trans (he_bound (start N))

private theorem prefixSquares_allCells
    (energy : PortableIIConditionalEnergyIncrementStatement.{uEnergy,wEnergy})
    {I Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Level m)
    (B : ChronologyChoice I) (u : Option ℕ) (j : ℕ) (ε : ℝ)
    (Z : Option ℕ → ℕ → Ω → ℝ) (hchron : PrefixChronologyContract P F B ε Z) :
    (((rankCells u).flatMap (fun h => (B.completeBlocks u h j).map (h, ·))).map (fun hb =>
      lpNorm (prefixChronologyIncrement (P : Measure Ω) F B u hb.1 j hb.2 (Z u hb.1))
        2 (P : Measure Ω) ^ 2)).sum ≤
      ((rankCells u).map (fun h => lpNorm (Z u h) 2 (P : Measure Ω) ^ 2)).sum := by
  simp only [sumMap_flatMap, List.map_map]
  apply sumMap_mono
  intro h hh
  obtain ⟨hi, ⟨C, hC⟩, _⟩ := hchron.2.2.2 u h hh
  have hY := MemLp.of_bound (p := 2) hi.aestronglyMeasurable C
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)
  exact prefixSquares_oneCell energy P F B u h j (Z u h) hY

private theorem weightedPinBound_scaled_fin
    {I Ω : Type} [MeasurableSpace I] [MeasurableSpace Ω]
    {μ : Measure I} {P : Measure Ω} {U : I → Ω → ℝ} {R C : ℝ}
    (hpin : WeightedPinBound μ P U R) (hC : 0 ≤ C) {n : ℕ}
    (a : Fin n → I → ℝ) (ha : ∀ j, Measurable (a j))
    (hbudget : ∀ᵐ i ∂μ, ∑ j, |a j i| ≤ C) :
    (∑ j, lpNorm (fun x => ∫ i, a j i * U i x ∂μ) 2 P ^ 2) ≤ (C * R) ^ 2 := by
  by_cases hz : C = 0
  · have ha0 (j : Fin n) : ∀ᵐ i ∂μ, a j i = 0 := by
      filter_upwards [hbudget] with i hi
      have hle := (Finset.single_le_sum (f := fun k : Fin n => |a k i|)
        (fun k _ => abs_nonneg (a k i)) (Finset.mem_univ j)).trans hi
      exact abs_eq_zero.mp (le_antisymm (hz ▸ hle) (abs_nonneg _))
    have hInt (j : Fin n) (x : Ω) : (∫ i, a j i * U i x ∂μ) = 0 := by
      rw [← integral_zero (α := I) (μ := μ) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [ha0 j] with i hi
      simp [hi]
    simp [hInt, hz]
  · let b := fun j i => C⁻¹ * a j i
    have hb (j : Fin n) : Measurable (b j) := (ha j).const_mul _
    have hb_budget : ∀ᵐ i ∂μ, ∑ j, |b j i| ≤ 1 := by
      filter_upwards [hbudget] with i hi
      simp only [b, abs_mul, abs_of_nonneg (inv_nonneg.mpr hC), ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hC)).trans_eq (inv_mul_cancel₀ hz)
    have hBound := hpin.2 n b hb hb_budget
    have hscale (j : Fin n) : (fun x => ∫ i, a j i * U i x ∂μ) =
        C • (fun x => ∫ i, b j i * U i x ∂μ) := by
      funext x
      change _ = C * _
      rw [← integral_const_mul]
      apply integral_congr_ae (Eventually.of_forall fun i => ?_)
      simp only [b, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    calc
      _ = ∑ j, C ^ 2 * lpNorm (fun x => ∫ i, b j i * U i x ∂μ) 2 P ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hscale j, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hC, mul_pow]
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_pow]
        exact mul_le_mul_of_nonneg_left hBound (sq_nonneg _)

private theorem sumMap_get {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).sum = ∑ j : Fin L.length, f L[j] := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map L f).symm

private theorem weightedPinBound_scaled_list
    {I Ω : Type} [MeasurableSpace I] [MeasurableSpace Ω]
    {μ : Measure I} {P : Measure Ω} {U : I → Ω → ℝ} {R C : ℝ}
    (hpin : WeightedPinBound μ P U R) (hC : 0 ≤ C) {α : Type} (L : List α)
    (a : α → I → ℝ) (ha : ∀ j ∈ L, Measurable (a j))
    (hbudget : ∀ᵐ i ∂μ, (L.map fun j => |a j i|).sum ≤ C) :
    (L.map fun j => lpNorm (fun x => ∫ i, a j i * U i x ∂μ) 2 P ^ 2).sum ≤ (C * R) ^ 2 := by
  have hbudget' : ∀ᵐ i ∂μ, ∑ j : Fin L.length, |a L[j] i| ≤ C := by
    filter_upwards [hbudget] with i hi
    exact sumMap_get L (fun j => |a j i|) ▸ hi
  rw [sumMap_get]
  exact weightedPinBound_scaled_fin hpin hC (fun j : Fin L.length => a L[j])
    (fun j => ha _ (List.getElem_mem j.isLt)) hbudget'

private theorem rankPinBound_list
    {Ω : Type} [MeasurableSpace Ω] {D : Trial} {band : ℕ} {P : Measure Ω}
    {V : ℝ → Ω → ℝ} {R : ℝ} (hpin : RankPinBound D band P V R)
    {α : Type} (L : List α) (a : α → ℝ → ℝ) (ha : ∀ j ∈ L, Measurable (a j))
    (hbudget : ∀ᵐ w ∂freeRanks D.s,
      (L.map fun j => (a j w)^2).sum ≤ if freeQuantile D w ∈ cdfBand D band then 1 else 0) :
    (L.map fun j => lpNorm (fun x => ∫ w, a j w * V w x ∂freeRanks D.s) 2 P ^ 2).sum ≤ R ^ 2 := by
  have hbudget' : ∀ᵐ w ∂freeRanks D.s, ∑ j : Fin L.length, (a L[j] w)^2 ≤
      if freeQuantile D w ∈ cdfBand D band then 1 else 0 := by
    filter_upwards [hbudget] with w hw
    exact sumMap_get L (fun j => (a j w)^2) ▸ hw
  rw [sumMap_get]
  exact hpin.2 L.length (fun j : Fin L.length => a L[j])
    (fun j => ha _ (List.getElem_mem j.isLt)) hbudget'

private theorem rankSquare_band_measurable (D : Trial) (band : ℕ) :
    MeasurableSet (cdfBand D band) := by
  have hc : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_monotone D.profile.val).measurable.comp measurable_subtype_coe
  exact (MeasurableSet.const _).inter ((measurableSet_le measurable_const hc).inter
    ((measurableSet_lt hc measurable_const).union
      ((MeasurableSet.const _).inter (measurableSet_eq_fun hc measurable_const))))

private theorem rankSquare_basis_measurable (D : Trial) (band : ℕ) (u : Option ℕ) (h : ℕ) :
    Measurable (rankBasis D band u h) := by
  have hq : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hband := (rankSquare_band_measurable D band).preimage hq
  cases u with
  | none =>
    exact Measurable.ite hband.compl measurable_const
      (Measurable.ite measurableSet_Ioo measurable_const measurable_const)
  | some d =>
    exact Measurable.ite hband.compl measurable_const
      (Measurable.ite measurableSet_Ioo measurable_const
        (Measurable.ite measurableSet_Ioo measurable_const measurable_const))

private theorem rankSquare_basis_abs_le (D : Trial) (band : ℕ) (u : Option ℕ)
    (h : ℕ) (w : ℝ) : |rankBasis D band u h w| ≤ 1 := by
  cases u <;> simp only [rankBasis] <;> split_ifs <;> norm_num

private theorem rankSquare_basis_parent
    {D : Trial} {band d h : ℕ} {w : ℝ} (hnz : rankBasis D band (some d) h w ≠ 0) :
    let len := (1 - D.s) / (2 : ℝ)^d
    w ∈ Ioo ((h : ℝ) * len) ((h : ℝ) * len + len) := by
  let len := (1 - D.s) / (2 : ℝ)^d
  have hlen : 0 < len := div_pos (by linarith [D.floorRange.2]) (by positivity)
  have hBand : freeQuantile D w ∈ cdfBand D band := by
    by_contra hm
    exact hnz (by simp [rankBasis, hm])
  change w ∈ Ioo ((h : ℝ) * len) ((h : ℝ) * len + len)
  simp only [rankBasis, hBand, not_true_eq_false, ite_false] at hnz
  change (if w ∈ Ioo ((h : ℝ) * len) ((h : ℝ) * len + len/2) then 1
    else if w ∈ Ioo ((h : ℝ) * len + len/2) ((h : ℝ) * len + len) then -1 else 0) ≠ 0 at hnz
  split at hnz
  · rename_i hw
    exact ⟨hw.1, by linarith [hw.2]⟩
  split at hnz
  · rename_i hw
    exact ⟨by linarith [hw.1], hw.2⟩
  exact False.elim (hnz rfl)

private theorem rankSquare_parent_unique {D : Trial} {band : ℕ} {u : Option ℕ} {h h' : ℕ}
    {w : ℝ} (hh : h ∈ rankCells u) (hh' : h' ∈ rankCells u)
    (ha : rankBasis D band u h w ≠ 0) (ha' : rankBasis D band u h' w ≠ 0) :
    h = h' := by
  cases u with
  | none =>
    have h0 : h = 0 := by simpa [rankCells] using hh
    have h0' : h' = 0 := by simpa [rankCells] using hh'
    exact h0.trans h0'.symm
  | some d =>
    let len := (1 - D.s) / (2 : ℝ)^d
    have hlen : 0 < len := div_pos (by linarith [D.floorRange.2]) (by positivity)
    have hpa : w ∈ Ioo ((h : ℝ)*len) ((h : ℝ)*len + len) := rankSquare_basis_parent ha
    have hpa' : w ∈ Ioo ((h' : ℝ)*len) ((h' : ℝ)*len + len) := rankSquare_basis_parent ha'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hcast : (h : ℝ) + 1 ≤ (h' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hmul := mul_le_mul_of_nonneg_right hcast hlen.le
      linarith only [hpa.2, hpa'.1, hmul]
    · have hcast : (h' : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hmul := mul_le_mul_of_nonneg_right hcast hlen.le
      linarith only [hpa.1, hpa'.2, hmul]

private theorem rankCells_nodup (u : Option ℕ) : (rankCells u).Nodup := by
  cases u <;> simp [rankCells, List.nodup_range]

private theorem completeBlocks_nodup {I : Type} (B : ChronologyChoice I)
    (u : Option ℕ) (h j : ℕ) : (B.completeBlocks u h j).Nodup := by
  exact List.nodup_range.filter _

private theorem completeBlockPairs_nodup {I : Type} (B : ChronologyChoice I) (u : Option ℕ) (j : ℕ) :
    ((rankCells u).flatMap (fun h => (B.completeBlocks u h j).map (h, ·))).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun h _ => (completeBlocks_nodup B u h j).map (fun _ _ he => congrArg Prod.snd he), ?_⟩
  apply (rankCells_nodup u).imp
  intro h h' hne x hx hx'
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b', _, he⟩ := List.mem_map.mp hx'
  exact hne (congrArg Prod.fst he).symm

private theorem completeBlockPairs_cell {I : Type} {B : ChronologyChoice I} {u : Option ℕ}
    {j : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ (rankCells u).flatMap (fun h => (B.completeBlocks u h j).map (h, ·))) :
    p.1 ∈ rankCells u := by
  obtain ⟨h, hh, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
  exact hh

private theorem sum_supported {α : Type} [DecidableEq α]
    (L : List α) (hL : L.Nodup) (a : α → ℝ) (f : ℝ → ℝ) (h0 : f 0 = 0) (C : ℝ) (hC : 0 ≤ C)
    (hOne : ∀ p ∈ L, ∀ p' ∈ L, a p ≠ 0 → a p' ≠ 0 → p = p')
    (hBound : ∀ p ∈ L, a p ≠ 0 → f (a p) ≤ C) :
    (L.map fun p => f (a p)).sum ≤ C := by
  classical
  rw [← List.sum_toFinset _ hL]
  by_cases h : ∃ p ∈ L.toFinset, a p ≠ 0
  · obtain ⟨p, hp, hNonzero⟩ := h
    rw [Finset.sum_eq_single_of_mem p hp]
    · exact hBound p (List.mem_toFinset.mp hp) hNonzero
    · intro p' hp' hne
      by_cases he : a p' = 0
      · rw [he, h0]
      exact False.elim (hne (hOne p' (List.mem_toFinset.mp hp') p (List.mem_toFinset.mp hp) he hNonzero))
  · suffices (∑ p ∈ L.toFinset, f (a p)) = 0 by rw [this]; exact hC
    apply Finset.sum_eq_zero
    intro p hp
    have he : a p = 0 := by by_contra he; exact h ⟨p, hp, he⟩
    rw [he, h0]

private theorem rankBasis_support_band {D : Trial} {band : ℕ} {u : Option ℕ} {h : ℕ} {w : ℝ}
    (hnz : rankBasis D band u h w ≠ 0) : freeQuantile D w ∈ cdfBand D band := by
  by_contra h
  exact hnz (by simp [rankBasis, h])

theorem W.K_II_12_3V2_0583dd7fb296.main.{u,w} :
    RankCoefficientExpansionForwardHaarPartitionStatement →
    PortableIIConditionalEnergyIncrementStatement.{u,w} →
    RankCoefficientExpansionChronologySquaresV2Statement := by
  classical
  intro forward energy D band I Ω _ _ μ _ P F S k b₀ U V R₁ R₂ ε hcoeff hU hV B u j
  let Q := (P : Measure Ω)
  let C := B.prefixLengthsV2
  let basis := rankBasis D band u
  let contrast := rankContrast D.s k u
  let blocks := (rankCells u).flatMap (fun h => (B.completeBlocks u h j).map (h, ·))
  have hhaar := forward.1 D band I S k b₀ hcoeff
  have hb₀ : 0 ≤ b₀ := by
    obtain ⟨S₀, V₀, hS₀, hV₀, hbound, _⟩ := hcoeff.2.2.2
    exact (add_nonneg hS₀ hV₀).trans hbound
  have hUbase : ((rankCells u).map fun h => lpNorm (fun x => ∫ i, contrast h i * U i x ∂μ)
      2 Q ^ 2).sum ≤ (b₀ * R₁) ^ 2 :=
    weightedPinBound_scaled_list hU hb₀ (rankCells u) contrast (hhaar.1 u)
      (Eventually.of_forall (hhaar.2.1 u))
  have hVbase : ((rankCells u).map fun h => lpNorm (forwardRankTerminal D band u h V)
      2 Q ^ 2).sum ≤ R₂ ^ 2 := by
    apply rankPinBound_list hV (rankCells u) basis (fun h _ => rankSquare_basis_measurable D band u h)
    refine Eventually.of_forall fun w => ?_
    apply sum_supported (rankCells u) (rankCells_nodup u) (fun h => basis h w)
      (· ^ (2 : ℕ)) (by simp)
    · split_ifs <;> norm_num
    · intro h hh h' hh' hn hn'
      exact rankSquare_parent_unique hh hh' hn hn'
    · intro h _ hn
      simp only [rankBasis_support_band (show rankBasis D band u h w ≠ 0 from hn), ite_true]
      exact (sq_le_one_iff_abs_le_one _).mpr (rankSquare_basis_abs_le D band u h w)
  let extMask (hb : ℕ × ℕ) (i : I) :=
    if C.exterior u hb.1 j i = some hb.2 then contrast hb.1 i else 0
  have extSelected {hb : ℕ × ℕ} {i : I} (hne : extMask hb i ≠ 0) :
      C.exterior u hb.1 j i = some hb.2 := by
    by_contra h
    exact hne (by simp [extMask, h])
  have hExtBudget (i : I) : (blocks.map fun hb => |extMask hb i|).sum ≤ b₀ := by
    rw [show blocks = (rankCells u).flatMap (fun h => (B.completeBlocks u h j).map (h, ·)) from rfl,
      sumMap_flatMap]
    simp only [List.map_map]
    refine (sumMap_mono (g := fun h => |contrast h i|) fun h _ => ?_).trans (hhaar.2.1 u i)
    apply sum_supported (B.completeBlocks u h j) (completeBlocks_nodup B u h j)
      (fun b => extMask (h,b) i) abs abs_zero (|contrast h i|) (abs_nonneg _)
    · intro b _ b' _ hb hb'
      exact Option.some.inj ((extSelected hb).symm.trans (extSelected hb'))
    · intro b _ hb
      simp [extMask, extSelected hb]
  let rankMask (hb : ℕ × ℕ) (w : ℝ) :=
    if C.rank u hb.1 j w = some hb.2 then basis hb.1 w else 0
  have rankSelected {hb : ℕ × ℕ} {w : ℝ} (hne : rankMask hb w ≠ 0) :
      C.rank u hb.1 j w = some hb.2 ∧ basis hb.1 w ≠ 0 := by
    by_cases h : C.rank u hb.1 j w = some hb.2
    · exact ⟨h, by simpa only [rankMask, h, ite_true] using hne⟩
    · exact False.elim (hne (by simp [rankMask, h]))
  have hRankBudget (w : ℝ) : (blocks.map fun hb => (rankMask hb w)^2).sum ≤
      if freeQuantile D w ∈ cdfBand D band then 1 else 0 := by
    apply sum_supported blocks (completeBlockPairs_nodup B u j) (fun hb => rankMask hb w)
      (· ^ (2 : ℕ)) (by simp)
    · split_ifs <;> norm_num
    · intro hb hhb hb' hhb' hn hn'
      obtain ⟨hsel, hbasis⟩ := rankSelected hn
      obtain ⟨hsel', hbasis'⟩ := rankSelected hn'
      have hfirst := rankSquare_parent_unique (completeBlockPairs_cell hhb)
        (completeBlockPairs_cell hhb') hbasis hbasis'
      exact Prod.ext hfirst (Option.some.inj (hsel.symm.trans (by simpa [hfirst] using hsel')))
    · intro hb _ hn
      obtain ⟨hs, hbasis⟩ := rankSelected hn
      simp only [rankBasis_support_band (show rankBasis D band u hb.1 w ≠ 0 from hbasis), ite_true]
      simpa only [rankMask, hs, ite_true] using (sq_le_one_iff_abs_le_one _).mpr
        (rankSquare_basis_abs_le D band u hb.1 w)
  refine ⟨?_, ?_⟩
  · intro hmask hchron
    exact ⟨(prefixSquares_allCells energy P F B u j ε
      (fun d h => forwardRankTerminal D band d h V) hchron).trans hVbase,
      weightedPinBound_scaled_list hU hb₀ blocks extMask
        (fun hb hhb => Measurable.ite (hmask hb hhb) (hhaar.1 u hb.1 (completeBlockPairs_cell hhb))
          measurable_const)
        (Eventually.of_forall hExtBudget)⟩
  · intro hmask hchron
    exact ⟨(prefixSquares_allCells energy P F B u j ε
      (fun d h x => ∫ i, rankContrast D.s k d h i * U i x ∂μ) hchron).trans hUbase,
      rankPinBound_list hV blocks rankMask
        (fun hb hhb => Measurable.ite (hmask hb hhb) (rankSquare_basis_measurable D band u hb.1)
          measurable_const)
        (Eventually.of_forall hRankBudget)⟩

end SKUpper
