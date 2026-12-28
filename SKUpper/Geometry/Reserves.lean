module
public import SKUpper.Geometry.ReserveMesh

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal Classical

namespace SKUpper

theorem freeMeasure_finite_reserve (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s

theorem freeMeasure_real_univ_reserve (D : Trial) : (freeMeasure D).real univ = 1-D.s := by
  rw [Measure.real, freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ,
    ENNReal.toReal_ofReal]
  linarith [D.floorRange.2]

theorem freeQuantile_eq_restrictedQuantile (D : Trial) {w : ℝ}
    (hw : w ∈ Ioo 0 (1-D.s)) :
    freeQuantile D w = SKPortable.restrictedQuantile (freeMeasure D) w := by
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have heq := QuantitativeFollowup.parisiFreeQuantile_printed_inf
    D.profile.val D.s w hs D.profile.property hw
  change (freeQuantile D w : ℝ) = _ at heq
  change freeQuantile D w = projIcc 0 1 _ _
  have hmem := (freeQuantile D w).property
  exact (projIcc_of_mem zero_le_one hmem).symm.trans (congrArg (projIcc 0 1 zero_le_one) heq)

theorem originalFreeRankSlice (D : Trial) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1-D.s) :
    SKPortable.rankSlice (freeMeasure D) a b =
      (volume.restrict (Ioo a b)).map (freeQuantile D) := by
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo a b)
    measurableSet_Ioo] with w hw
  exact (freeQuantile_eq_restrictedQuantile D ⟨ha.trans_lt hw.1, hw.2.trans_le hb⟩).symm

structure MiddleReserveRanks (D : Trial) (A : Set Level) where
  lo : ℝ
  hi : ℝ
  lo_nonneg : 0 ≤ lo
  lo_lt_hi : lo < hi
  hi_le : hi ≤ 1-D.s
  mass : hi - lo = ((freeMeasure D).restrict A).real univ
  original :
    (freeRanks D.s).restrict (freeQuantile D ⁻¹' A) = volume.restrict (Ioo lo hi)

def middleReserveRanks (ranks : SKPortable.IntervalRestrictionRanksStatement)
    (D : Trial) (A : Set Level) (hA : MeasurableSet A) (hI : OrdConnected A)
    (hpos : 0 < ((freeMeasure D).restrict A).real univ) : MiddleReserveRanks D A := by
  letI := freeMeasure_finite_reserve D
  have ex := ranks (freeMeasure D) A (measure_lt_top _ _) hA hI hpos
  let a := Classical.choose ex
  let b := Classical.choose (Classical.choose_spec ex)
  obtain ⟨ha, hab, hb, hlen, hres⟩ := Classical.choose_spec (Classical.choose_spec ex)
  change b ≤ (freeMeasure D).real univ at hb
  have hb' := hb.trans (freeMeasure_real_univ_reserve D).le
  change (volume.restrict (Ioo 0 ((freeMeasure D).real univ))).restrict
    (SKPortable.restrictedQuantile (freeMeasure D) ⁻¹' A) = volume.restrict (Ioo a b) at hres
  have hres' : (freeRanks D.s).restrict (SKPortable.restrictedQuantile (freeMeasure D) ⁻¹' A) =
      volume.restrict (Ioo a b) := by
    unfold freeRanks
    rw [← freeMeasure_real_univ_reserve D]
    exact hres
  have hsame : (freeQuantile D ⁻¹' A) =ᵐ[freeRanks D.s]
      (SKPortable.restrictedQuantile (freeMeasure D) ⁻¹' A) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 (1-D.s))
      measurableSet_Ioo] with w hw
    exact congrArg (· ∈ A) (freeQuantile_eq_restrictedQuantile D hw)
  exact ⟨a, b, ha, hab, hb', hlen, (Measure.restrict_congr_set hsame).trans hres'⟩

theorem middleReserveRanks_slice (slices : SKPortable.IntervalRestrictionSliceStatement)
    (D : Trial) (A : Set Level) (hA : MeasurableSet A) (R : MiddleReserveRanks D A)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ R.hi-R.lo) :
    rankSlice ((freeMeasure D).restrict A) a b =
      (volume.restrict (Ioo (R.lo+a) (R.lo+b))).map (freeQuantile D) := by
  let := freeMeasure_finite_reserve D
  have hsame : (SKPortable.restrictedQuantile (freeMeasure D) ⁻¹' A)
      =ᵐ[freeRanks D.s] (freeQuantile D ⁻¹' A) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 (1-D.s))
      measurableSet_Ioo] with w hw
    exact congrArg (· ∈ A) (freeQuantile_eq_restrictedQuantile D hw).symm
  have hres := (Measure.restrict_congr_set hsame).trans R.original
  have h₁ := slices (freeMeasure D) A R.lo R.hi (measure_lt_top _ _) hA
    R.lo_nonneg R.lo_lt_hi (by rw [freeMeasure_real_univ_reserve]; exact R.hi_le)
    (by rw [freeMeasure_real_univ_reserve]; exact hres) a b ha hab hb
  exact h₁.trans (originalFreeRankSlice D (R.lo+a) (R.lo+b) (by linarith [R.lo_nonneg])
    (by linarith [R.hi_le]))

theorem middleFlankEnergy_of_le (D : Trial) (A : Set Level) (v k : ℝ)
    (π : ProbabilityMeasure Level) (hA : MeasurableSet A)
    (hv : 0 < v) (hk : 0 < k) (hband : ∀ q ∈ A, v ≤ cdf D q)
    (hdom : (π : Measure Level) ≤ ENNReal.ofReal (1/k) • (freeMeasure D).restrict A) :
    MiddleFlankEnergy D v k π := by
  let ν := freeMeasure D
  let μ : Measure Level := π
  let c := ENNReal.ofReal (1/k)
  let f := fun q => (μ.rnDeriv ν q).toReal
  let g := fun q => f q ^ 2 / cdf D q
  have : IsFiniteMeasure ν := freeMeasure_finite_reserve D
  have : IsProbabilityMeasure μ := π.property
  have hc : 0 < 1/k := one_div_pos.mpr hk
  have hμ : μ ≤ c • ν := hdom.trans (smul_mono_right _ Measure.restrict_le_self)
  have h_ac : μ ≪ ν :=
    hμ.absolutelyContinuous.trans Measure.smul_absolutelyContinuous
  have hrestrict : μ.restrict A = μ := by
    have hnull : μ Aᶜ = 0 := by
      apply le_antisymm (hdom Aᶜ |>.trans_eq ?_) bot_le
      rw [Measure.smul_apply, Measure.restrict_apply hA.compl]
      simp
    exact Measure.restrict_eq_self_of_ae_mem (by
      change ∀ᵐ q ∂μ, q ∈ A
      exact mem_ae_iff.mpr hnull)
  have hf₁ : μ.rnDeriv ν ≤ᵐ[ν] fun _ => c := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν)
    intro s _ _
    rw [Measure.setLIntegral_rnDeriv h_ac s, setLIntegral_const]
    exact hμ s
  have hf₂ := Measure.rnDeriv_restrict μ ν hA
  rw [hrestrict] at hf₂
  have hf : Integrable f ν := by
    exact integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (ν := ν) (measure_ne_top μ univ))
  have hgM : Measurable g := by
    exact ((μ.measurable_rnDeriv ν).ennreal_toReal.pow_const _).div
      ((Paper.parisiCDF_monotone D.profile.val).measurable.comp measurable_subtype_coe)
  have hbound : g ≤ᵐ[ν] fun q => f q * (1/(v*k)) := by
    filter_upwards [hf₁, hf₂] with q hq hzero
    have hfn : 0 ≤ f q := ENNReal.toReal_nonneg
    have hfc : f q ≤ 1/k := by
      have h :=
        (ENNReal.toReal_mono (by simp [c]) hq)
      change f q ≤ (ENNReal.ofReal (1/k)).toReal at h
      rwa [ENNReal.toReal_ofReal hc.le] at h
    by_cases hqA : q ∈ A
    · calc
        g q = f q ^ 2 / cdf D q := rfl
        _ ≤ f q ^ 2 / v := div_le_div_of_nonneg_left (sq_nonneg _) hv (hband q hqA)
        _ ≤ (f q * (1/k)) / v :=
          div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hfc hfn]) hv.le
        _ = f q * (1/(v*k)) := by rw [div_eq_mul_inv, one_div, one_div, mul_inv]; ring
    · have hz : f q = 0 := by
        change μ.rnDeriv ν q = A.indicator (μ.rnDeriv ν) q at hzero
        simp [Set.indicator_of_notMem hqA] at hzero
        simp [f, hzero]
      simp [g, hz]
  have hgNonneg : ∀ q, 0 ≤ g q := fun q =>
    div_nonneg (sq_nonneg _) (Paper.parisiCDF_nonneg _ _)
  have hmajor : Integrable (fun q => f q * (1/(v*k))) ν := hf.mul_const _
  have hg : Integrable g ν := hmajor.mono' hgM.aestronglyMeasurable (by
    filter_upwards [hbound] with q hq
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hgNonneg q)] using hq)
  refine ⟨hμ, hg, (integral_mono_ae hg hmajor hbound).trans_eq ?_⟩
  rw [integral_mul_const]
  have hfMass : (∫ q, f q ∂ν) = 1 := by
    change (∫ q, (μ.rnDeriv ν q).toReal ∂ν) = 1
    rw [Measure.integral_toReal_rnDeriv h_ac]
    simp [Measure.real]
  rw [hfMass, one_mul]

theorem middleReserve_flank_dom (windows : SKPortable.RankWindowLawStatement)
    (η : Measure Level) [IsFiniteMeasure η] (cell : OwnedInterval) (k : ℝ)
    (W : WindowCoreData η cell k) :
    (W.flanks.1 : Measure Level) ≤ ENNReal.ofReal (1/k) • η ∧
    (W.flanks.2 : Measure Level) ≤ ENNReal.ofReal (1/k) • η := by
  obtain ⟨hk, hheavy, _, hpair, _⟩ := W.on
  have hp₁ := congrArg Prod.fst hpair
  have hp₂ := congrArg Prod.snd hpair
  have hscale : (ENNReal.ofReal k)⁻¹ = ENNReal.ofReal (1/k) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hk]
  constructor
  · change (W.flanks.1 : Measure Level) = windowLaw η 0 k at hp₁
    rw [hp₁, ← hscale]
    change SKPortable.windowLaw η 0 k ≤ (ENNReal.ofReal k)⁻¹ • η
    simpa only [sub_zero] using
      ((windows η (measure_lt_top η univ) 0 k le_rfl hk.le (by linarith)).2.2 hk).2.1
  · let b := η.real univ
    change (W.flanks.2 : Measure Level) = windowLaw η (b-k) b at hp₂
    rw [hp₂, ← hscale]
    change SKPortable.windowLaw η (b-k) b ≤ (ENNReal.ofReal k)⁻¹ • η
    have h := ((windows η (measure_lt_top η univ) (b-k) b (by dsimp [b]; linarith)
      (by linarith) le_rfl).2.2 (by linarith)).2.1
    simpa only [show b-(b-k) = k by ring] using h

theorem reserve_flank_carried (D : Trial) (A : Set Level) (π : ProbabilityMeasure Level)
    (hA : MeasurableSet A) (c : ℝ≥0∞)
    (h : (π : Measure Level) ≤ c • (freeMeasure D).restrict A) :
    (π : Measure Level).restrict A = (π : Measure Level) := by
  apply Measure.restrict_eq_self_of_ae_mem
  apply mem_ae_iff.mpr
  apply le_antisymm (h Aᶜ |>.trans_eq ?_) bot_le
  rw [Measure.smul_apply, Measure.restrict_apply hA.compl]
  simp

theorem reserve_ownedLevels_ordConnected (cell : OwnedInterval) :
    OrdConnected (ownedLevels cell) := by
  refine ordConnected_def.mpr ?_
  intro a ha b hb q hq
  rcases ha with ⟨ha, _⟩
  rcases hb with ⟨_, hb⟩
  have h₁ := hq.1
  have h₂ := hq.2
  change
    (cell.lo < q ∨ cell.ownsLo = true ∧ cell.lo = q) ∧
    (q < cell.hi ∨ cell.ownsHi = true ∧ q = cell.hi)
  grind

def middleReserveRow
    (cut : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (ranks : SKPortable.IntervalRestrictionRanksStatement)
    (D : Trial) (A : Set Level) (cell : OwnedInterval) (k : ℝ)
    (hA : MeasurableSet A) (hAord : OrdConnected A)
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0) (hk : 0 < k)
    (hheavy : 2*k < (((freeMeasure D).restrict A).restrict (ownedLevels cell)).real univ) :
    ReserveCore := by
  letI := freeMeasure_finite_reserve D
  let base := (freeMeasure D).restrict A
  let γ := base.restrict (ownedLevels cell)
  have hAtom (q : Level) : base {q} = 0 :=
    le_antisymm ((Measure.restrict_le_self : base ≤ freeMeasure D) {q} |>.trans_eq (atomless q)) bot_le
  let W := endWindowCore cut windows base cell k hAtom hk hheavy
  let B := A ∩ ownedLevels cell
  have hB : MeasurableSet B := hA.inter (reserve_ownedLevels_measurable cell)
  have hBord : OrdConnected B := hAord.inter (reserve_ownedLevels_ordConnected cell)
  have hγ : (freeMeasure D).restrict B = γ := by
    change (freeMeasure D).restrict (A ∩ ownedLevels cell) =
      ((freeMeasure D).restrict A).restrict (ownedLevels cell)
    rw [Measure.restrict_restrict (reserve_ownedLevels_measurable cell), inter_comm]
  have hγpos : 0 < ((freeMeasure D).restrict B).real univ := by
    rw [hγ]
    linarith
  let Q := middleReserveRanks ranks D B hB hBord hγpos
  exact ⟨W.kept, Q.lo, Q.hi, W.flanks, W.deferredEnds⟩

theorem middleReserveRow_on
    (cut : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (ranks : SKPortable.IntervalRestrictionRanksStatement)
    (slices : SKPortable.IntervalRestrictionSliceStatement)
    (D : Trial) (A : Set Level) (cell : OwnedInterval) (v k : ℝ)
    (hA : MeasurableSet A) (hAord : OrdConnected A)
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0) (hk : 0 < k)
    (hheavy : 2*k < (((freeMeasure D).restrict A).restrict (ownedLevels cell)).real univ)
    (hv : 0 < v) (hband : ∀ q ∈ A, v ≤ cdf D q) :
    MiddleWindowOn D A (((freeMeasure D).restrict A).restrict (ownedLevels cell))
      v k cell (middleReserveRow cut windows ranks D A cell k hA hAord atomless hk hheavy) := by
  let := freeMeasure_finite_reserve D
  unfold middleReserveRow
  dsimp only
  let base := (freeMeasure D).restrict A
  let γ := base.restrict (ownedLevels cell)
  let B := A ∩ ownedLevels cell
  have hB : MeasurableSet B := hA.inter (reserve_ownedLevels_measurable cell)
  have hBord : OrdConnected B := hAord.inter (reserve_ownedLevels_ordConnected cell)
  have hγ : (freeMeasure D).restrict B = γ := by
    change (freeMeasure D).restrict (A ∩ ownedLevels cell) =
      ((freeMeasure D).restrict A).restrict (ownedLevels cell)
    rw [Measure.restrict_restrict (reserve_ownedLevels_measurable cell), inter_comm]
  have hγpos : 0 < ((freeMeasure D).restrict B).real univ := by
    rw [hγ]
    linarith
  let Q := middleReserveRanks ranks D B hB hBord hγpos
  have hAtom (q : Level) : base {q} = 0 :=
    le_antisymm ((Measure.restrict_le_self : base ≤ freeMeasure D) {q} |>.trans_eq (atomless q)) bot_le
  let W := endWindowCore cut windows base cell k hAtom hk hheavy
  change MiddleWindowOn D A γ v k cell ⟨W.kept, Q.lo, Q.hi, W.flanks, W.deferredEnds⟩
  have hb : Q.hi - Q.lo = γ.real univ := Q.mass.trans (congrArg (fun μ : Measure Level => μ.real univ) hγ)
  have hscale : (ENNReal.ofReal k)⁻¹ = ENNReal.ofReal (1/k) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hk]
  have hdom := middleReserve_flank_dom windows γ cell k W
  have hdom₁ : (W.flanks.1 : Measure Level) ≤ ENNReal.ofReal (1/k) • (freeMeasure D).restrict B := by
    rw [hγ]
    exact hdom.1
  have hdom₂ : (W.flanks.2 : Measure Level) ≤ ENNReal.ofReal (1/k) • (freeMeasure D).restrict B := by
    rw [hγ]
    exact hdom.2
  have hf₁ : (W.flanks.1 : Measure Level) = windowLaw γ 0 k := congrArg Prod.fst W.on.2.2.2.1
  have hf₂ : (W.flanks.2 : Measure Level) = windowLaw γ (γ.real univ-k) (γ.real univ) :=
    congrArg Prod.snd W.on.2.2.2.1
  have hQleft := middleReserveRanks_slice slices D B hB Q le_rfl hk.le (show k ≤ Q.hi-Q.lo by
    rw [hb]
    linarith)
  have hQright := middleReserveRanks_slice slices D B hB Q
    (show 0 ≤ γ.real univ-k by linarith) (show γ.real univ-k ≤ γ.real univ by linarith) hb.ge
  rw [hγ] at hQleft hQright
  refine ⟨W.on, Q.lo_nonneg, Q.lo_lt_hi, Q.hi_le, Q.original, hb, ?_, ?_,
    reserve_flank_carried D B W.flanks.1 hB _ hdom₁,
    reserve_flank_carried D B W.flanks.2 hB _ hdom₂, ?_,
    middleFlankEnergy_of_le D B v k W.flanks.1 hB hv hk (fun q hq => hband q hq.1) hdom₁,
    middleFlankEnergy_of_le D B v k W.flanks.2 hB hv hk (fun q hq => hband q hq.1) hdom₂⟩
  · change (W.flanks.1 : Measure Level) = _
    rw [hf₁, windowLaw, sub_zero, hscale, hQleft, add_zero]
  · change (W.flanks.2 : Measure Level) = _
    rw [hf₂, windowLaw, show γ.real univ-(γ.real univ-k) = k by ring, hscale, hQright]
    rw [show Q.lo + (γ.real univ-k) = Q.hi-k by linarith,
      show Q.lo + γ.real univ = Q.hi by linarith]
  · have hν {μ : Measure Level} (h : μ ≤ ENNReal.ofReal (1/k) • (freeMeasure D).restrict B) :
        μ.support ⊆ freeSupport D :=
      (h.absolutelyContinuous.trans Measure.smul_absolutelyContinuous).support_mono.trans
        (Measure.support_mono Measure.restrict_le_self)
    exact union_subset (hν hdom₁) (hν hdom₂)

theorem middleNear_reserve_bounds (D : Trial) (i : ℕ) (far : ℝ) {q : Level}
    (hq : q ∈ middleNear D i far) :
    bandValue D.s i ≤ cdf D q ∧ (q : ℝ) ≤ 2*far*bandValue D.s i :=
  ⟨hq.1.1.2.1, hq.2.trans (min_le_right _ _)⟩

theorem middleNear_reserve_borel (D : Trial) (i : ℕ) (far : ℝ)
    (hφ : Measurable (varianceMap D)) : MeasurableSet (middleNear D i far) := by
  have hm : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_monotone D.profile.val).measurable.comp measurable_subtype_coe
  have hφ' : Measurable (fun q : Level => (varianceMap D q : ℝ)) :=
    measurable_subtype_coe.comp hφ
  have hq : Measurable (fun q : Level => (q : ℝ)) := measurable_subtype_coe
  let v := bandValue D.s i
  have hband : MeasurableSet (cdfBand D i) := by
    change MeasurableSet {q : Level |
      v ≤ 1 ∧ v ≤ cdf D q ∧ (cdf D q < 2*v ∨ (1 < 2*v ∧ cdf D q = 1))}
    exact (MeasurableSet.const _).inter ((measurableSet_le measurable_const hm).inter
      ((measurableSet_lt hm measurable_const).union
        ((MeasurableSet.const _).inter (measurableSet_eq_fun hm measurable_const))))
  exact (hband.inter (measurableSet_le hφ' measurable_const)).inter
    (measurableSet_le hq measurable_const)

theorem middleNear_reserve_ordConnected (D : Trial) (i : ℕ) (far : ℝ)
    (hφ : Monotone (varianceMap D)) : OrdConnected (middleNear D i far) := by
  let v := bandValue D.s i
  refine ordConnected_def.mpr ?_
  intro x hx y hy z hz
  have hm := Paper.parisiCDF_monotone D.profile.val
  have hmxz : cdf D x ≤ cdf D z := hm hz.1
  have hmzy : cdf D z ≤ cdf D y := hm hz.2
  have htop : cdf D z ≤ 1 := Paper.parisiCDF_le_one _ _
  have hφzy : (varianceMap D z : ℝ) ≤ (varianceMap D y : ℝ) := hφ hz.2
  have hzy : (z : ℝ) ≤ (y : ℝ) := hz.2
  refine ⟨⟨⟨hx.1.1.1, hx.1.1.2.1.trans hmxz, ?_⟩, hφzy.trans hy.1.2⟩, hzy.trans hy.2⟩
  rcases hy.1.1.2.2 with hy' | ⟨hu, _⟩
  · exact Or.inl (hmzy.trans_lt hy')
  · exact Or.inl (htop.trans_lt hu)

def middleReserveBase (D : Trial) (i : ℕ) (far : ℝ) : Measure Level :=
  (freeMeasure D).restrict (middleNear D i far)

def reserveGridKept (G : ReserveGrid) : Set Level :=
  listedParts ((reserveCores G).map ownedLevels)

def middleReserveGridOnCells
    (cut : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (ranks : SKPortable.IntervalRestrictionRanksStatement)
    (D : Trial) (i : ℕ) (far k : ℝ) (cells : List OwnedInterval)
    (hA : MeasurableSet (middleNear D i far)) (hAord : OrdConnected (middleNear D i far))
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0) (hk : 0 < k) : ReserveGrid :=
  let base := middleReserveBase D i far
  let G : ReserveGrid :=
    { cells := cells
      heavy := fun j =>
        let cell := cells[j.val]'j.isLt
        if h : 2*k < (base.restrict (ownedLevels cell)).real univ then
          some (middleReserveRow cut windows ranks D (middleNear D i far) cell k hA hAord atomless hk h)
        else none
      deferredPieces := []
      deferred := 0 }
  {G with deferredPieces := reservePayments G, deferred := base.restrict (reserveGridKept G)ᶜ}

theorem middleReserveGridOnCells_heavy
    (cut : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (ranks : SKPortable.IntervalRestrictionRanksStatement)
    (slices : SKPortable.IntervalRestrictionSliceStatement)
    (D : Trial) (i : ℕ) (far k : ℝ) (cells : List OwnedInterval)
    (hA : MeasurableSet (middleNear D i far)) (hAord : OrdConnected (middleNear D i far))
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0) (hk : 0 < k)
    (j : Fin cells.length) :
    let G := middleReserveGridOnCells cut windows ranks D i far k cells hA hAord atomless hk
    let cell := cells[j.val]'j.isLt
    let γ := (middleReserveBase D i far).restrict (ownedLevels cell)
    if 2*k < γ.real univ then
      ∃ R, G.heavy j = some R ∧ MiddleWindowOn D (middleNear D i far) γ
        (bandValue D.s i) k cell R ∧
        ownedLevels R.kept = reserveKept (middleReserveBase D i far) cell k
    else G.heavy j = none := by
  dsimp only
  let cell := cells[j.val]'j.isLt
  let γ := (middleReserveBase D i far).restrict (ownedLevels cell)
  change if 2*k < γ.real univ then _ else _
  split_ifs with h
  · let R := middleReserveRow cut windows ranks D (middleNear D i far) cell k hA hAord atomless hk h
    have hv : 0 < bandValue D.s i := mul_pos (pow_pos (by norm_num) _) D.floorRange.1
    have hR := middleReserveRow_on cut windows ranks slices D (middleNear D i far) cell
      (bandValue D.s i) k hA hAord atomless hk h hv
      (fun _ hq => (middleNear_reserve_bounds D i far hq).1)
    refine ⟨R, ?_, hR, ?_⟩
    · change (if h : 2*k < γ.real univ then some (middleReserveRow cut windows ranks D
        (middleNear D i far) cell k hA hAord atomless hk h) else none) = some R
      rw [dite_eq_left h]
    · have hCore : ownedLevels R.kept = flankCore cell γ k :=
        hR.1.2.2.2.2.2.2.2.2.2.1
      change _ = if 2*k < γ.real univ then flankCore cell γ k else ∅
      rw [ite_eq_left h]
      exact hCore
  · change (if h : 2*k < γ.real univ then some (middleReserveRow cut windows ranks D
      (middleNear D i far) cell k hA hAord atomless hk h) else none) = none
    rw [dite_eq_right h]

theorem reserveGridKept_borel (G : ReserveGrid) : MeasurableSet (reserveGridKept G) := by
  apply MeasurableSet.biUnion (List.finite_toSet _).countable
  intro p hp
  obtain ⟨I, _, rfl⟩ := List.mem_map.mp hp
  exact reserve_ownedLevels_measurable I

def constructedMiddleReserveInput (C : CutData) (G : ReserveGrid) (O : Option Overlay)
    (gapDepth : ℕ) : ExtractionInput :=
  ⟨(C.ambient.restrict (reserveGridKept G)).restrict C.retained,
    C.retained ∩ reserveGridKept G, C.retainedBorel.inter (reserveGridKept_borel G),
    reserveCores G, C, O, gapDepth⟩

theorem constructedMiddleReserveInput_null (C : CutData) (G : ReserveGrid) (O : Option Overlay)
    (gapDepth : ℕ) (h : C.ambient.restrict C.retained = 0) :
    (constructedMiddleReserveInput C G O gapDepth).measure = 0 := by
  exact le_antisymm ((Measure.restrict_mono_measure Measure.restrict_le_self C.retained).trans_eq h) bot_le

theorem constructedMiddleReserveInput_emptyTest (D : Trial) (C : CutData) (G : ReserveGrid)
    (O : Option Overlay) (gapDepth : ℕ) (precision : ℝ)
    (h : (constructedMiddleReserveInput C G O gapDepth).measure = 0) :
    let X := extractIndexed D (constructedMiddleReserveInput C G O gapDepth) precision
    X.input = 0 ∧ X.pieces = [] ∧ X.overlay = O ∧ orderedTest X = 0 ∧ diagonalTest X = 0 := by
  cases O with
  | none => simp [extractIndexed, constructedMiddleReserveInput, emptyIndexedTest, orderedTest, diagonalTest]
  | some P =>
    have hz : ((C.ambient.restrict (reserveGridKept G)).restrict C.retained) = 0 := h
    let X := extractIndexed D (constructedMiddleReserveInput C G (some P) gapDepth) precision
    have hparts : X.pieces = [] := by
      simp [X, extractIndexed, constructedMiddleReserveInput, extractionPiece, hz, List.flatMap_eq_nil_iff]
    change X.input = 0 ∧ X.pieces = [] ∧ X.overlay = some P ∧ orderedTest X = 0 ∧ diagonalTest X = 0
    exact ⟨h, hparts, rfl, by simp [orderedTest, hparts], by simp [diagonalTest, orderedTest, hparts]⟩

def reserveCoreOrigins (G : ReserveGrid) : List (Fin G.cells.length × ReserveCore) :=
  (List.ofFn (fun j : Fin G.cells.length => j)).filterMap
    (fun j => (G.heavy j).map (fun R => (j, R)))

theorem reserveCoreOrigins_kept (G : ReserveGrid) :
    (reserveCoreOrigins G).map (fun x => x.2.kept) = reserveCores G := by
  unfold reserveCoreOrigins reserveCores
  have h : (List.ofFn (fun j : Fin G.cells.length => j)).map G.heavy =
      List.ofFn (fun j : Fin G.cells.length => G.heavy j) := by rw [List.map_ofFn]; rfl
  rw [List.map_filterMap, ← h, List.filterMap_map]
  apply congrArg (fun f => (List.ofFn (fun j : Fin G.cells.length => j)).filterMap f)
  funext j
  change _ = (G.heavy j).map ReserveCore.kept
  cases G.heavy j <;> rfl

theorem mem_reserveCoreOrigins (G : ReserveGrid) (j : Fin G.cells.length) (R : ReserveCore) :
    (j, R) ∈ reserveCoreOrigins G ↔ G.heavy j = some R := by
  rw [reserveCoreOrigins, List.mem_filterMap]
  constructor
  · rintro ⟨j', _, h⟩
    cases hj' : G.heavy j' with
    | none => simp [hj'] at h
    | some R' =>
      have he : j' = j ∧ R' = R := by simpa [hj'] using h
      simpa [he.1, he.2] using hj'
  · intro hj
    have hm : j ∈ List.ofFn (fun j : Fin G.cells.length => j) := List.mem_ofFn.mpr ⟨j, rfl⟩
    exact ⟨j, hm, by simp [hj]⟩

theorem reserveCoreOrigins_get (G : ReserveGrid) (n : ℕ) (j : Fin G.cells.length)
    (R : ReserveCore) (h : (reserveCoreOrigins G)[n]? = some (j,R)) :
    G.heavy j = some R ∧ (reserveCores G)[n]? = some R.kept := by
  refine ⟨(mem_reserveCoreOrigins G j R).mp (List.mem_of_getElem? h), ?_⟩
  rw [← reserveCoreOrigins_kept, List.getElem?_map, h]
  rfl

def middleReserveGrid
    (cut : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (ranks : SKPortable.IntervalRestrictionRanksStatement)
    (D : Trial) (K : Constants D.β) (i : ℕ)
    (hφ : Measurable (varianceMap D)) (hφmono : Monotone (varianceMap D))
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0)
    (hU : 0 < min (bandValue D.s i) (bottomWidth D.N D.ρ))
    (hk : 0 < reserveMass K.middleFraction (bandScale D.N D.ρ) (bandValue D.s i) (bottomWidth D.N D.ρ)) :
    ReserveGrid :=
  let μ := middleReserveBase D i K.far
  let U := min (bandValue D.s i) (bottomWidth D.N D.ρ)
  let k := reserveMass K.middleFraction (bandScale D.N D.ρ) (bandValue D.s i) (bottomWidth D.N D.ρ)
  have hAtom (q : Level) : μ {q} = 0 :=
    le_antisymm ((Measure.restrict_le_self : μ ≤ freeMeasure D) {q} |>.trans_eq (atomless q)) bot_le
  middleReserveGridOnCells cut windows ranks D i K.far k (occupiedMiddleMesh μ U hAtom hU)
    (middleNear_reserve_borel D i K.far hφ) (middleNear_reserve_ordConnected D i K.far hφmono) atomless hk

theorem middleReserveGrid_mesh
    (cut : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (ranks : SKPortable.IntervalRestrictionRanksStatement)
    (D : Trial) (K : Constants D.β) (i : ℕ) (C : CutData)
    (hφ : Measurable (varianceMap D)) (hφmono : Monotone (varianceMap D))
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0)
    (hU : 0 < min (bandValue D.s i) (bottomWidth D.N D.ρ))
    (hk : 0 < reserveMass K.middleFraction (bandScale D.N D.ρ) (bandValue D.s i) (bottomWidth D.N D.ρ))
    (hCut : CutInput D (middleNear D i K.far) C) :
    MiddleMesh C (min (bandValue D.s i) (bottomWidth D.N D.ρ))
      (middleReserveGrid cut windows ranks D K i hφ hφmono atomless hU hk) := by
  let μ := middleReserveBase D i K.far
  have hbase : C.ambient = μ := hCut.2.1
  have hAtom (q : Level) : C.ambient {q} = 0 := by
    rw [hbase]
    exact le_antisymm ((Measure.restrict_le_self : μ ≤ freeMeasure D) {q} |>.trans_eq (atomless q)) bot_le
  refine occupiedMiddleMesh_on C _ hAtom hU hCut.2.2.2.1 _ ?_
  simp only [middleReserveGrid, middleReserveGridOnCells]
  congr 1
  exact hbase.symm

theorem middleReserveGridOnCells_null
    (cut : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (ranks : SKPortable.IntervalRestrictionRanksStatement)
    (D : Trial) (i : ℕ) (far k : ℝ)
    (hA : MeasurableSet (middleNear D i far)) (hAord : OrdConnected (middleNear D i far))
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0) (hk : 0 < k)
    (hzero : middleReserveBase D i far = 0) :
    let G := middleReserveGridOnCells cut windows ranks D i far k [] hA hAord atomless hk
    G.cells = [] ∧ G.deferredPieces = [] ∧ reserveCores G = [] ∧ G.deferred = 0 := by
  simp [middleReserveGridOnCells, reserveCores, reservePayments, hzero]

theorem middleReserveGrid_null
    (cut : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (ranks : SKPortable.IntervalRestrictionRanksStatement)
    (D : Trial) (K : Constants D.β) (i : ℕ)
    (hφ : Measurable (varianceMap D)) (hφmono : Monotone (varianceMap D))
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0)
    (hU : 0 < min (bandValue D.s i) (bottomWidth D.N D.ρ))
    (hk : 0 < reserveMass K.middleFraction (bandScale D.N D.ρ) (bandValue D.s i) (bottomWidth D.N D.ρ))
    (hzero : middleReserveBase D i K.far = 0) :
    let G := middleReserveGrid cut windows ranks D K i hφ hφmono atomless hU hk
    G.cells = [] ∧ G.deferredPieces = [] ∧ reserveCores G = [] ∧ G.deferred = 0 := by
  dsimp only [middleReserveGrid]
  rw [occupiedMiddleMesh, dite_eq_left hzero]
  exact middleReserveGridOnCells_null cut windows ranks D i _ _ _ _ atomless hk hzero

def MiddleReserveDeferredLocalPriceStatement : Prop :=
  ∀ (β : ℝ) (K : Constants β), 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (hβ : D.β = β) (i : ℕ),
      let K' := cast (congrArg Constants hβ.symm) K
      SectionFive D K' .middle → ∀ (I : OwnedInterval),
      let v := bandValue D.s i
      let M := clockMass D.N D.β D.ρ
      let η := (middleReserveBase D i K'.far).restrict (ownedLevels I)
      η ≠ 0 →
        integratedVariance D η ≤ C*(logSize D.N)^C*
          (1/(M*v)+(M*v)^(-(2/3 : ℝ))*(ownedLength I) ^ (2/3 : ℝ)*(η.real univ)^(1/3 : ℝ))

theorem middleReserveBase_hull_width (D : Trial) (i : ℕ) (far : ℝ)
    (hA : MeasurableSet (middleNear D i far))
    (hμ : middleReserveBase D i far ≠ 0)
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0) :
    essSup (fun q : Level => (q : ℝ)) (middleReserveBase D i far) -
      essInf (fun q : Level => (q : ℝ)) (middleReserveBase D i far) ≤ 2*far*bandValue D.s i := by
  let μ := middleReserveBase D i far
  have hatom (q : Level) : μ {q} = 0 :=
    le_antisymm ((Measure.restrict_le_self : μ ≤ freeMeasure D) {q} |>.trans_eq (atomless q)) bot_le
  have hEnds := physicalOccupiedHull_ends μ hμ hatom
  have : NeBot (ae μ) := ae_neBot.mpr hμ
  have hUpper : ∀ᵐ q : Level ∂μ, (q : ℝ) ≤ 2*far*bandValue D.s i := by
    filter_upwards [ae_restrict_mem (μ := freeMeasure D) hA] with q hq
    exact (middleNear_reserve_bounds D i far hq).2
  have hboundedBelow : IsBoundedUnder (· ≥ ·) (ae μ) (fun q : Level => (q : ℝ)) :=
    ⟨0, ae_of_all _ fun q => q.property.1⟩
  have hb := essSup_le_of_ae_le _ hUpper hboundedBelow.isCoboundedUnder_flip
  exact (sub_le_self _ hEnds.1).trans hb

theorem reserveCount_eq_div_min (v H : ℝ) (hv : 0 < v) (hH : 0 < H) :
    reserveCount v H = v / min v H := by
  unfold reserveCount
  by_cases h : v ≤ H
  · rw [min_eq_left h, div_self hv.ne', max_eq_left ((div_le_one hH).mpr h)]
  · have hm : H ≤ v := (le_of_not_ge h)
    rw [min_eq_right hm, max_eq_right ((one_le_div hH).mpr hm)]

theorem middleReserveGrid_count
    (cut : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (ranks : SKPortable.IntervalRestrictionRanksStatement)
    (D : Trial) (K : Constants D.β) (i : ℕ)
    (hφ : Measurable (varianceMap D)) (hφmono : Monotone (varianceMap D))
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0)
    (hU : 0 < min (bandValue D.s i) (bottomWidth D.N D.ρ))
    (hk : 0 < reserveMass K.middleFraction (bandScale D.N D.ρ) (bandValue D.s i) (bottomWidth D.N D.ρ)) :
    let G := middleReserveGrid cut windows ranks D K i hφ hφmono atomless hU hk
    (G.cells.length : ℝ) ≤ (1+2*K.far)*reserveCount (bandValue D.s i) (bottomWidth D.N D.ρ) := by
  dsimp only
  let μ := middleReserveBase D i K.far
  let v := bandValue D.s i
  let H := bottomWidth D.N D.ρ
  let U := min v H
  let n := reserveCount v H
  have hn : 1 ≤ n := le_max_left _ _
  have hFar := K.positive.2.2.1
  change _ ≤ (1+2*K.far)*n
  by_cases hμ : μ = 0
  · have hnil := (middleReserveGrid_null cut windows ranks D K i hφ hφmono atomless hU hk hμ).1
    simp [hnil]
    positivity
  · have ha (q : Level) : μ {q} = 0 :=
      le_antisymm ((Measure.restrict_le_self : μ ≤ freeMeasure D) {q} |>.trans_eq (atomless q)) bot_le
    have hEnds := physicalOccupiedHull_ends μ hμ ha
    have hwidth := middleReserveBase_hull_width D i K.far (middleNear_reserve_borel D i K.far hφ) hμ atomless
    have hn' : n = v/U := reserveCount_eq_div_min v H (lt_min_iff.mp hU).1 (lt_min_iff.mp hU).2
    change ((occupiedMiddleMesh μ U ha hU).length : ℝ) ≤ _
    rw [occupiedMiddleMesh, dite_eq_right hμ, middleMeshCells_length]
    refine (middleMeshCount_bound hEnds.2.1 hU).le.trans ?_
    have hh := div_le_div_of_nonneg_right hwidth hU.le
    change (essSup (fun q : Level => (q : ℝ)) μ - essInf (fun q : Level => (q : ℝ)) μ) / U ≤
      (2*K.far*v)/U at hh
    rw [mul_div_assoc, ← hn'] at hh
    linarith

end SKUpper
