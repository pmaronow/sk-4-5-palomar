module
public import SX.Long.Statements.Fresh

namespace SKSharp.Long.Proofs

open MeasureTheory Set SKUpper SKSharp.UpperFlank SKSharp.Long

private theorem ae_ne_of_atom (μ : Measure Level) (a : Level) (ha : μ {a} = 0) :
    ∀ᵐ q ∂μ, q ≠ a := by
  rw [ae_iff]
  have hSet : {q : Level | ¬ q ≠ a} = {a} := by
    ext q
    simp
  rw [hSet]
  exact ha

private theorem ae_Icc_Ioo_of_atoms (μ : Measure Level) (a b : Level)
    (ha : μ {a} = 0) (hb : μ {b} = 0) : Icc a b =ᵐ[μ] Ioo a b := by
  filter_upwards [ae_ne_of_atom μ a ha, ae_ne_of_atom μ b hb] with q hqa hqb
  apply propext
  constructor
  · rintro ⟨hal, hbu⟩
    exact ⟨lt_of_le_of_ne hal hqa.symm, lt_of_le_of_ne hbu hqb⟩
  · rintro ⟨hal, hbu⟩
    exact ⟨hal.le, hbu.le⟩

private theorem variableSet_fubini {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (pred : X → Y → Prop) (hPred : MeasurableSet {p : X × Y | pred p.1 p.2})
    (hSections : ∀ x, MeasurableSet {y | pred x y}) (f : X × Y → ℝ)
    (hf : Integrable f (μ.prod ν)) :
    (∫ p in {p : X × Y | pred p.1 p.2}, f p ∂μ.prod ν) =
      ∫ x, ∫ y in {y | pred x y}, f (x,y) ∂ν ∂μ := by
  rw [← integral_indicator hPred]
  rw [integral_prod _ (hf.indicator hPred)]
  apply integral_congr_ae
  exact .of_forall fun x => by
    change (∫ y, {y | pred x y}.indicator (fun y => f (x,y)) y ∂ν) = _
    exact integral_indicator (hSections x)

private theorem prefix_as_setIntegral (D : Trial) (χ : Measure LongList) (U : Field D)
    (b : Bool) (x : LongList → ℝ) :
    Prefix D χ U b x =
      ∫ p in {p : LongList × ℝ | p.2 ∈ Ico (0:ℝ) (x p.1)},
        cutCovKernel (Path.law D) U (ranked D b) p ∂χ.prod (freeRanks D.s) := by
  have hAnchor : cutAnchor 1 (0:ℝ) = 0 := by
    norm_num [cutAnchor, cellIndex]
  have hSet : cutPrefix 1 (fun _ : LongList => (0:ℝ)) x =
      {p : LongList × ℝ | p.2 ∈ Ico (0:ℝ) (x p.1)} := by
    ext p
    simp [cutPrefix, hAnchor]
  unfold Prefix
  rw [hSet]

public theorem RankIdentity : SKSharp.Long.RankIdentityStatement := by
  intro hFresh
  unfold SKSharp.Long.Local
  intro D i t hB χ hχ L f hf hRanks w P hP b l u hl hu hIntervalMeas hIntervalInt
  have : IsFiniteMeasure χ := hχ.finite
  let s : LongList → ℝ := signAt D P b l u
  let U : Field D := fun z ω => s z * P z ω
  change Measurable s ∧ (∀ z, |s z| ≤ 1) ∧
    (∫ z, |interval D P b l u z| ∂χ) = Prefix D χ U b (fullFreeRank D ∘ u) -
      Prefix D χ U b (fullFreeRank D ∘ l)
  rcases hRanks with ⟨hzero, hcont, hmap, hInv, hunit⟩
  obtain ⟨hPv, hPb⟩ := hP
  obtain ⟨hPm, -, -⟩ := hPv
  obtain ⟨hFreshMeas, hFreshBound, hRankedMeas, hRankedBound⟩ := hFresh D hB.moment b
  have hL : 0 ≤ L := hf.pos
  have hs : Measurable s := by
    dsimp [s, signAt]
    exact Measurable.ite (measurableSet_le hl hu)
      (Measurable.ite (measurableSet_le measurable_const hIntervalMeas)
        measurable_const measurable_const) measurable_const
  have hsB : ∀ z, |s z| ≤ 1 := by
    intro z
    dsimp [s, signAt]
    split_ifs <;> norm_num
  have hUm : Measurable (Function.uncurry U) := (hs.comp measurable_fst).mul hPm
  have hUb : ∀ z ω, |U z ω| ≤ 4*L := by
    intro z ω
    dsimp [U]
    rw [abs_mul]
    calc
      |s z| * |P z ω| ≤ 1 * (4*L) :=
        mul_le_mul (hsB z) (hPb z ω) (abs_nonneg _) (by positivity)
      _ = 4*L := one_mul _
  have hPathProb : IsProbabilityMeasure (Path.law D) := by
    unfold Path.law
    infer_instance
  let G : Level → Path.Point D → ℝ := longFreshObservation D b
  let Kp : LongList × Level → ℝ := cutCovKernel (Path.law D) U G
  let Kr : LongList × ℝ → ℝ := cutCovKernel (Path.law D) U (ranked D b)
  have hGm : Measurable (Function.uncurry G) := hFreshMeas
  have hGrm : Measurable (Function.uncurry (ranked D b)) := hRankedMeas
  have hKpm : Measurable Kp := cutCovKernel_measurable (Path.law D) hUm hGm
  have hKrm : Measurable Kr := cutCovKernel_measurable (Path.law D) hUm hGrm
  have hKpb : ∀ p, |Kp p| ≤ 16*L := by
    intro p
    have h := cutCovKernel_bound (Path.law D) (U:=4*L) (V:=4)
      (by positivity) hUb hFreshBound p
    calc
      |Kp p| ≤ 4*L*4 := by simpa [Kp, hPathProb] using h
      _ = 16*L := by ring
  have hKrb : ∀ p, |Kr p| ≤ 16*L := by
    intro p
    have h := cutCovKernel_bound (Path.law D) (U:=4*L) (V:=4)
      (by positivity) hUb hRankedBound p
    calc
      |Kr p| ≤ 4*L*4 := by simpa [Kr, hPathProb] using h
      _ = 16*L := by ring
  have hFreeFin : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  have hRankFin : IsFiniteMeasure (freeRanks D.s) := by
    unfold freeRanks
    exact ⟨by simp [Real.volume_Ioo]⟩
  have hKpInt : Integrable Kp (χ.prod (freeMeasure D)) :=
    Integrable.of_bound hKpm.aestronglyMeasurable (16*L) (.of_forall hKpb)
  have hKrInt : Integrable Kr (χ.prod (freeRanks D.s)) :=
    Integrable.of_bound hKrm.aestronglyMeasurable (16*L) (.of_forall hKrb)
  have hKpoint (z : LongList) (q : Level) :
      Kp (z,q) = s z * Hfun D P b z q := by
    change (∫ ω, (s z * P z ω) * longFreshObservation D b q ω ∂Path.law D) = _
    calc
      _ = ∫ ω, s z * (P z ω * longFreshObservation D b q ω) ∂Path.law D := by
        congr 1
        funext ω
        ring
      _ = s z * Hfun D P b z q := by
        rw [integral_const_mul]
        rfl
  have hAbsPoint (z : LongList) :
      |interval D P b l u z| = ∫ q in Ioo (l z) (u z), Kp (z,q) ∂freeMeasure D := by
    by_cases hord : l z ≤ u z
    · have hClosedOpen := ae_Icc_Ioo_of_atoms (freeMeasure D) (l z) (u z)
        (hB.atom (l z)) (hB.atom (u z))
      have hI : interval D P b l u z =
          ∫ q in Ioo (l z) (u z), Hfun D P b z q ∂freeMeasure D := by
        unfold interval
        exact setIntegral_congr_set hClosedOpen
      have hSign : s z * interval D P b l u z = |interval D P b l u z| := by
        dsimp [s, signAt]
        split_ifs with hval
        · rw [one_mul, abs_of_nonneg hval]
        · rw [neg_one_mul, abs_of_nonpos (le_of_not_ge hval)]
      calc
        |interval D P b l u z| = s z * interval D P b l u z := hSign.symm
        _ = s z * (∫ q in Ioo (l z) (u z), Hfun D P b z q ∂freeMeasure D) := by rw [hI]
        _ = ∫ q in Ioo (l z) (u z), s z * Hfun D P b z q ∂freeMeasure D := by
          symm
          rw [integral_const_mul]
        _ = ∫ q in Ioo (l z) (u z), Kp (z,q) ∂freeMeasure D := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro q hq
          exact (hKpoint z q).symm
    · have hlt : u z < l z := lt_of_not_ge hord
      have hEmpty : Icc (l z) (u z) = (∅ : Set Level) := by
        ext q
        simp only [mem_Icc, mem_empty_iff_false, iff_false]
        intro hq
        exact (not_le_of_gt hlt) (hq.1.trans hq.2)
      have hI : interval D P b l u z = 0 := by
        unfold interval
        rw [hEmpty]
        simp
      have hSzero : s z = 0 := by
        simp [s, signAt, hord]
      have hKzero : ∀ q, Kp (z,q) = 0 := by
        intro q
        rw [hKpoint]
        simp [hSzero]
      rw [hI]
      simp_rw [hKzero]
      simp
  have hLhsNested : (∫ z, |interval D P b l u z| ∂χ) =
      ∫ z, ∫ q in Ioo (l z) (u z), Kp (z,q) ∂freeMeasure D ∂χ := by
    apply integral_congr_ae
    exact .of_forall hAbsPoint
  have hAvoid (z : LongList) (a : ℝ) :
      ∀ᵐ q ∂freeMeasure D, fullFreeRank D q ≠ a :=
    fullFreeRank_avoids D hzero hcont (le_rfl) a
  have hRankSection (z : LongList) :
      (∫ q in Ioo (l z) (u z), Kp (z,q) ∂freeMeasure D) =
        ∫ r in Ico (fullFreeRank D (l z)) (fullFreeRank D (u z)),
          Kr (z,r) ∂freeRanks D.s := by
    let R := fullFreeRank D
    let Q := freeQuantile D
    let S : Set ℝ := Ico (R (l z)) (R (u z))
    have hR : Measurable R := fullFreeRank_measurable D
    have hQ : Measurable Q := QuantitativeFollowup.parisiFreeQuantile_measurable _ _
    have hSet : R ⁻¹' S =ᵐ[freeMeasure D] Ioo (l z) (u z) := by
      filter_upwards [hAvoid z (R (l z)), hAvoid z (R (u z))] with q hL hU
      change (R (l z) ≤ R q ∧ R q < R (u z)) = (l z < q ∧ q < u z)
      apply propext
      have hmono := fullFreeRank_mono D
      constructor
      · rintro ⟨h₁,h₂⟩
        refine ⟨lt_of_not_ge ?_, ?_⟩
        · intro h
          exact hL ((hmono h).antisymm h₁)
        · by_contra hq
          have huq : u z ≤ q := le_of_not_gt hq
          exact (not_lt_of_ge (hmono huq)) h₂
      · rintro ⟨h₁,h₂⟩
        exact ⟨hmono h₁.le, (hmono h₂.le).lt_of_ne hU⟩
    have hInv' : ∀ᵐ q ∂freeMeasure D, Q (R q) = q := hInv
    have hFunMeas : Measurable (fun r : ℝ => Kp (z, Q r)) :=
      hKpm.comp (measurable_const.prodMk hQ)
    have h1 : (∫ q in Ioo (l z) (u z), Kp (z,q) ∂freeMeasure D) =
        ∫ q in Ioo (l z) (u z), Kp (z,Q (R q)) ∂freeMeasure D := by
      apply integral_congr_ae
      filter_upwards [hInv'.filter_mono (ae_mono Measure.restrict_le_self)] with q hq
      rw [hq]
    have h2 : (∫ q in Ioo (l z) (u z), Kp (z,Q (R q)) ∂freeMeasure D) =
        ∫ q in R ⁻¹' S, Kp (z,Q (R q)) ∂freeMeasure D := by
      exact setIntegral_congr_set hSet.symm
    have h3 : (∫ q in R ⁻¹' S, Kp (z,Q (R q)) ∂freeMeasure D) =
        ∫ r in S, Kp (z,Q r) ∂(freeMeasure D).map R := by
      exact (setIntegral_map measurableSet_Ico hFunMeas.aestronglyMeasurable hR.aemeasurable).symm
    calc
      _ = ∫ q in Ioo (l z) (u z), Kp (z,Q (R q)) ∂freeMeasure D := h1
      _ = ∫ q in R ⁻¹' S, Kp (z,Q (R q)) ∂freeMeasure D := h2
      _ = ∫ r in S, Kp (z,Q r) ∂(freeMeasure D).map R := h3
      _ = ∫ r in S, Kr (z,r) ∂freeRanks D.s := by rw [hmap]; rfl
  have hRankNested : (∫ z, ∫ q in Ioo (l z) (u z), Kp (z,q) ∂freeMeasure D ∂χ) =
      ∫ z, ∫ r in Ico (fullFreeRank D (l z)) (fullFreeRank D (u z)),
        Kr (z,r) ∂freeRanks D.s ∂χ := by
    apply integral_congr_ae
    exact .of_forall hRankSection
  let a : LongList → ℝ := fullFreeRank D ∘ l
  let c : LongList → ℝ := fullFreeRank D ∘ u
  let Seg : (LongList → ℝ) → (LongList × ℝ) → Prop := fun x p => p.2 ∈ Ico (x p.1) (x p.1)
  let Slu : Set (LongList × ℝ) := {p | p.2 ∈ Ico (a p.1) (c p.1)}
  let Su : Set (LongList × ℝ) := {p | p.2 ∈ Ico (0:ℝ) (c p.1)}
  let Sl : Set (LongList × ℝ) := {p | p.2 ∈ Ico (0:ℝ) (a p.1)}
  have ha : Measurable a := (fullFreeRank_measurable D).comp hl
  have hc : Measurable c := (fullFreeRank_measurable D).comp hu
  have hSlu : MeasurableSet Slu :=
    (measurableSet_le (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hc.comp measurable_fst))
  have hSu : MeasurableSet Su :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hc.comp measurable_fst))
  have hSl : MeasurableSet Sl :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (ha.comp measurable_fst))
  have hSluF := variableSet_fubini χ (freeRanks D.s)
    (fun z r => r ∈ Ico (a z) (c z)) hSlu
    (fun z => measurableSet_Ico) Kr hKrInt
  have hSuPrefix : Prefix D χ U b c =
      ∫ p in Su, Kr p ∂χ.prod (freeRanks D.s) := by
    exact prefix_as_setIntegral D χ U b c
  have hSlPrefix : Prefix D χ U b a =
      ∫ p in Sl, Kr p ∂χ.prod (freeRanks D.s) := by
    exact prefix_as_setIntegral D χ U b a
  have hUnitA : ∀ z, 0 ≤ a z := fun z => (hunit (l z)).1
  have hMonoLU : ∀ z, l z ≤ u z → a z ≤ c z := by
    intro z hz
    exact fullFreeRank_mono D hz
  have hIndicator : ∀ p : LongList × ℝ,
      Slu.indicator Kr p = Su.indicator Kr p - Sl.indicator Kr p := by
    intro p
    dsimp [Slu, Su, Sl]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, mem_Ico]
    by_cases hord : l p.1 ≤ u p.1
    · have hA0 := hUnitA p.1
      have hAB := hMonoLU p.1 hord
      by_cases hb' : 0 ≤ p.2 ∧ p.2 < c p.1
      · by_cases ha' : 0 ≤ p.2 ∧ p.2 < a p.1
        · simp [hb', ha']
        · have hab : a p.1 ≤ p.2 ∧ p.2 < c p.1 := by
            refine ⟨?_, hb'.2⟩
            by_contra hnot
            exact ha' ⟨hb'.1, lt_of_not_ge hnot⟩
          have hnotLow : ¬ p.2 < a p.1 := by
            intro hr
            exact ha' ⟨hb'.1, hr⟩
          simp [hb', hab, hnotLow]
      · have hna : ¬ (0 ≤ p.2 ∧ p.2 < a p.1) := by
          intro hh
          apply hb'
          exact ⟨hh.1, lt_of_lt_of_le hh.2 hAB⟩
        have hnab : ¬ (a p.1 ≤ p.2 ∧ p.2 < c p.1) := by
          intro hh
          apply hb'
          exact ⟨hA0.trans hh.1, hh.2⟩
        simp [hb', hna, hnab]
    · have hKzero : Kr p = 0 := by
        simp [Kr, U, s, signAt, hord, cutCovKernel]
      simp [hKzero]
  have hRankTriangle :
      (∫ p in Slu, Kr p ∂χ.prod (freeRanks D.s)) =
        Prefix D χ U b c - Prefix D χ U b a := by
    have hKu : Integrable (Su.indicator Kr) (χ.prod (freeRanks D.s)) := hKrInt.indicator hSu
    have hKl : Integrable (Sl.indicator Kr) (χ.prod (freeRanks D.s)) := hKrInt.indicator hSl
    calc
      _ = ∫ p, Slu.indicator Kr p ∂χ.prod (freeRanks D.s) := (integral_indicator hSlu).symm
      _ = ∫ p, (Su.indicator Kr p - Sl.indicator Kr p) ∂χ.prod (freeRanks D.s) := by
        congr 1
        funext p
        exact hIndicator p
      _ = (∫ p, Su.indicator Kr p ∂χ.prod (freeRanks D.s)) -
          ∫ p, Sl.indicator Kr p ∂χ.prod (freeRanks D.s) := integral_sub hKu hKl
      _ = Prefix D χ U b c - Prefix D χ U b a := by
        rw [integral_indicator hSu, integral_indicator hSl, hSuPrefix, hSlPrefix]
  have hFinal : (∫ z, |interval D P b l u z| ∂χ) =
      Prefix D χ U b c - Prefix D χ U b a := by
    calc
      _ = ∫ z, ∫ q in Ioo (l z) (u z), Kp (z,q) ∂freeMeasure D ∂χ := hLhsNested
      _ = ∫ z, ∫ r in Ico (fullFreeRank D (l z)) (fullFreeRank D (u z)),
          Kr (z,r) ∂freeRanks D.s ∂χ := hRankNested
      _ = ∫ p in Slu, Kr p ∂χ.prod (freeRanks D.s) := hSluF.symm
      _ = Prefix D χ U b c - Prefix D χ U b a := hRankTriangle
  exact ⟨hs, hsB, by simpa [a, c] using hFinal⟩

end SKSharp.Long.Proofs
