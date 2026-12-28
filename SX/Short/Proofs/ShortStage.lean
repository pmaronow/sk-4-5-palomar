module
public import SX.Short.Statements.Rows

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper SKSharp UpperFlank BudgetScale
open scoped Classical ENNReal

private theorem rank_lt_of_gap {ζ : Measure Level} [IsFiniteMeasure ζ] {K x u v : ℝ}
    (hK : 0 ≤ K) (hζ : ζ ≤ ENNReal.ofReal K • levelLength) (h₀ : 0 ≤ x + u) (huv : u < v)
    (h₁ : x + v ≤ ζ.real univ) : rankMark ζ u x < rankMark ζ v x := by
  have h := rankMark_gap hK hζ h₀ huv.le h₁
  have hc : (rankMark ζ u x : ℝ) < (rankMark ζ v x : ℝ) := by
    by_contra hn
    rw [not_lt] at hn
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hn)]
  exact Subtype.coe_lt_coe.mp hc

private theorem rank_le_of_shift {ζ : Measure Level} [IsFiniteMeasure ζ] {x u v : ℝ}
    (huv : u ≤ v) (hv : x + v ≤ ζ.real univ) : rankMark ζ u x ≤ rankMark ζ v x := by
  have h1 : x + u ≤ x + v := by linarith
  exact quantile_monoOn (h1.trans hv) hv h1

private theorem measurableSet_band_aux (D : Trial) (j : ℕ) : MeasurableSet (cdfBand D j) := by
  let y := bandValue D.s j
  have h : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_monotone _).measurable.comp measurable_subtype_coe
  exact (MeasurableSet.const (y ≤ 1)).inter ((measurableSet_le measurable_const h).inter
    ((measurableSet_lt h measurable_const).union
      ((MeasurableSet.const (1 < 2 * y)).inter (measurableSet_eq_fun h measurable_const))))

private theorem measurableSet_phys_aux : MeasurableSet physicalInterior := by
  unfold physicalInterior
  exact (measurableSet_lt measurable_const measurable_subtype_coe).inter
    (measurableSet_lt measurable_subtype_coe measurable_const)

private theorem phys_mem_Ioo_aux {q : Level} (h : q ∈ physicalInterior) :
    q ∈ Ioo (0:Level) 1 :=
  ⟨Subtype.coe_lt_coe.mp (by simpa using h.1), Subtype.coe_lt_coe.mp (by simpa using h.2)⟩

private theorem mem_joint_upper_aux {D : Trial} {j : ℕ} {past : Fin j → Level} {base p : Level}
    (hL : (List.ofFn past ++ [base]).Pairwise (· ≤ ·) ∧
      ∀ a ∈ List.ofFn past ++ [base], a ∈ Ioo (0:Level) 1 ∩ freeSupport D)
    (hpast : ∀ i, past i ≤ base) (hbp : base ≤ p)
    (hp : p ∈ Ioo (0:Level) 1 ∩ freeSupport D) :
    (past, p) ∈ jointDomain D j (· ≤ ·) := by
  show (List.ofFn past ++ [p]).Pairwise (· ≤ ·) ∧
    ∀ a ∈ List.ofFn past ++ [p], a ∈ Ioo (0:Level) 1 ∩ freeSupport D
  refine ⟨?_, ?_⟩
  · refine List.pairwise_append.mpr ⟨(List.pairwise_append.mp hL.1).1, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact (hpast i).trans hbp
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hL.2 a (List.mem_append_left _ ha)
    · rw [List.mem_singleton] at ha
      subst ha
      exact hp

public theorem ShortStage : SKSharp.ShortStageStatement := by
  intro s n x Z _ u hV w hw hM
  have : IsFiniteMeasure u.ζ := hV.finite
  obtain ⟨-, -, -, -, hMk⟩ := hM
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hA : 0 < x.A := zero_lt_one.trans_le x.one
  have hmd : w.length ≤ x.d := hw
  obtain ⟨hA16, hClock, -, -, hη2, hη3, hGoodη, hJ⟩ := x.geometry
  obtain ⟨b₀, hcap⟩ := hV.caps
  have hsub : u.ζ ≤ x.η₀ := hcap.sub
  have hζK : u.ζ ≤ ENNReal.ofReal (fineDensity x.A x.v) • levelLength := hsub.trans hη2
  have hK0 : 0 ≤ fineDensity x.A x.v := by
    unfold fineDensity
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hA.le _)) (Real.sqrt_nonneg _)
  have hv0 : 0 < x.v := Geometry.bandValue_pos x.D x.i
  have hv1 : x.v ≤ 1 := x.band

  have hZcdf : ∀ᵐ q ∂u.ζ, q ∈ cdfBand x.D x.i :=
    ae_mono (hsub.trans (hη3.trans (Measure.restrict_mono (fun q hq => hq.1.1) le_rfl)))
      (ae_restrict_mem (measurableSet_band_aux x.D x.i))
  have hZphys : ∀ᵐ q ∂u.ζ, q ∈ physicalInterior :=
    ae_mono (hsub.trans (hη3.trans (Measure.restrict_mono (fun q hq => hq.2) le_rfl)))
      (ae_restrict_mem measurableSet_phys_aux)
  have hZsupp : ∀ᵐ q ∂u.ζ, q ∈ freeSupport x.D :=
    ae_mono (hsub.trans (hη3.trans Measure.restrict_le_self))
      (Measure.support_mem_ae (μ := freeMeasure x.D))
  have hZdom : ∀ᵐ q ∂u.ζ, q ∈ Ioo (0:Level) 1 ∩ freeSupport x.D :=
    (hZphys.and hZsupp).mono fun q hq => ⟨phys_mem_Ioo_aux hq.1, hq.2⟩
  have hZcoarse : ∀ᵐ q ∂u.ζ, BandIntervalAxis.coordinate x.D .scalar q ∉ coarseDiscard x.U :=
    ae_mono hsub (hGoodη.mono fun q hq => hq.2)

  have hGeo := ((hJ u.j hcap.index).2 w.length hmd).2 u.ζ hsub
  have hXr : ∀ᵐ z ∂u.χ, u.o z ∈ scheduledRanks u.ζ x.r x.A x.d u.j :=
    ae_of_ae_map hV.growth.rankMeas.aemeasurable
      ((ae_restrict_mem (scheduledRanks_measurable (ζ := u.ζ) x.r x.A x.d u.j)).filter_mono
        (ae_mono hV.scheduled))
  have hShift : ∀ᵐ z ∂u.χ, ∀ c ∈ Icc (0:ℝ) (2 * upperRankShift x.r x.A x.d),
      u.o z + c ∈ Ioo 0 (u.ζ.real univ) :=
    hXr.mono fun z hz c hc => (goodRanks_shift hz).1 c hc
  have hGz := ae_of_ae_map hV.growth.rankMeas.aemeasurable
    (hGeo.filter_mono (ae_mono hV.scheduled))

  have hCdfC : ∀ c ∈ Icc (0:ℝ) (2 * upperRankShift x.r x.A x.d),
      ∀ᵐ z ∂u.χ, rankMark u.ζ c (u.o z) ∈ cdfBand x.D x.i := fun c hc =>
    rankMark_list_ae hV.growth.rankMeas hV.growth.rankDom (hShift.mono fun z hz => hz c hc) hZcdf
  have hDomC : ∀ c ∈ Icc (0:ℝ) (2 * upperRankShift x.r x.A x.d),
      ∀ᵐ z ∂u.χ, rankMark u.ζ c (u.o z) ∈ Ioo (0:Level) 1 ∩ freeSupport x.D := fun c hc =>
    rankMark_list_ae hV.growth.rankMeas hV.growth.rankDom (hShift.mono fun z hz => hz c hc) hZdom
  have hCoC : ∀ c ∈ Icc (0:ℝ) (2 * upperRankShift x.r x.A x.d),
      ∀ᵐ z ∂u.χ, BandIntervalAxis.coordinate x.D .scalar (rankMark u.ζ c (u.o z)) ∉
        coarseDiscard x.U := fun c hc =>
    rankMark_list_ae hV.growth.rankMeas hV.growth.rankDom (hShift.mono fun z hz => hz c hc)
      hZcoarse
  have hqB : ∀ᵐ z ∂u.χ, u.q z ∈ cdfBand x.D x.i :=
    ae_of_ae_map hV.growth.markMeas.aemeasurable (hZcdf.filter_mono (ae_mono hV.growth.markDom))
  have hDomB : ∀ᵐ z ∂u.χ, ∀ b : Bool,
      rankMark u.ζ (upperChoiceShift x.r x.A w.length b) (u.o z) ∈
        Ioo (0:Level) 1 ∩ freeSupport x.D :=
    ae_all_iff.mpr fun b => hDomC _ (upperChoiceShift_mem hr hA hmd b)
  have hCdfB : ∀ᵐ z ∂u.χ, rankMark u.ζ (upperChoiceShift x.r x.A w.length true) (u.o z) ∈
      cdfBand x.D x.i := hCdfC _ (upperChoiceShift_mem hr hA hmd true)
  have hCoL : ∀ᵐ z ∂u.χ, BandIntervalAxis.coordinate x.D .scalar
      (rankMark u.ζ (upperChoiceShift x.r x.A w.length false) (u.o z)) ∉ coarseDiscard x.U :=
    hCoC _ (upperChoiceShift_mem hr hA hmd false)

  have hoff : ∀ i a, u.offsets w i = some a →
      a ∈ Icc (0:ℝ) (upperRankShift x.r x.A w.length / 2) := by
    intro i a ha
    unfold ShortRun.offsets at ha
    by_cases h1 : i.val < u.seed
    · by_cases h2 : (u.later && decide (i.val = 1)) = true
      · simp only [h1, h2, ↓reduceIte] at ha
        obtain rfl := Option.some.inj ha
        exact ⟨le_rfl, div_nonneg (upperRankShift_pos hr hA _).le (by norm_num)⟩
      · simp only [h1, h2, ↓reduceIte] at ha
        cases ha
    · simp only [h1, ↓reduceIte] at ha
      have hmem : a ∈ upperHistoryShifts x.r x.A w :=
        List.mem_reverse.mp (List.mem_of_getElem? ha)
      exact upperHistoryShifts_before hr hA hmem

  have hP1 : ∀ b, Measurable (u.p w.length b) ∧ u.χ.map (u.p w.length b) ≤ u.ζ := fun b =>
    ⟨(rankMark_measurable u.ζ _).comp hV.growth.rankMeas,
      rankMark_list_marginal hV.growth.rankMeas hV.growth.rankDom
        (hShift.mono fun z hz => hz _ (upperChoiceShift_mem hr hA hmd b))⟩
  refine ⟨hP1, hoff, ?_⟩
  have hl : 0 < upperRankShift x.r x.A w.length := upperRankShift_pos hr hA _
  have hcl : upperRankShift x.r x.A w.length ≤ 2 * upperRankShift x.r x.A x.d := by
    have := upperRankShift_mono hr.le hA.le hmd
    have := upperRankShift_pos hr hA x.d
    linarith
  have hc2 : 2 * upperRankShift x.r x.A w.length ≤ 2 * upperRankShift x.r x.A x.d := by
    have := upperRankShift_mono hr.le hA.le hmd
    linarith
  have hdpos : 0 < upperRankShift x.r x.A x.d := upperRankShift_pos hr hA _
  have hpf : ∀ z, u.p w.length false z =
      rankMark u.ζ (upperRankShift x.r x.A w.length) (u.o z) := by
    intro z
    simp [ShortRun.p, upperChoiceShift]
  have hvf : ∀ z, u.p w.length true z =
      rankMark u.ζ (2 * upperRankShift x.r x.A w.length) (u.o z) := by
    intro z
    simp [ShortRun.p, upperChoiceShift]
  have hcs0 : upperChoiceShift x.r x.A w.length false = upperRankShift x.r x.A w.length := by
    simp [upperChoiceShift]
  have hcs1 : upperChoiceShift x.r x.A w.length true = 2 * upperRankShift x.r x.A w.length := by
    simp [upperChoiceShift]
  filter_upwards [hGz, hV.spans, hMk, hShift, hqB, hCdfB, hCoL, hDomB] with z hgz hsp hmkz hsh
    hqz hvz hcoz hdomz
  have hI : ∀ c : ℝ, 0 ≤ c → c ≤ 2 * upperRankShift x.r x.A x.d →
      0 ≤ u.o z + c ∧ u.o z + c ≤ u.ζ.real univ := fun c h0 h1 =>
    ⟨(hsh c ⟨h0, h1⟩).1.le, (hsh c ⟨h0, h1⟩).2.le⟩
  obtain ⟨g1, g2, g3, g4⟩ := hgz 0 ⟨le_rfl, div_nonneg hl.le (by norm_num)⟩
  rw [hcs0] at hcoz
  rw [hcs1] at hvz
  have hqt : u.q z ≤ rankMark u.ζ 0 (u.o z) := hsp.1
  have hqt_r : (u.q z : ℝ) ≤ (rankMark u.ζ 0 (u.o z) : ℝ) := Subtype.coe_le_coe.mpr hqt
  have htp : rankMark u.ζ 0 (u.o z) ≤ rankMark u.ζ (upperRankShift x.r x.A w.length) (u.o z) :=
    rank_le_of_shift hl.le (hI _ hl.le hcl).2
  have hpu : rankMark u.ζ (upperRankShift x.r x.A w.length) (u.o z) ≤
      rankMark u.ζ (2 * upperRankShift x.r x.A w.length) (u.o z) :=
    rank_le_of_shift (by linarith) (hI _ (by linarith) hc2).2
  have hpv : u.p w.length false z < u.p w.length true z := by
    rw [hpf z, hvf z]
    exact rank_lt_of_gap hK0 hζK (hI _ hl.le hcl).1 (by linarith) (hI _ (by linarith) hc2).2

  have hPP : (u.t z : ℝ) - (u.q z : ℝ) ≤ rankWidth x.r x.A := hsp.2.1
  have hSP : (rankMark u.ζ (2 * upperRankShift x.r x.A w.length) (u.o z) : ℝ) -
      (rankMark u.ζ 0 (u.o z) : ℝ) ≤
      2 * upperGrowth x.A u.j * (2:ℝ) ^ w.length * upperRankShift x.r x.A w.length :=
    le_of_le_of_eq g3 (by ring)
  have hSS : BandIntervalAxis.coordinate x.D .scalar
      (rankMark u.ζ (2 * upperRankShift x.r x.A w.length) (u.o z)) -
      BandIntervalAxis.coordinate x.D .scalar (rankMark u.ζ 0 (u.o z)) ≤
      8 * upperGrowth x.A u.j * (2:ℝ) ^ w.length * upperRankShift x.r x.A w.length :=
    le_of_le_of_eq g4 (by ring)
  obtain ⟨hR1, hR2, hR3⟩ := upper_total_span (D := x.D) (b := x.i) (j := u.j) (i := w.length)
    hClock hr x.one hv0.le hv1 hqt htp hpu hqz hvz hPP hsp.2.2.1 hSP hSS
    (fun a b' hab => x.coarse _ hcoz a b' hab)

  have hbase : (∃ c, 0 ≤ c ∧ c < upperRankShift x.r x.A w.length ∧
      u.base w z = rankMark u.ζ c (u.o z)) ∨ u.base w z ≤ rankMark u.ζ 0 (u.o z) := by
    rcases w with _ | ⟨b, w'⟩
    · by_cases hlat : u.later
      · left
        refine ⟨0, le_rfl, hl, ?_⟩
        simp [ShortRun.base, ShortRun.last, hlat, rankHistoryMark]
      · right
        have e : u.base [] z = u.q z := by
          simp [ShortRun.base, ShortRun.last, hlat, rankHistoryMark]
        rw [e]
        exact hsp.1
    · left
      refine ⟨upperChoiceShift x.r x.A w'.length b, (upperChoiceShift_mem hr hA (le_refl _) b).1,
        ?_, ?_⟩
      · have h2 := upperRankShift_next hr.le hA.le (show w'.length < w'.length + 1 by omega)
        have h3 := upperRankShift_pos hr hA (w'.length + 1)
        have h4 := (upperChoiceShift_mem hr hA (le_refl w'.length) b).2
        show upperChoiceShift x.r x.A w'.length b < upperRankShift x.r x.A (w'.length + 1)
        linarith
      · simp [ShortRun.base, ShortRun.last, rankHistoryMark]
  have hbp : u.base w z < u.p w.length false z := by
    rw [hpf z]
    rcases hbase with ⟨c, hc0, hcl', hbc⟩ | hbq
    · rw [hbc]
      exact rank_lt_of_gap hK0 hζK (hI c hc0 (by linarith)).1 hcl' (hI _ hl.le hcl).2
    · exact lt_of_le_of_lt hbq (rank_lt_of_gap hK0 hζK (hI 0 le_rfl (by linarith)).1 hl
        (hI _ hl.le hcl).2)
  refine ⟨g2, hbp, hpv, fun i => ?_, ?_, ?_, ?_, fun b => ?_⟩
  · rcases hoi : u.offsets w i with _ | a
    · have hpi : u.past w z i = u.q z := by
        unfold ShortRun.past
        rw [hoi]
        rfl
      rw [hpi, hpf z, hvf z]
      exact ⟨g1.trans (mul_le_mul_of_nonneg_left (by linarith) hK0), hR1⟩
    · have hpi : u.past w z i = rankMark u.ζ a (u.o z) := by
        unfold ShortRun.past
        rw [hoi]
        rfl
      have ha := hoff i a hoi
      obtain ⟨ga1, -, -, -⟩ := hgz a ha
      have hta : rankMark u.ζ 0 (u.o z) ≤ rankMark u.ζ a (u.o z) :=
        rank_le_of_shift ha.1 (hI a ha.1 (by linarith [ha.2])).2
      have hqa : (u.q z : ℝ) ≤ (rankMark u.ζ a (u.o z) : ℝ) :=
        Subtype.coe_le_coe.mpr (hsp.1.trans hta)
      rw [hpi, hpf z, hvf z]
      exact ⟨ga1, by linarith⟩
  · rw [hvf z]
    exact hR1
  · rw [hvf z]
    exact hR2
  · rw [hvf z]
    exact hR3
  · cases b
    · exact mem_joint_upper_aux hmkz.1 hmkz.2.2 hbp.le (hdomz false)
    · exact mem_joint_upper_aux hmkz.1 hmkz.2.2 (hbp.trans hpv).le (hdomz true)

end SKSharp.Short.Proofs
