module
public import SX.Short.Statements.Higher
public import UShortFullRank
public import UShortTrialRank

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper SKSharp UpperFlank SKSharp.History
open scoped Classical ENNReal

private theorem shortOccupationCore {s : ShortScope} {n : ℕ}
    (x : ShortCase s n) {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (hu : u.Valid) (f : ShortFrame x) (w : History.Word)
    (hw : w.length ≤ x.d) (k : ℕ) (hLocal : u.Local f w k) : u.Occupied w := by
  rcases hLocal with ⟨hMarks, hStage, hLaw, hMeas, hTwig, hMom⟩
  rcases hu.caps with ⟨b, hcap⟩
  rcases x.geometry with ⟨hA16, hClock, hMass, hTrim, hDensity, hFree,
      hBand, hScheduled⟩
  have hRreach : upperTotalSpan x.r x.A u.j w.length ≤ x.reach :=
    ((hScheduled u.j hcap.index).2 w.length hw).1
  have hRnonneg : 0 ≤ upperTotalSpan x.r x.A u.j w.length := by
    exact (upperTotalSpan_pos (radius_pos x.D.positiveSize)
      (lt_of_lt_of_le (by norm_num : (0:ℝ) < 16) hA16) u.j w.length).le

  have hStage' := hStage
  unfold ShortRun.Stage at hStage'
  rcases hStage' with ⟨hMarginal, hOffsets, hAE⟩

  have hWindow : ∀ᵐ z ∂u.χ,
      shortFreshWindow (u.upper w false z) (u.p w.length true z)
        (u.q z) (u.p w.length true z) := by
    filter_upwards [hAE] with z hz
    rcases hz with ⟨_, hBase, hPV, _, _, _, _, hDomain⟩
    have hDomFalse :
        (List.ofFn (u.past w z) ++ [u.p w.length false z]).Pairwise (· ≤ ·) ∧
          ∀ q ∈ List.ofFn (u.past w z) ++ [u.p w.length false z],
            q ∈ Ioo (0:Level) 1 ∩ freeSupport x.D := by
      simpa [jointDomain, ShortRun.upper] using hDomain false
    have hDomTrue :
        (List.ofFn (u.past w z) ++ [u.p w.length true z]).Pairwise (· ≤ ·) ∧
          ∀ q ∈ List.ofFn (u.past w z) ++ [u.p w.length true z],
            q ∈ Ioo (0:Level) 1 ∩ freeSupport x.D := by
      simpa [jointDomain, ShortRun.upper] using hDomain true
    have hseedPos : 0 < u.seed := by
      change 0 < (if u.mixed then 2 else 1)
      split <;> norm_num
    let i0 : Fin (u.len w) := ⟨0, by
      change 0 < w.length + u.seed
      omega⟩
    have hi0seed : i0.val < u.seed := by simpa [i0] using hseedPos
    have hoff0 : u.offsets w i0 = none := by
      simp [ShortRun.offsets, i0, hi0seed]
    have hq0 : u.past w z i0 = u.q z := by
      simp [ShortRun.past, hoff0, UpperFlank.rankHistoryMark]
    have hPastPair : (List.ofFn (u.past w z)).Pairwise (· ≤ ·) :=
      (List.pairwise_append.mp hDomFalse.1).1
    have hqPast : ∀ i : Fin (u.len w), u.q z ≤ u.past w z i := by
      intro i
      by_cases hi : i0 = i
      · have : i = i0 := hi.symm
        subst i
        rw [hq0]
      · have hi0 : 0 < i.val := by
          have hne : i.val ≠ 0 := by
            intro hzero
            apply hi
            apply Fin.ext
            simpa [i0] using hzero.symm
          omega
        have hp := (List.pairwise_ofFn.mp hPastPair)
          (show i0 < i by simpa [i0] using hi0)
        simpa [hq0] using hp
    have hqFalse : u.q z ≤ u.p w.length false z := by
      have hcross := (List.pairwise_append.mp hDomFalse.1).2.2
      have hp := hcross (u.past w z i0)
        (List.mem_ofFn.mpr ⟨i0, rfl⟩) (u.p w.length false z) (by simp)
      simpa [hq0] using hp
    refine ⟨hDomFalse.1, ?_, le_of_lt hPV, ?_, le_rfl⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
        have hmem := hDomFalse.2 _ (List.mem_append_left _ hq)
        exact ⟨hmem.1, hqPast i⟩
      · simp only [List.mem_singleton] at hq
        subst q
        have htail : u.p w.length false z ∈ List.ofFn (u.past w z) ++
            [u.p w.length false z] := by
          exact List.mem_append_right _ (by simp)
        exact ⟨(hDomFalse.2 _ htail).1, hqFalse⟩
    · have htail : u.p w.length true z ∈ List.ofFn (u.past w z) ++
          [u.p w.length true z] := by
        exact List.mem_append_right _ (by simp)
      exact (hDomTrue.2 _ htail).1

  have hηFree : x.η₀ ≤ freeMeasure x.D := hFree.trans Measure.restrict_le_self
  have hqDom : u.χ.map u.q ≤ freeMeasure x.D :=
    hu.growth.markDom.trans (hcap.sub.trans hηFree)
  have hρ : hardStart x.O.N ≤ x.O.ρ := by
    rw [x.time.1, x.time.2.2.1]
    exact x.hρ
  have hN : 2 ≤ x.D.N := by
    change 2 ≤ x.O.N
    rw [x.time.1]
    exact x.size
  have hρhalf : x.D.ρ ≤ 1/2 := by
    change x.O.ρ ≤ 1/2
    rw [x.time.2.2.1]
    exact x.ht
  obtain ⟨hzero, hcont⟩ := trial_full_rank_controls x.O x.D hρ hN hρhalf x.penalty
  have hθm : Measurable (fullFreeRank x.D) := fullFreeRank_measurable x.D
  have hθq : Measurable (fullFreeRank x.D ∘ u.q) := hθm.comp hu.growth.markMeas
  have hθDom : u.χ.map (fullFreeRank x.D ∘ u.q) ≤ volume := by
    calc
      u.χ.map (fullFreeRank x.D ∘ u.q) = (u.χ.map u.q).map (fullFreeRank x.D) :=
        (Measure.map_map hθm hu.growth.markMeas).symm
      _ ≤ (freeMeasure x.D).map (fullFreeRank x.D) :=
        Measure.map_mono hqDom hθm
      _ = freeRanks x.D.s := fullFreeRank_push x.D hzero hcont
      _ ≤ volume := Measure.restrict_le_self

  refine ⟨hWindow, ?_⟩
  intro y
  let R := upperTotalSpan x.r x.A u.j w.length
  let F : Set Z := {z | y ∈ Icc (u.q z) (u.p w.length true z)}
  let G : Set Z := {z | fullFreeRank x.D (u.q z) ∈
      Icc (cdf x.D y - x.D.s - R) (cdf x.D y - x.D.s)}
  have hcdfAE : ∀ᵐ z ∂u.χ,
      cdf x.D (u.p w.length true z) - cdf x.D (u.q z) ≤ R := by
    filter_upwards [hAE] with z hz
    rcases hz with ⟨_, _, _, _, _, _, h, _⟩
    exact h
  have hFG : F ≤ᵐ[u.χ] G := by
    filter_upwards [hcdfAE] with z hcdf hz
    change y ∈ Icc (u.q z) (u.p w.length true z) at hz
    have hmono := Paper.parisiCDF_monotone x.D.profile.val
    have h1 : cdf x.D (u.q z) ≤ cdf x.D y := hmono (by exact_mod_cast hz.1)
    have h2 : cdf x.D y ≤ cdf x.D (u.p w.length true z) :=
      hmono (by exact_mod_cast hz.2)
    have hmem : fullFreeRank x.D (u.q z) ∈
        Icc (cdf x.D y - x.D.s - R) (cdf x.D y - x.D.s) := by
      dsimp [fullFreeRank]
      constructor <;> linarith
    simpa [G] using hmem
  have hGm : MeasurableSet G := by
    dsimp [G]
    exact measurableSet_Icc.preimage hθq
  have hGmass : u.χ G ≤ ENNReal.ofReal R := by
    calc
      u.χ G = (u.χ.map (fullFreeRank x.D ∘ u.q))
          (Icc (cdf x.D y - x.D.s - R) (cdf x.D y - x.D.s)) :=
        (Measure.map_apply hθq measurableSet_Icc).symm
      _ ≤ volume (Icc (cdf x.D y - x.D.s - R) (cdf x.D y - x.D.s)) :=
        Measure.le_iff'.1 hθDom _
      _ = ENNReal.ofReal R := by
        rw [Real.volume_Icc]
        congr 1
        dsimp [R]
        ring
  have hFmass : u.χ F ≤ ENNReal.ofReal R := (measure_mono_ae hFG).trans hGmass
  have hFreal : u.χ.real F ≤ R := by
    calc
      u.χ.real F = (u.χ F).toReal := rfl
      _ ≤ (ENNReal.ofReal R).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFmass
      _ = R := ENNReal.toReal_ofReal hRnonneg
  calc
    u.χ.real F ≤ R := hFreal
    _ ≤ x.reach := hRreach
    _ ≤ 2 * x.reach := by
      have hreach : 0 ≤ x.reach := by
        change 0 ≤ x.r ^ (199 / 200 : ℝ)
        exact Real.rpow_nonneg (radius_pos x.D.positiveSize).le _
      linarith

public theorem ShortOccupation : SKSharp.ShortOccupationStatement := by
  unfold SKSharp.ShortOccupationStatement SKSharp.ShortThen
  intro Z hZ s a
  filter_upwards [Filter.eventually_ge_atTop (0:ℕ)] with k hk
  refine Filter.Eventually.of_forall fun n => ?_
  intro x hx u hu f w hw hLocal
  exact shortOccupationCore x u hu f w hw a hLocal

end SKSharp.Short.Proofs
