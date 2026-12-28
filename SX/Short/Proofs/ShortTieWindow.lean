module
public import SX.Short.Statements.TiesPair
public import WeakClock
public import Center
public import UWindowScale
public import URankTranslate
public import UPairBaseRank
public import USelectedHistory
public import UShortHistoryMarks
public import URankSchedule

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical Topology ENNReal

private theorem strict_of_clock_gap {D : Trial}
    (hm : StrictMono (varianceMap D)) {p q : Level} {δ : ℝ} (hδ : 0 < δ)
    (h : δ = (varianceMap D q : ℝ) - (varianceMap D p : ℝ)) : p < q := by
  rcases lt_trichotomy p q with h1 | h1 | h1
  · exact h1
  · exfalso
    subst h1
    have h0 : δ = 0 := by rw [h, sub_self]
    linarith
  · exfalso
    have h2 : (varianceMap D q : ℝ) < (varianceMap D p : ℝ) := by
      exact_mod_cast hm h1
    linarith

private theorem clockGap_eq_marks (D : Trial) (η : Measure Level) (r A : ℝ)
    (m : ℕ) (z : Level × Level) :
    SKSharp.shortClockGap D η (SKSharp.UpperFlank.pairRank η) r A m z =
      (varianceMap D (SKSharp.shortTieMark η r A z m true) : ℝ) -
        (varianceMap D (SKSharp.shortTieMark η r A z m false) : ℝ) := by
  simp [SKSharp.shortClockGap, SKSharp.shortTieMark, SKSharp.UpperFlank.upperChoiceShift]

private theorem marks_mem {D : Trial} {η : Measure Level} [IsFiniteMeasure η]
    {π χ : Measure (Level × Level)} {r A W : ℝ} {depth m : ℕ}
    (hr : 0 < r) (hA : 0 < A) (hdepth : 1 ≤ depth) (hm : m ≤ 1)
    (hη : ∀ᵐ q ∂η, q ∈ Ioo (0:Level) 1 ∩ freeSupport D)
    (hgeom : SKSharp.UpperFlank.SelectedHistoryGeometry η π χ r A W depth 0) (c : Bool) :
    ∀ᵐ z ∂χ, SKSharp.shortTieMark η r A z m c ∈ Ioo (0:Level) 1 ∩ freeSupport D := by
  have hs : SKSharp.UpperFlank.upperChoiceShift r A m c ∈
      Icc (0:ℝ) (2 * SKSharp.UpperFlank.upperRankShift r A depth) :=
    SKSharp.UpperFlank.upperChoiceShift_mem hr hA (by omega) c
  have hmap := (hgeom.rank_shift hs).2
  have key : ∀ᵐ z ∂χ, SKSharp.UpperFlank.rankMark η (SKSharp.UpperFlank.upperChoiceShift r A m c)
      (SKSharp.UpperFlank.pairRank η z) ∈ Ioo (0:Level) 1 ∩ freeSupport D :=
    ae_of_ae_map (p := fun y : Level => y ∈ Ioo (0:Level) 1 ∩ freeSupport D)
      ((SKSharp.UpperFlank.rankMark_measurable η _).comp hgeom.rankMeas).aemeasurable
      (hη.filter_mono (ae_mono hmap))
  exact key

public theorem ShortTieWindow : SKSharp.ShortTieWindowStatement := by
  unfold SKSharp.ShortTieWindowStatement
  intro d η _ π S B r A depth hr h16 hdepth H W χ hη hord hgeom hstart hshift
  have hA : (0:ℝ) < A := by linarith
  have hH : 0 < H := by
    show 0 < r * A ^ (1/250:ℝ)
    positivity
  have hW : 0 < W := by
    show 0 < r * A ^ (89/100:ℝ)
    positivity
  have hχπ : χ ≤ π :=
    SKSharp.UpperFlank.selectedPairList_le (χ := π) (SKSharp.UpperFlank.pairRank η) η r A depth 0
  have hfinπ : IsFiniteMeasure π := hord.finite
  have hfinχ : IsFiniteMeasure χ := ⟨(hχπ Set.univ).trans_lt (measure_lt_top _ _)⟩
  have hmono : StrictMono (varianceMap d.D) := by
    obtain ⟨_, _, _, _, hm, _⟩ := d.hc
    exact hm

  have hpairAE := hord.pair.filter_mono (ae_mono hχπ)
  have hEAE : ∀ᵐ z ∂χ, z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D :=
    ae_of_ae_map (p := fun y : Level => y ∈ Ioo (0:Level) 1 ∩ freeSupport d.D)
      measurable_snd.aemeasurable
      (hη.filter_mono (ae_mono ((Measure.map_mono hχπ measurable_snd).trans hord.earlier)))
  have hLlater : χ.map Prod.fst ≤ (2:ENNReal) • η :=
    (Measure.map_mono hχπ measurable_fst).trans hord.later
  have hLAE : ∀ᵐ z ∂χ, z.1 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D :=
    ae_of_ae_map (p := fun y : Level => y ∈ Ioo (0:Level) 1 ∩ freeSupport d.D)
      measurable_fst.aemeasurable
      ((Measure.ae_smul_measure hη (2:ENNReal)).filter_mono (ae_mono hLlater))
  have hm0t := marks_mem (m := 0) hr hA hdepth (by norm_num) hη hgeom true
  have hm0f := marks_mem (m := 0) hr hA hdepth (by norm_num) hη hgeom false
  have hm1t := marks_mem (m := 1) hr hA hdepth (by norm_num) hη hgeom true
  have hm1f := marks_mem (m := 1) hr hA hdepth (by norm_num) hη hgeom false
  have hfinal : ∀ᵐ z ∂χ, SKSharp.ShortTieWindow d.D η r A H z := by
    filter_upwards [hpairAE, hEAE, hLAE, hstart, hshift 0 (by norm_num),
      hshift 1 (by norm_num), hm0t, hm0f, hm1t, hm1f] with z hp hE hL hst hs0 hs1
      mk0t mk0f mk1t mk1f
    have hlt : z.2 < z.1 := hp.1
    have hVM : (varianceMap d.D z.1 : ℝ) - (varianceMap d.D z.2 : ℝ) ≤ H := hp.2.2.2.2.2.2.1
    have hst' : z.1 < SKSharp.shortTieMark η r A z 0 false ∧
        SKSharp.shortTieMark η r A z 0 true < SKSharp.shortTieMark η r A z 1 false := hst
    have hδ0 : 0 < SKSharp.shortClockGap d.D η (SKSharp.UpperFlank.pairRank η) r A 0 z :=
      lt_of_lt_of_le (SKSharp.UpperFlank.upperShift_pos hr hA 0) hs0
    have hδ1 : 0 < SKSharp.shortClockGap d.D η (SKSharp.UpperFlank.pairRank η) r A 1 z :=
      lt_of_lt_of_le (SKSharp.UpperFlank.upperShift_pos hr hA 1) hs1
    have heq0 := clockGap_eq_marks d.D η r A 0 z
    have heq1 := clockGap_eq_marks d.D η r A 1 z
    have lt0 : SKSharp.shortTieMark η r A z 0 false < SKSharp.shortTieMark η r A z 0 true :=
      strict_of_clock_gap hmono hδ0 heq0
    have lt1 : SKSharp.shortTieMark η r A z 1 false < SKSharp.shortTieMark η r A z 1 true :=
      strict_of_clock_gap hmono hδ1 heq1
    refine
      { earlier := hE
        later := hL
        pair := hlt
        span := ⟨sub_pos.mpr (by exact_mod_cast hmono hlt), hVM⟩
        marks := ?_
        first := ?_
        next := ?_
        gap := ?_ }
    · intro m hm c
      interval_cases m
      · cases c
        · exact mk0f
        · exact mk0t
      · cases c
        · exact mk1f
        · exact mk1t
    · intro c
      cases c
      · exact hst'.1
      · exact lt_trans hst'.1 lt0
    · intro c b
      cases c <;> cases b
      · exact lt_trans lt0 hst'.2
      · exact lt_trans (lt_trans lt0 hst'.2) lt1
      · exact hst'.2
      · exact lt_trans hst'.2 lt1
    · intro m hm
      interval_cases m
      · exact ⟨hδ0, heq0⟩
      · exact ⟨hδ1, heq1⟩
  exact ⟨hfinχ, hH, hW, hfinal⟩

end SKSharp.Short.Proofs
