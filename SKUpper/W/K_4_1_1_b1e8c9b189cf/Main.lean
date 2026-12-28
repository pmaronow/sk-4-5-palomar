module
public import SKUpper.Statements.I.HardTrialConstructionParts

public section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper

private theorem endpointWidth_pos (N : ℕ) (hN : 0 < N) : 0 < endpointWidth N := by
  unfold endpointWidth
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _

private theorem blockIndex_eq (O : Trial) (i : ℕ) (w : ℝ)
    (hw : w ∈ blockInterior O.N O.s i) : ⌊w / endpointWidth O.N⌋₊ = i := by
  have hW : 0 < endpointWidth O.N := endpointWidth_pos O.N O.positiveSize
  change blockLeft O.N i < w ∧ w < min (1 - O.s) (blockLeft O.N (i + 1)) at hw
  have ha : (i : ℝ) * endpointWidth O.N < w := by simpa [blockLeft] using hw.1
  have hb : w < ((i : ℝ) + 1) * endpointWidth O.N := by
    have hw' : w < blockLeft O.N (i + 1) := lt_of_lt_of_le hw.2 (min_le_right _ _)
    simpa [blockLeft, Nat.cast_add] using hw'
  have hi0 : 0 ≤ (i : ℝ) * endpointWidth O.N := mul_nonneg (Nat.cast_nonneg i) hW.le
  have hw0 : 0 ≤ w := by nlinarith [ha]
  apply (Nat.floor_eq_iff (div_nonneg hw0 hW.le)).2
  constructor
  · rw [le_div_iff₀ hW]
    nlinarith
  · rw [div_lt_iff₀ hW]
    nlinarith

private theorem freeQuantile_monotone (O : Trial) : Monotone (canonicalFreeRank O) := by
  intro u v huv
  change (freeQuantile O u : ℝ) ≤ (freeQuantile O v : ℝ)
  change QuantitativeFollowup.parisiQuantile O.profile.val (O.s + u) ≤
    QuantitativeFollowup.parisiQuantile O.profile.val (O.s + v)
  apply QuantitativeFollowup.parisiQuantile_monotone
  linarith

private theorem blockQuantile_lower (O : Trial) (i : ℕ) (w : ℝ)
    (hw : w ∈ blockInterior O.N O.s i) :
    (blockBounds O i).1 ≤ canonicalFreeRank O w := by
  let a := blockLeft O.N i
  let r := min (1 - O.s) (blockLeft O.N (i + 1))
  let E := Ioo a r
  let L := Ioo a w
  let q : ℝ → ℝ := canonicalFreeRank O
  have hwr : a < w ∧ w < r := hw
  have hLsub : L ⊆ E := by
    intro x hx
    exact ⟨hx.1, hx.2.trans hwr.2⟩
  have hμL : (volume.restrict E) L = volume L := by
    rw [Measure.restrict_apply (measurableSet_Ioo)]
    congr 1
    exact Set.inter_eq_left.mpr hLsub
  have hLpos : (volume.restrict E) L ≠ 0 := by
    rw [hμL, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hwr.1)).ne'
  have hqlo : Filter.IsBoundedUnder (· ≥ ·) (ae (volume.restrict E)) q := by
    apply Filter.isBoundedUnder_of
    exact ⟨0, fun x => (freeQuantile O x).property.1⟩
  have hess : ∀ᵐ x ∂volume.restrict E, essInf q (volume.restrict E) ≤ q x :=
    ae_essInf_le hqlo
  have hessL := ae_restrict_of_ae (s := L) hess
  obtain ⟨x, hxL, hxess⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hLpos hessL
  have hxq : q x ≤ q w := freeQuantile_monotone O (le_of_lt hxL.2)
  change essInf q (volume.restrict E) ≤ q w
  exact hxess.trans hxq

private theorem blockQuantile_upper (O : Trial) (i : ℕ) (w : ℝ)
    (hw : w ∈ blockInterior O.N O.s i) :
    canonicalFreeRank O w ≤ (blockBounds O i).2 := by
  let a := blockLeft O.N i
  let r := min (1 - O.s) (blockLeft O.N (i + 1))
  let E := Ioo a r
  let R := Ioo w r
  let q : ℝ → ℝ := canonicalFreeRank O
  have hwr : a < w ∧ w < r := hw
  have hRsub : R ⊆ E := by
    intro x hx
    exact ⟨hwr.1.trans hx.1, hx.2⟩
  have hμR : (volume.restrict E) R = volume R := by
    rw [Measure.restrict_apply (measurableSet_Ioo)]
    congr 1
    exact Set.inter_eq_left.mpr hRsub
  have hRpos : (volume.restrict E) R ≠ 0 := by
    rw [hμR, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hwr.2)).ne'
  have hqhi : Filter.IsBoundedUnder (· ≤ ·) (ae (volume.restrict E)) q := by
    apply Filter.isBoundedUnder_of
    exact ⟨1, fun x => (freeQuantile O x).property.2⟩
  have hess : ∀ᵐ x ∂volume.restrict E, q x ≤ essSup q (volume.restrict E) :=
    ae_le_essSup hqhi
  have hessR := ae_restrict_of_ae (s := R) hess
  obtain ⟨x, hxR, hxess⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hRpos hessR
  have hxq : q w ≤ q x := freeQuantile_monotone O (le_of_lt hxR.1)
  change q w ≤ essSup q (volume.restrict E)
  exact hxq.trans hxess

private theorem blockBounds_mem (O : Trial) (i : ℕ)
    (hE : (blockInterior O.N O.s i).Nonempty) :
    0 ≤ (blockBounds O i).1 ∧ (blockBounds O i).1 ≤ (blockBounds O i).2 ∧
      (blockBounds O i).2 ≤ 1 := by
  let E := blockInterior O.N O.s i
  let q : ℝ → ℝ := canonicalFreeRank O
  let μ := volume.restrict E
  have hwidth : blockLeft O.N i < min (1 - O.s) (blockLeft O.N (i + 1)) := by
    obtain ⟨x, hx⟩ := hE
    exact lt_trans hx.1 hx.2
  have hμval : μ univ = ENNReal.ofReal
      (min (1 - O.s) (blockLeft O.N (i + 1)) - blockLeft O.N i) := by
    simp only [μ, Measure.restrict_apply_univ]
    change volume (Ioo (blockLeft O.N i) (min (1 - O.s) (blockLeft O.N (i + 1)))) = _
    rw [Real.volume_Ioo]
  have hμ0 : μ ≠ 0 := by
    intro hz
    have hz' : μ univ = 0 := by simp [hz]
    rw [hμval] at hz'
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hwidth)).ne' hz'
  letI : (ae μ).NeBot := ae_neBot.mpr hμ0
  have hqlo : Filter.IsBoundedUnder (· ≥ ·) (ae μ) q := by
    apply Filter.isBoundedUnder_of
    exact ⟨0, fun x => (freeQuantile O x).property.1⟩
  have hqhi : Filter.IsBoundedUnder (· ≤ ·) (ae μ) q := by
    apply Filter.isBoundedUnder_of
    exact ⟨1, fun x => (freeQuantile O x).property.2⟩
  have hq_nonneg : (fun _ : ℝ => 0) ≤ᵐ[μ] q :=
    ae_restrict_of_forall_mem measurableSet_Ioo (fun x _ => (freeQuantile O x).property.1)
  have hq_le_one : q ≤ᵐ[μ] fun _ : ℝ => 1 :=
    ae_restrict_of_forall_mem measurableSet_Ioo (fun x _ => (freeQuantile O x).property.2)
  have hb1 : 0 ≤ essInf q μ :=
    le_essInf_of_ae_le 0 hq_nonneg hqhi.isCoboundedUnder_flip
  have hb2 : essSup q μ ≤ 1 :=
    essSup_le_of_ae_le 1 hq_le_one hqlo.isCoboundedUnder_flip
  obtain ⟨x, hx⟩ := hE
  have hb12 : essInf q μ ≤ essSup q μ :=
    (blockQuantile_lower O i x hx).trans (blockQuantile_upper O i x hx)
  exact ⟨by simpa [blockBounds, E, q, μ] using hb1,
    by simpa [blockBounds, E, q, μ] using hb12,
    by simpa [blockBounds, E, q, μ] using hb2⟩

private theorem hardBase_on_block (O : Trial) (i : ℕ) (w : ℝ)
    (hw : w ∈ blockInterior O.N O.s i) :
    hardBase O w =
      if increasingBlock O i then
        (blockBounds O i).1 + (w - blockLeft O.N i) / centerSlopeDenom O.N O.ρ +
          min (canonicalFreeRank O w - (blockBounds O i).1)
            ((blockBounds O i).2 - (blockBounds O i).1 -
              (blockRight O i - blockLeft O.N i) / centerSlopeDenom O.N O.ρ)
      else (blockBounds O i).1 := by
  unfold hardBase
  rw [blockIndex_eq O i w hw]
  simpa [blockRight, canonicalFreeRank, hw.1]

private theorem hardBase_at_left (O : Trial) (i : ℕ) :
    hardBase O (blockLeft O.N i) = (blockBounds O i).1 := by
  unfold hardBase
  rw [show ⌊blockLeft O.N i / endpointWidth O.N⌋₊ = i from by
    unfold blockLeft
    rw [mul_div_cancel_right₀ _ (ne_of_gt (endpointWidth_pos O.N O.positiveSize))]
    simp]
  simp [blockLeft]

private theorem hardBase_block_range (O : Trial) (i : ℕ) (w : ℝ)
    (hw : blockLeft O.N i ≤ w)
    (hr : w < blockRight O i)
    (hk : 0 < centerSlopeDenom O.N O.ρ) :
    (blockBounds O i).1 ≤ hardBase O w ∧ hardBase O w ≤ (blockBounds O i).2 := by
  by_cases hleft : w = blockLeft O.N i
  · rw [hleft, hardBase_at_left]
    have hlen : blockLeft O.N i < blockRight O i := hw.trans_lt hr
    have hE : (blockInterior O.N O.s i).Nonempty := by
      refine ⟨(blockLeft O.N i + blockRight O i) / 2, ?_⟩
      change blockLeft O.N i < (blockLeft O.N i + blockRight O i) / 2 ∧
        (blockLeft O.N i + blockRight O i) / 2 < blockRight O i
      constructor <;> nlinarith
    exact ⟨le_rfl, (blockBounds_mem O i hE).2.1⟩
  · have hw' : w ∈ blockInterior O.N O.s i := by
      change blockLeft O.N i < w ∧ w < blockRight O i
      exact ⟨lt_of_le_of_ne hw (Ne.symm hleft), hr⟩
    have hbmem := blockBounds_mem O i ⟨w, hw'⟩
    have hqlo := blockQuantile_lower O i w hw'
    have hqhi := blockQuantile_upper O i w hw'
    have heq := hardBase_on_block O i w hw'
    by_cases hinc : increasingBlock O i
    · rw [if_pos hinc] at heq
      rcases hinc with ⟨hlen, hramp⟩
      have hlenPos : blockLeft O.N i < blockRight O i := hlen
      have hδ : 0 ≤ (w - blockLeft O.N i) / centerSlopeDenom O.N O.ρ :=
        div_nonneg (sub_nonneg.mpr hw) hk.le
      have hδle : (w - blockLeft O.N i) / centerSlopeDenom O.N O.ρ ≤
          (blockRight O i - blockLeft O.N i) / centerSlopeDenom O.N O.ρ :=
        (div_le_div_of_nonneg_right (sub_le_sub_right hr.le (blockLeft O.N i)) hk.le)
      have hcap : 0 ≤ (blockBounds O i).2 - (blockBounds O i).1 -
          (blockRight O i - blockLeft O.N i) / centerSlopeDenom O.N O.ρ := by
        change (blockRight O i - blockLeft O.N i) / centerSlopeDenom O.N O.ρ ≤
          (blockBounds O i).2 - (blockBounds O i).1 at hramp
        linarith
      have hqdiff : 0 ≤ canonicalFreeRank O w - (blockBounds O i).1 := by linarith
      have hqdiffle : canonicalFreeRank O w - (blockBounds O i).1 ≤
          (blockBounds O i).2 - (blockBounds O i).1 := by linarith
      rw [heq]
      constructor
      · have hmin : 0 ≤ min (canonicalFreeRank O w - (blockBounds O i).1)
            ((blockBounds O i).2 - (blockBounds O i).1 -
              (blockRight O i - blockLeft O.N i) / centerSlopeDenom O.N O.ρ) :=
          le_min hqdiff hcap
        linarith
      · have hmin := min_le_right (canonicalFreeRank O w - (blockBounds O i).1)
          ((blockBounds O i).2 - (blockBounds O i).1 -
            (blockRight O i - blockLeft O.N i) / centerSlopeDenom O.N O.ρ)
        linarith
    · rw [if_neg hinc] at heq
      rw [heq]
      exact ⟨le_rfl, hbmem.2.1⟩

private theorem rank_in_block (O : Trial) (w : ℝ)
    (hw : w ∈ Ioo 0 (1 - O.s)) :
    blockLeft O.N ⌊w / endpointWidth O.N⌋₊ ≤ w ∧
      w < blockRight O ⌊w / endpointWidth O.N⌋₊ := by
  let i := ⌊w / endpointWidth O.N⌋₊
  have hW : 0 < endpointWidth O.N := endpointWidth_pos O.N O.positiveSize
  have hfloorlo : (i : ℝ) ≤ w / endpointWidth O.N :=
    Nat.floor_le (div_nonneg (le_of_lt hw.1) hW.le)
  have hlo : (i : ℝ) * endpointWidth O.N ≤ w := (le_div_iff₀ hW).mp hfloorlo
  have hfloorhi : w / endpointWidth O.N < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhi : w < ((i : ℝ) + 1) * endpointWidth O.N := (div_lt_iff₀ hW).mp hfloorhi
  constructor
  · simpa [i, blockLeft] using hlo
  · change w < min (1 - O.s) (blockLeft O.N (i + 1))
    apply lt_min hw.2
    simpa [i, blockLeft, Nat.cast_add] using hhi

private theorem hardBase_block_mono (O : Trial) (i : ℕ) (u v : ℝ)
    (hu : blockLeft O.N i ≤ u) (hv : v < blockRight O i) (huv : u ≤ v)
    (hk : 0 < centerSlopeDenom O.N O.ρ) : hardBase O u ≤ hardBase O v := by
  have hru : u < blockRight O i := lt_of_le_of_lt huv hv
  by_cases hleft : u = blockLeft O.N i
  · rw [hleft, hardBase_at_left]
    have hvlo : blockLeft O.N i ≤ v := (le_of_eq hleft.symm).trans huv
    exact (hardBase_block_range O i v hvlo hv hk).1
  · have hu' : u ∈ blockInterior O.N O.s i := by
      change blockLeft O.N i < u ∧ u < blockRight O i
      exact ⟨lt_of_le_of_ne hu (Ne.symm hleft), hru⟩
    by_cases hvleft : v = blockLeft O.N i
    · have : u = blockLeft O.N i := le_antisymm (le_trans huv (le_of_eq hvleft)) hu
      exact False.elim (hleft this)
    · have hv' : v ∈ blockInterior O.N O.s i := by
        change blockLeft O.N i < v ∧ v < blockRight O i
        exact ⟨lt_of_lt_of_le hu'.1 huv, hv⟩
      by_cases hinc : increasingBlock O i
      · have hequ := hardBase_on_block O i u hu'
        have heqv := hardBase_on_block O i v hv'
        rw [if_pos hinc] at hequ heqv
        rw [hequ, heqv]
        have hδ : (u - blockLeft O.N i) / centerSlopeDenom O.N O.ρ ≤
            (v - blockLeft O.N i) / centerSlopeDenom O.N O.ρ :=
          div_le_div_of_nonneg_right (sub_le_sub_right huv _) hk.le
        have hq : canonicalFreeRank O u - (blockBounds O i).1 ≤
            canonicalFreeRank O v - (blockBounds O i).1 :=
          sub_le_sub_right (freeQuantile_monotone O huv) _
        exact add_le_add (add_le_add le_rfl hδ) (min_le_min hq le_rfl)
      · have hequ := hardBase_on_block O i u hu'
        have heqv := hardBase_on_block O i v hv'
        rw [if_neg hinc] at hequ heqv
        rw [hequ, heqv]

private theorem blockBounds_order (O : Trial) (i j : ℕ) (hij : i < j)
    (hi : (blockInterior O.N O.s i).Nonempty)
    (hj : (blockInterior O.N O.s j).Nonempty) :
    (blockBounds O i).2 ≤ (blockBounds O j).1 := by
  let Ei := blockInterior O.N O.s i
  let Ej := blockInterior O.N O.s j
  let q : ℝ → ℝ := canonicalFreeRank O
  let μi := volume.restrict Ei
  let μj := volume.restrict Ej
  have hW : 0 < endpointWidth O.N := endpointWidth_pos O.N O.positiveSize
  have hqlo : Filter.IsBoundedUnder (· ≥ ·) (ae μi) q := by
    apply Filter.isBoundedUnder_of
    exact ⟨0, fun x => (freeQuantile O x).property.1⟩
  have hqhi : Filter.IsBoundedUnder (· ≤ ·) (ae μj) q := by
    apply Filter.isBoundedUnder_of
    exact ⟨1, fun x => (freeQuantile O x).property.2⟩
  have hleft : blockLeft O.N (i + 1) ≤ blockLeft O.N j := by
    unfold blockLeft
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.succ_le_iff.mpr hij)) hW.le
  have hEiwidth : blockLeft O.N i < min (1 - O.s) (blockLeft O.N (i + 1)) := by
    obtain ⟨x, hx⟩ := hi
    exact lt_trans hx.1 hx.2
  have hEjwidth : blockLeft O.N j < min (1 - O.s) (blockLeft O.N (j + 1)) := by
    obtain ⟨x, hx⟩ := hj
    exact lt_trans hx.1 hx.2
  have hμival : μi univ = ENNReal.ofReal
      (min (1 - O.s) (blockLeft O.N (i + 1)) - blockLeft O.N i) := by
    simp only [μi, Measure.restrict_apply_univ]
    change volume (Ioo (blockLeft O.N i) (min (1 - O.s) (blockLeft O.N (i + 1)))) = _
    rw [Real.volume_Ioo]
  have hμjval : μj univ = ENNReal.ofReal
      (min (1 - O.s) (blockLeft O.N (j + 1)) - blockLeft O.N j) := by
    simp only [μj, Measure.restrict_apply_univ]
    change volume (Ioo (blockLeft O.N j) (min (1 - O.s) (blockLeft O.N (j + 1)))) = _
    rw [Real.volume_Ioo]
  have hμi0 : μi ≠ 0 := by
    intro hz
    have hz' : μi univ = 0 := by simp [hz]
    rw [hμival] at hz'
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hEiwidth)).ne' hz'
  have hμj0 : μj ≠ 0 := by
    intro hz
    have hz' : μj univ = 0 := by simp [hz]
    rw [hμjval] at hz'
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hEjwidth)).ne' hz'
  letI : (ae μi).NeBot := ae_neBot.mpr hμi0
  letI : (ae μj).NeBot := ae_neBot.mpr hμj0
  have hxy : ∀ x ∈ Ei, ∀ y ∈ Ej, q x ≤ q y := by
    intro x hx y hy
    have hxright : x < blockRight O i := hx.2
    have hyleft : blockLeft O.N j < y := hy.1
    have hgap : blockRight O i ≤ blockLeft O.N (i + 1) := by
      exact min_le_right _ _
    have hby : blockRight O i < y := lt_of_le_of_lt (le_trans hgap hleft) hyleft
    exact freeQuantile_monotone O (le_of_lt (lt_trans hxright hby))
  have hqloSup : Filter.IsCoboundedUnder (· ≤ ·) (ae μi) q :=
    hqlo.isCoboundedUnder_flip
  have hess : ∀ y ∈ Ej, essSup q μi ≤ q y := by
    intro y hy
    apply essSup_le_of_ae_le (q y)
    exact ae_restrict_of_forall_mem measurableSet_Ioo (fun x hx => hxy x hx y hy)
  have hqhiInf : Filter.IsCoboundedUnder (· ≥ ·) (ae μj) q :=
    hqhi.isCoboundedUnder_flip
  have hessInf : (fun _ : ℝ => essSup q μi) ≤ᵐ[μj] q :=
    ae_restrict_of_forall_mem measurableSet_Ioo hess
  change essSup q μi ≤ essInf q μj
  exact le_essInf_of_ae_le (essSup q μi) hessInf hqhiInf

private theorem hardBase_monoOn (O : Trial) (hk : 0 < centerSlopeDenom O.N O.ρ) :
    MonotoneOn (hardBase O) (Ioo 0 (1 - O.s)) := by
  intro u hu v hv huv
  let i := ⌊u / endpointWidth O.N⌋₊
  let j := ⌊v / endpointWidth O.N⌋₊
  have hW : 0 < endpointWidth O.N := endpointWidth_pos O.N O.positiveSize
  have hidx : i ≤ j := Nat.floor_mono (div_le_div_of_nonneg_right huv hW.le)
  have huBlock := rank_in_block O u hu
  have hvBlock := rank_in_block O v hv
  have huBase := hardBase_block_range O i u (by simpa [i] using huBlock.1)
    (by simpa [i] using huBlock.2) hk
  have hvBase := hardBase_block_range O j v (by simpa [j] using hvBlock.1)
    (by simpa [j] using hvBlock.2) hk
  by_cases hij : i = j
  · have hvBlock' : v < blockRight O i := by
      have h' : v < blockRight O j := by simpa [j] using hvBlock.2
      rw [hij]
      exact h'
    exact hardBase_block_mono O i u v (by simpa [i] using huBlock.1)
      hvBlock' huv hk
  · have hij' : i < j := lt_of_le_of_ne hidx hij
    have hiE : (blockInterior O.N O.s i).Nonempty := by
      refine ⟨(blockLeft O.N i + blockRight O i) / 2, ?_⟩
      change blockLeft O.N i < (blockLeft O.N i + blockRight O i) / 2 ∧
        (blockLeft O.N i + blockRight O i) / 2 < blockRight O i
      have hlen : blockLeft O.N i < blockRight O i :=
        lt_of_le_of_lt (by simpa [i] using huBlock.1) (by simpa [i] using huBlock.2)
      constructor <;> nlinarith
    have hjE : (blockInterior O.N O.s j).Nonempty := by
      refine ⟨(blockLeft O.N j + blockRight O j) / 2, ?_⟩
      change blockLeft O.N j < (blockLeft O.N j + blockRight O j) / 2 ∧
        (blockLeft O.N j + blockRight O j) / 2 < blockRight O j
      have hlen : blockLeft O.N j < blockRight O j :=
        lt_of_le_of_lt (by simpa [j] using hvBlock.1) (by simpa [j] using hvBlock.2)
      constructor <;> nlinarith
    have horder := blockBounds_order O i j hij' hiE hjE
    exact huBase.2.trans (horder.trans hvBase.1)

private theorem hardBase_quantile_error (O : Trial) (i : ℕ) (w : ℝ)
    (hw : w ∈ blockInterior O.N O.s i)
    (hk : 0 < centerSlopeDenom O.N O.ρ) :
    |canonicalFreeRank O w - hardBase O w| ≤
      (blockRight O i - blockLeft O.N i) / centerSlopeDenom O.N O.ρ := by
  let b₁ := (blockBounds O i).1
  let b₂ := (blockBounds O i).2
  let δ := (w - blockLeft O.N i) / centerSlopeDenom O.N O.ρ
  let d := canonicalFreeRank O w - b₁
  let L := blockRight O i - blockLeft O.N i
  have hmem := blockBounds_mem O i ⟨w, hw⟩
  have hqlo := blockQuantile_lower O i w hw
  have hqhi := blockQuantile_upper O i w hw
  have hδ : 0 ≤ δ := by
    dsimp [δ]
    exact div_nonneg (sub_nonneg.mpr hw.1.le) hk.le
  have hδL : δ ≤ L / centerSlopeDenom O.N O.ρ := by
    dsimp [δ, L]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (le_of_lt hw.2) (blockLeft O.N i)) hk.le
  have hLnonneg : 0 ≤ L := sub_nonneg.mpr (le_of_lt (hw.1.trans hw.2))
  by_cases hinc : increasingBlock O i
  · have heq := hardBase_on_block O i w hw
    rw [if_pos hinc] at heq
    rcases hinc with ⟨hlen, hspan⟩
    have hspan' : L / centerSlopeDenom O.N O.ρ ≤ b₂ - b₁ := by
      simpa [L, b₁, b₂, blockRight] using hspan
    have hcap0 : 0 ≤ b₂ - b₁ - L / centerSlopeDenom O.N O.ρ := by
      linarith
    have hd0 : 0 ≤ d := by dsimp [d, b₁]; linarith
    have hdle : d ≤ b₂ - b₁ := by dsimp [d, b₁, b₂]; linarith
    have hrem : 0 ≤ d - min d (b₂ - b₁ - L / centerSlopeDenom O.N O.ρ) ∧
        d - min d (b₂ - b₁ - L / centerSlopeDenom O.N O.ρ) ≤
          L / centerSlopeDenom O.N O.ρ := by
      rcases le_total d (b₂ - b₁ - L / centerSlopeDenom O.N O.ρ) with h | h
      · rw [min_eq_left h]
        constructor
        · simp
        · linarith [div_nonneg hLnonneg hk.le]
      · rw [min_eq_right h]
        constructor
        · linarith
        · linarith [hspan']
    have heq' : canonicalFreeRank O w - hardBase O w =
        (d - min d (b₂ - b₁ - L / centerSlopeDenom O.N O.ρ)) - δ := by
      rw [heq]
      dsimp [b₁, b₂, d, δ, L]
      ring
    rw [abs_le]
    rw [heq']
    constructor <;> linarith [hrem.1, hrem.2, hδ, hδL]
  · have heq := hardBase_on_block O i w hw
    rw [if_neg hinc] at heq
    have hlen : blockLeft O.N i < blockRight O i := hw.1.trans hw.2
    have hnot : b₂ - b₁ < L / centerSlopeDenom O.N O.ρ := by
      have hn : ¬ (L / centerSlopeDenom O.N O.ρ ≤ b₂ - b₁) := by
        intro hh
        apply hinc
        exact ⟨hlen, by simpa [L, b₁, b₂, blockRight] using hh⟩
      exact lt_of_not_ge hn
    rw [heq]
    rw [abs_le]
    constructor
    · have hLk : 0 ≤ L / centerSlopeDenom O.N O.ρ := div_nonneg hLnonneg hk.le
      linarith [hqlo, hLk]
    · linarith [hqhi, hnot]

private theorem hardBase_measurable (O : Trial) : Measurable (hardBase O) := by
  let idx : ℝ → ℕ := fun w => ⌊w / endpointWidth O.N⌋₊
  let a : ℝ → ℝ := fun w => blockLeft O.N (idx w)
  let aNext : ℝ → ℝ := fun w => blockLeft O.N (idx w + 1)
  let b₁ : ℝ → ℝ := fun w => (blockBounds O (idx w)).1
  let b₂ : ℝ → ℝ := fun w => (blockBounds O (idx w)).2
  let cInc : ℕ → ℝ := fun i => if increasingBlock O i then 1 else 0
  let F : ℝ → ℝ := fun w =>
    if increasingBlock O (idx w) ∧ a w < w then
      b₁ w + (w - a w) / centerSlopeDenom O.N O.ρ +
        min (canonicalFreeRank O w - b₁ w)
          (b₂ w - b₁ w - (min (1 - O.s) (aNext w) - a w) /
            centerSlopeDenom O.N O.ρ)
    else b₁ w
  have hidx : Measurable idx :=
    Nat.measurable_floor.comp (measurable_id.div_const (endpointWidth O.N))
  have ha : Measurable a :=
    (measurable_of_countable (fun i : ℕ => blockLeft O.N i)).comp hidx
  have haNext : Measurable aNext :=
    (measurable_of_countable (fun i : ℕ => blockLeft O.N (i + 1))).comp hidx
  have hb₁ : Measurable b₁ :=
    (measurable_of_countable (fun i : ℕ => (blockBounds O i).1)).comp hidx
  have hb₂ : Measurable b₂ :=
    (measurable_of_countable (fun i : ℕ => (blockBounds O i).2)).comp hidx
  have hincVal : Measurable (fun w => cInc (idx w)) :=
    (measurable_of_countable cInc).comp hidx
  have hinc : MeasurableSet {w : ℝ | increasingBlock O (idx w)} := by
    have hset : {w : ℝ | increasingBlock O (idx w)} =
        (fun w => cInc (idx w)) ⁻¹' ({1} : Set ℝ) := by
      ext w
      simp [cInc]
    rw [hset]
    exact hincVal (measurableSet_singleton (1 : ℝ))
  have hcond : MeasurableSet {w : ℝ | increasingBlock O (idx w) ∧ a w < w} := by
    exact hinc.inter (measurableSet_lt ha measurable_id)
  have hq : Measurable (canonicalFreeRank O) :=
    continuous_subtype_val.measurable.comp
      (QuantitativeFollowup.parisiFreeQuantile_measurable O.profile.val O.s)
  have hlen : Measurable (fun w => min (1 - O.s) (aNext w) - a w) :=
    (measurable_const.min haNext).sub ha
  have hδ : Measurable (fun w => (w - a w) / centerSlopeDenom O.N O.ρ) :=
    (measurable_id.sub ha).div_const _
  have hcap : Measurable (fun w => b₂ w - b₁ w -
      (min (1 - O.s) (aNext w) - a w) / centerSlopeDenom O.N O.ρ) :=
    (hb₂.sub hb₁).sub (hlen.div_const _)
  have hincTerm : Measurable (fun w => min (canonicalFreeRank O w - b₁ w) (
      b₂ w - b₁ w - (min (1 - O.s) (aNext w) - a w) /
        centerSlopeDenom O.N O.ρ)) :=
    (hq.sub hb₁).min hcap
  have hformula : Measurable (fun w => b₁ w +
      (w - a w) / centerSlopeDenom O.N O.ρ +
      min (canonicalFreeRank O w - b₁ w) (b₂ w - b₁ w -
        (min (1 - O.s) (aNext w) - a w) / centerSlopeDenom O.N O.ρ)) :=
    (hb₁.add hδ).add hincTerm
  have hF : Measurable F := by
    exact Measurable.ite hcond hformula hb₁
  have hEq : hardBase O = F := by
    funext w
    simp [hardBase, F, idx, a, aNext, b₁, b₂, blockLeft, blockRight]
  rw [hEq]
  exact hF

private theorem hardBase_rankSlope_block (O : Trial) (i : ℕ)
    (hinc : increasingBlock O i) (hk : 0 < centerSlopeDenom O.N O.ρ) :
    RankSlope (hardBase O) (blockInterior O.N O.s i)
      (1 / centerSlopeDenom O.N O.ρ) := by
  intro u v hu hv huv
  have hequ := hardBase_on_block O i u hu
  have heqv := hardBase_on_block O i v hv
  rw [if_pos hinc] at hequ heqv
  have hδ : (1 / centerSlopeDenom O.N O.ρ) * (v - u) =
      (v - blockLeft O.N i) / centerSlopeDenom O.N O.ρ -
        (u - blockLeft O.N i) / centerSlopeDenom O.N O.ρ := by
    field_simp [ne_of_gt hk]
    ring
  have hmin : min (canonicalFreeRank O u - (blockBounds O i).1)
        ((blockBounds O i).2 - (blockBounds O i).1 -
          (blockRight O i - blockLeft O.N i) / centerSlopeDenom O.N O.ρ) ≤
      min (canonicalFreeRank O v - (blockBounds O i).1)
        ((blockBounds O i).2 - (blockBounds O i).1 -
          (blockRight O i - blockLeft O.N i) / centerSlopeDenom O.N O.ρ) :=
    min_le_min (sub_le_sub_right (freeQuantile_monotone O huv.le) _) le_rfl
  rw [hδ, hequ, heqv]
  linarith

private theorem hardStart_pos_aux (N : ℕ) (hN : 0 < N) : 0 < hardStart N := by
  unfold hardStart
  exact pow_pos (endpointWidth_pos N hN) 2

private theorem rampWeight_nonneg_aux (N : ℕ) : 0 ≤ rampWeight N := by
  unfold rampWeight
  exact Real.rpow_nonneg (Nat.cast_nonneg N) _

private theorem rampWeight_le_one_aux (N : ℕ) (hN : 1 ≤ N) : rampWeight N ≤ 1 := by
  unfold rampWeight
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)

private theorem bandScale_nonneg_aux (N : ℕ) (ρ : ℝ) (hN : 0 < N) (hρ : 0 < ρ) :
    0 ≤ bandScale N ρ := by
  unfold bandScale
  exact div_nonneg (hardStart_pos_aux N hN).le (by linarith)

private theorem radiusEq_aux (N : ℕ) (ρ : ℝ) :
    4 * endpointWidth N * bandScale N ρ = endpointWidth N / centerSlopeDenom N ρ := by
  unfold bandScale centerSlopeDenom
  rw [div_div_eq_mul_div]
  ring

private theorem hardCenter_eq_aux (O : Trial) (w : ℝ) :
    hardCenter O w = (1 - rampWeight O.N) * hardBase O w +
      rampWeight O.N * (1 / (1 - O.s)) * w := by
  unfold hardCenter rampedCenter
  ring

private theorem hardCenter_measurable_aux (O : Trial) : Measurable (hardCenter O) := by
  have hfun : hardCenter O = fun w : ℝ => (1 - rampWeight O.N) * hardBase O w +
      rampWeight O.N * (1 / (1 - O.s)) * w := by
    funext w
    exact hardCenter_eq_aux O w
  rw [hfun]
  exact ((hardBase_measurable O).const_mul _).add (measurable_id.const_mul _)

private theorem hardBase_unit_aux (O : Trial) (hk : 0 < centerSlopeDenom O.N O.ρ) (w : ℝ)
    (hw : w ∈ Ioo 0 (1 - O.s)) : 0 ≤ hardBase O w ∧ hardBase O w ≤ 1 := by
  have hr := rank_in_block O w hw
  have hne : (blockInterior O.N O.s ⌊w / endpointWidth O.N⌋₊).Nonempty :=
    Set.nonempty_Ioo.mpr (lt_of_le_of_lt hr.1 hr.2)
  have hb := blockBounds_mem O _ hne
  have hm := hardBase_block_range O ⌊w / endpointWidth O.N⌋₊ w hr.1 hr.2 hk
  exact ⟨hb.1.trans hm.1, hm.2.trans hb.2.2⟩

private theorem hardCenter_isCenter_aux (O : Trial) (hk : 0 < centerSlopeDenom O.N O.ρ)
    (hs : 0 < 1 - O.s) (hc0 : 0 ≤ rampWeight O.N) (hc1 : rampWeight O.N ≤ 1) :
    IsCenter O.s (hardCenter O) := by
  refine ⟨hardCenter_measurable_aux O, ?_, ?_⟩
  · intro u hu v hv huv
    have h1 : (1 - rampWeight O.N) * hardBase O u ≤ (1 - rampWeight O.N) * hardBase O v :=
      mul_le_mul_of_nonneg_left (hardBase_monoOn O hk hu hv huv) (by linarith)
    have ht : 0 ≤ rampWeight O.N * (1 / (1 - O.s)) :=
      mul_nonneg hc0 (one_div_pos.mpr hs).le
    have h2 : rampWeight O.N * (1 / (1 - O.s)) * u ≤ rampWeight O.N * (1 / (1 - O.s)) * v :=
      mul_le_mul_of_nonneg_left huv ht
    rw [hardCenter_eq_aux O u, hardCenter_eq_aux O v]
    linarith
  · intro w hw
    obtain ⟨hb0, hb1⟩ := hardBase_unit_aux O hk w hw
    have hx0 : 0 ≤ 1 / (1 - O.s) * w := mul_nonneg (one_div_pos.mpr hs).le hw.1.le
    have hx1 : 1 / (1 - O.s) * w ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hs]
      exact hw.2.le
    rw [Set.mem_Icc, hardCenter_eq_aux O w]
    have hc1' : (0:ℝ) ≤ 1 - rampWeight O.N := by linarith
    constructor
    · nlinarith [mul_nonneg hc1' hb0, mul_nonneg hc0 hx0]
    · nlinarith [mul_le_mul_of_nonneg_left hb1 hc1', mul_le_mul_of_nonneg_left hx1 hc0]

private theorem hardCenter_radius_aux (O : Trial) (hN : 0 < O.N)
    (hk : 0 < centerSlopeDenom O.N O.ρ) (hρ : 0 < O.ρ)
    (hs : 0 < 1 - O.s) (hc0 : 0 ≤ rampWeight O.N) (hc1 : rampWeight O.N ≤ 1) :
    CenterRadius O (hardCenter O) (hardRadius O.N O.ρ) := by
  have hT : 0 < endpointWidth O.N := endpointWidth_pos O.N hN
  have hBS := bandScale_nonneg_aux O.N O.ρ hN hρ
  refine ⟨?_, ?_⟩
  · unfold hardRadius
    have h4 : 0 ≤ 4 * endpointWidth O.N * bandScale O.N O.ρ :=
      mul_nonneg (mul_nonneg (by norm_num) hT.le) hBS
    linarith
  · unfold freeRanks
    have hnot : ∀ᵐ w ∂(volume : Measure ℝ), w ∉ Set.range (blockLeft O.N) :=
      measure_eq_zero_iff_ae_notMem.1 ((Set.countable_range (blockLeft O.N)).measure_zero volume)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hnot] with w hw hnw
    set i := ⌊w / endpointWidth O.N⌋₊ with hi
    have hr := rank_in_block O w hw
    have hlt : blockLeft O.N i < w :=
      lt_of_le_of_ne hr.1 (fun h => hnw ⟨i, h⟩)
    have hwI : w ∈ blockInterior O.N O.s i := by
      change blockLeft O.N i < w ∧ w < blockRight O i
      exact ⟨hlt, hr.2⟩
    have herr := hardBase_quantile_error O i w hwI hk
    obtain ⟨hlo, hhi⟩ := abs_le.mp herr
    have hLT : blockRight O i - blockLeft O.N i ≤ endpointWidth O.N := by
      have h1 : blockRight O i ≤ blockLeft O.N (i + 1) := min_le_right _ _
      have h2 : blockLeft O.N (i + 1) = blockLeft O.N i + endpointWidth O.N := by
        unfold blockLeft
        push_cast
        ring
      linarith
    have hM0 : 0 ≤ (blockRight O i - blockLeft O.N i) / centerSlopeDenom O.N O.ρ :=
      div_nonneg (by linarith) hk.le
    have hMR : (blockRight O i - blockLeft O.N i) / centerSlopeDenom O.N O.ρ ≤
        hardRadius O.N O.ρ - rampWeight O.N := by
      have h1 := div_le_div_of_nonneg_right hLT hk.le
      have h2 := radiusEq_aux O.N O.ρ
      unfold hardRadius
      linarith
    have hq0 : 0 ≤ canonicalFreeRank O w := (freeQuantile O w).property.1
    have hq1 : canonicalFreeRank O w ≤ 1 := (freeQuantile O w).property.2
    have hx0 : 0 ≤ 1 / (1 - O.s) * w := mul_nonneg (one_div_pos.mpr hs).le hw.1.le
    have hx1 : 1 / (1 - O.s) * w ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hs]
      exact hw.2.le
    have hA : (1 - rampWeight O.N) * (canonicalFreeRank O w - hardBase O w) ≤
        (1 - rampWeight O.N) * ((blockRight O i - blockLeft O.N i) / centerSlopeDenom O.N O.ρ) :=
      mul_le_mul_of_nonneg_left hhi (by linarith)
    have hB : (1 - rampWeight O.N) * (-((blockRight O i - blockLeft O.N i) /
        centerSlopeDenom O.N O.ρ)) ≤ (1 - rampWeight O.N) * (canonicalFreeRank O w - hardBase O w) :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have hC1 : rampWeight O.N * (canonicalFreeRank O w - 1 / (1 - O.s) * w) ≤
        rampWeight O.N * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    have hC2 : rampWeight O.N * (-1) ≤
        rampWeight O.N * (canonicalFreeRank O w - 1 / (1 - O.s) * w) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    have hD : 0 ≤ rampWeight O.N * ((blockRight O i - blockLeft O.N i) /
        centerSlopeDenom O.N O.ρ) := mul_nonneg hc0 hM0
    rw [hardCenter_eq_aux O w, abs_le]
    constructor <;> nlinarith

private theorem hardCenter_rankSlope_aux (O : Trial) (hk : 0 < centerSlopeDenom O.N O.ρ)
    (hc0 : 0 ≤ rampWeight O.N) (hc1 : rampWeight O.N ≤ 1) :
    RankSlope (hardCenter O) (Ioo 0 (1 - O.s)) (rampWeight O.N / (1 - O.s)) := by
  intro u v hu hv huv
  have hmono := hardBase_monoOn O hk hu hv huv.le
  have hp : 0 ≤ (1 - rampWeight O.N) * (hardBase O v - hardBase O u) :=
    mul_nonneg (by linarith) (by linarith)
  have e : rampWeight O.N / (1 - O.s) * (v - u) =
      rampWeight O.N * (1 / (1 - O.s)) * v - rampWeight O.N * (1 / (1 - O.s)) * u := by
    ring
  rw [hardCenter_eq_aux O u, hardCenter_eq_aux O v, e]
  linarith

private theorem hardCenter_blockSlope_aux (O : Trial) (i : ℕ)
    (hinc : increasingBlock O i) (hk : 0 < centerSlopeDenom O.N O.ρ)
    (hk1 : 1 ≤ centerSlopeDenom O.N O.ρ) (hs : 0 < 1 - O.s) (hs1 : 1 - O.s ≤ 1)
    (hc0 : 0 ≤ rampWeight O.N) (hc1 : rampWeight O.N ≤ 1) :
    RankSlope (hardCenter O) (blockInterior O.N O.s i) (1 / centerSlopeDenom O.N O.ρ) := by
  intro u v hu hv huv
  have hbs := hardBase_rankSlope_block O i hinc hk hu hv huv
  have hd : 0 ≤ v - u := by linarith
  have hsk : 1 / centerSlopeDenom O.N O.ρ ≤ 1 / (1 - O.s) :=
    one_div_le_one_div_of_le hs (by linarith)
  have h1 : (1 - rampWeight O.N) * (1 / centerSlopeDenom O.N O.ρ * (v - u)) ≤
      (1 - rampWeight O.N) * (hardBase O v - hardBase O u) :=
    mul_le_mul_of_nonneg_left hbs (by linarith)
  have h2 : rampWeight O.N * (1 / centerSlopeDenom O.N O.ρ) * (v - u) ≤
      rampWeight O.N * (1 / (1 - O.s)) * (v - u) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsk hc0) hd
  rw [hardCenter_eq_aux O u, hardCenter_eq_aux O v]
  linarith

private theorem hardCenter_blocks_aux (O : Trial) :
    ∀ i : ℕ, ∀ w ∈ blockInterior O.N O.s i,
      (blockBounds O i).1 ≤ canonicalFreeRank O w ∧
      canonicalFreeRank O w ≤ (blockBounds O i).2 ∧
      (constantParent O i → hardBase O w = (blockBounds O i).1) ∧
      (increasingBlock O i →
        hardBase O w = (blockBounds O i).1 + (w - blockLeft O.N i) / centerSlopeDenom O.N O.ρ +
          min (canonicalFreeRank O w - (blockBounds O i).1)
            ((blockBounds O i).2 - (blockBounds O i).1 -
              (blockRight O i - blockLeft O.N i) / centerSlopeDenom O.N O.ρ)) := by
  intro i w hw
  refine ⟨blockQuantile_lower O i w hw, blockQuantile_upper O i w hw, fun hcp => ?_, fun hinc => ?_⟩
  · rw [hardBase_on_block O i w hw, if_neg hcp.2]
  · rw [hardBase_on_block O i w hw, if_pos hinc]

public theorem W.K_4_1_1_b1e8c9b189cf.main : SKUpper.HardTrialCenterGeometryStatement := by
  unfold SKUpper.HardTrialCenterGeometryStatement
  intro O K _ hW _
  have hN : 0 < O.N := O.positiveSize
  have hS : 0 < hardStart O.N := hardStart_pos_aux O.N hN
  have hρS : hardStart O.N ≤ O.ρ := hW.2.2.1
  have hρ : 0 < O.ρ := lt_of_lt_of_le hS hρS
  have hk : 0 < centerSlopeDenom O.N O.ρ := by
    unfold centerSlopeDenom
    exact div_pos hρ hS
  have hk1 : 1 ≤ centerSlopeDenom O.N O.ρ := by
    unfold centerSlopeDenom
    rw [le_div_iff₀ hS]
    linarith
  have hs0 : 0 < O.s := O.floorRange.1
  have hsHalf : O.s ≤ 1 / 2 := O.floorRange.2
  have hs : 0 < 1 - O.s := by linarith
  have hs1 : 1 - O.s ≤ 1 := by linarith
  have hc0 := rampWeight_nonneg_aux O.N
  have hc1 := rampWeight_le_one_aux O.N hN
  exact ⟨hardCenter_isCenter_aux O hk hs hc0 hc1,
    hardCenter_radius_aux O hN hk hρ hs hc0 hc1,
    hardCenter_rankSlope_aux O hk hc0 hc1,
    hardCenter_blocks_aux O,
    fun i hinc => hardCenter_blockSlope_aux O i hinc hk hk1 hs hs1 hc0 hc1⟩

end SKUpper
