module
public import URankTranslate

@[expose] public section

open MeasureTheory Set SKUpper Filter
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open MeanBinTailsDeps

def clampedRank (ζ : Measure Level) (x : ℝ) := max 0 (min x (ζ.real univ))

def clampedQuantile (ζ : Measure Level) (x : ℝ) : ℝ :=
  restrictedQuantile ζ (clampedRank ζ x)

theorem clampedRank_mem (ζ : Measure Level) (x : ℝ) : clampedRank ζ x ∈ Icc 0 (ζ.real univ) :=
  ⟨le_max_left _ _,max_le measureReal_nonneg (min_le_right _ _)⟩

theorem clampedQuantile_mono {ζ : Measure Level} [IsFiniteMeasure ζ] :
    Monotone (clampedQuantile ζ) := by
  intro x y h
  exact quantile_monoOn (clampedRank_mem ζ x).2 (clampedRank_mem ζ y).2
    (max_le_max le_rfl (min_le_min_right _ h))

theorem clampedQuantile_eq {ζ : Measure Level} {x : ℝ} (hx : x ∈ Icc 0 (ζ.real univ)) :
    clampedQuantile ζ x = restrictedQuantile ζ x := by
  unfold clampedQuantile clampedRank
  rw [min_eq_left hx.2,max_eq_right hx.1]

theorem clampedQuantile_range {ζ : Measure Level} [IsFiniteMeasure ζ] {b : Level}
    (hb : ∀ᵐ q ∂ζ, q ≤ b) :
    ∀ x, clampedQuantile ζ x ∈ Icc (0:ℝ) (b:ℝ) := by
  have hB : below ζ b = ζ.real univ := by
    have h : {q : Level | (q:ℝ) ≤ b} =ᵐ[ζ] (univ : Set Level) :=
      hb.mono fun q hq => propext ⟨fun _ => mem_univ q,fun _ => hq⟩
    exact congrArg ENNReal.toReal (measure_congr h)
  intro x
  exact ⟨(restrictedQuantile ζ (clampedRank ζ x)).prop.1,
    (restrictedQuantile_le_iff ζ (clampedRank_mem ζ x).2 b.prop).mpr
      (hB.symm ▸ (clampedRank_mem ζ x).2)⟩

def rankDiscard (ζ : Measure Level) (d : ℕ) (sh : ℕ → ℝ) (P : ℝ) : Set ℝ :=
  ⋃ j ∈ Finset.range d, badShift (clampedQuantile ζ) (sh j) (P*(2:ℝ)^j)

def goodRanks (ζ : Measure Level) (d : ℕ) (sh : ℕ → ℝ) (P L : ℝ) : Set ℝ :=
  Ioo 0 (ζ.real univ-L) \ rankDiscard ζ d sh P

def goodRankMeasure (ζ : Measure Level) (d : ℕ) (sh : ℕ → ℝ) (P L : ℝ) : Measure ℝ :=
  volume.restrict (goodRanks ζ d sh P L)

theorem goodRanks_measurable {ζ : Measure Level} [IsFiniteMeasure ζ] (d : ℕ)
    (sh : ℕ → ℝ) (P L : ℝ) : MeasurableSet (goodRanks ζ d sh P L) := by
  apply measurableSet_Ioo.diff
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.iUnion
  intro _
  exact measurableSet_le measurable_const (((clampedQuantile_mono (ζ:=ζ)).measurable.comp
    (measurable_id.add_const _)).sub (clampedQuantile_mono (ζ:=ζ)).measurable)

theorem goodRankMeasure_lt {ζ : Measure Level} {d : ℕ} {sh : ℕ → ℝ} {P L : ℝ} (hL : 0 ≤ L) :
    goodRankMeasure ζ d sh P L ≤ volume.restrict (Ioo 0 (ζ.real univ)) :=
  Measure.restrict_mono_set _ (sdiff_subset.trans (Ioo_subset_Ioo le_rfl (sub_le_self _ hL)))

theorem goodRankMeasure_finite {ζ : Measure Level} (d : ℕ) (sh : ℕ → ℝ) (P L : ℝ) (hL : 0 ≤ L) :
    IsFiniteMeasure (goodRankMeasure ζ d sh P L) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 (ζ.real univ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  exact isFiniteMeasure_of_le _ (goodRankMeasure_lt hL)

theorem goodRanks_shift {ζ : Measure Level} [IsFiniteMeasure ζ]
    {d : ℕ} {sh : ℕ → ℝ} {P L x : ℝ} (hx : x ∈ goodRanks ζ d sh P L) :
    (∀ u ∈ Icc 0 L, x+u ∈ Ioo 0 (ζ.real univ)) ∧
    ∀ j < d, 0 ≤ sh j → sh j ≤ L →
      (rankMark ζ (sh j) x:ℝ)-(rankMark ζ 0 x:ℝ) ≤ P*(2:ℝ)^j*sh j := by
  have hr (u) (hu : u ∈ Icc 0 L) : x+u ∈ Ioo 0 (ζ.real univ) :=
    ⟨add_pos_of_pos_of_nonneg hx.1.1 hu.1,by linarith only [hx.1.2,hu.2]⟩
  refine ⟨hr,?_⟩
  intro j hj h₀ h₁
  have hn : x ∉ badShift (clampedQuantile ζ) (sh j) (P*(2:ℝ)^j) :=
    fun hh => hx.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_range.mpr hj,hh⟩⟩)
  have hu := Ioo_subset_Icc_self (hr (sh j) ⟨h₀,h₁⟩)
  have hx' := Ioo_subset_Icc_self (hr 0 ⟨le_rfl,h₀.trans h₁⟩)
  have hGood : clampedQuantile ζ (x+sh j)-clampedQuantile ζ x < P*(2:ℝ)^j*sh j := lt_of_not_ge hn
  rw [clampedQuantile_eq hu,clampedQuantile_eq (by simpa only [add_zero] using hx')] at hGood
  simpa only [rankMark,add_zero] using hGood.le

set_option maxHeartbeats 1000000 in
theorem goodRanks_discard_le {ζ : Measure Level} [IsFiniteMeasure ζ]
    {b : Level} (hb : ∀ᵐ q ∂ζ, q ≤ b) {d : ℕ} {sh : ℕ → ℝ} (hsh : ∀ j, 0 < sh j)
    {P L : ℝ} (hP : 0 < P) (hL : 0 ≤ L) :
    (volume.restrict (Ioo 0 (ζ.real univ))).real (goodRanks ζ d sh P L)ᶜ ≤ L+2*((b:ℝ)/P) := by
  let M := ζ.real univ
  let μ := volume.restrict (Ioo 0 M)
  let A := (Ioo 0 (M-L))ᶜ
  let B := rankDiscard ζ d sh P
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hA : μ.real A ≤ L := by
    dsimp only [μ]
    rw [measureReal_restrict_apply measurableSet_Ioo.compl]
    have hs : A ∩ Ioo (0:ℝ) M ⊆ Icc (M-L) M := by
      intro x hx
      exact ⟨le_of_not_gt (fun hh => hx.1 ⟨hx.2.1,hh⟩),hx.2.2.le⟩
    exact (measureReal_mono hs measure_Icc_lt_top.ne).trans_eq (by
      rw [measureReal_def,Real.volume_Icc,sub_sub_cancel,ENNReal.toReal_ofReal hL])
  have hB : μ.real B ≤ 2*((b:ℝ)/P) := by
    have ht := allShifts (clampedQuantile_mono (ζ:=ζ))
      (clampedQuantile_range hb) (show (0:ℝ) ≤ M from measureReal_nonneg) d sh hsh hP
    have hmu : μ ≤ volume.restrict (Ioc 0 M) := Measure.restrict_mono_set _ Ioo_subset_Ioc_self
    have hMono : μ.real B ≤ (volume.restrict (Ioc 0 M)).real B :=
      ENNReal.toReal_mono (measure_ne_top _ _) (hmu B)
    exact hMono.trans (by simpa only [B,rankDiscard,sub_zero] using ht)
  have h : (goodRanks ζ d sh P L)ᶜ = A ∪ B := by
    unfold goodRanks A B
    rw [Set.compl_sdiff,union_comm]
  rw [h]
  exact (measureReal_union_le _ _).trans (add_le_add hA hB)

end
end SKSharp.UpperFlank
