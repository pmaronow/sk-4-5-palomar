module

public import SKPortable.RankAverages

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace SKPortable

private lemma rank_open_variation_sum_le (f : ℝ → ℝ) :
    ∀ (n : ℕ) (a b : Fin n → ℝ), (∀ i j, i < j → b i ≤ a j) →
      (∑ i, eVariationOn f (Ioo (a i) (b i))) ≤
        eVariationOn f (⋃ i, Ioo (a i) (b i)) := by
  intro n
  induction n with
  | zero => intro a b hsep; simp
  | succ n ih =>
      intro a b hsep
      let U : Set ℝ := ⋃ i : Fin n, Ioo (a i.succ) (b i.succ)
      have htail := ih (fun i => a i.succ) (fun i => b i.succ)
        (fun i j hij => hsep i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
      have horder : ∀ x ∈ U, ∀ y ∈ Ioo (a 0) (b 0), y ≤ x := by
        intro x hx y hy
        simp only [U, mem_iUnion] at hx
        obtain ⟨i, hxi⟩ := hx
        exact (le_of_lt hy.2).trans (hsep 0 i.succ (by simp)) |>.trans (le_of_lt hxi.1)
      have hU : (⋃ i : Fin (n + 1), Ioo (a i) (b i)) =
          Ioo (a 0) (b 0) ∪ U := by
        ext x
        constructor
        · intro hx
          rw [Set.mem_iUnion] at hx
          change ∃ i : Fin (n + 1), x ∈ Ioo (a i) (b i) at hx
          rcases hx with ⟨i, hx⟩
          rcases i with ⟨i, hi⟩
          by_cases hz : i = 0
          · subst i
            left
            simpa using hx
          · right
            have hpos : 0 < i := Nat.pos_of_ne_zero hz
            change x ∈ ⋃ j : Fin n, Ioo (a j.succ) (b j.succ)
            rw [Set.mem_iUnion]
            refine ⟨⟨i - 1, by omega⟩, ?_⟩
            have hs : (⟨i - 1, by omega⟩ : Fin n).succ = ⟨i, hi⟩ := by
              apply Fin.ext
              simp
              omega
            simpa [hs] using hx
        · intro hx
          rcases hx with hx | hx
          · exact Set.mem_iUnion.2 ⟨0, hx⟩
          · change x ∈ ⋃ i : Fin n, Ioo (a i.succ) (b i.succ) at hx
            obtain ⟨i, hx⟩ := Set.mem_iUnion.1 hx
            exact Set.mem_iUnion.2 ⟨i.succ, hx⟩
      calc
        (∑ i : Fin (n + 1), eVariationOn f (Ioo (a i) (b i)))
            = eVariationOn f (Ioo (a 0) (b 0)) +
                ∑ i : Fin n, eVariationOn f (Ioo (a i.succ) (b i.succ)) := by
                  rw [Fin.sum_univ_succ]
        _ ≤ eVariationOn f (Ioo (a 0) (b 0)) + eVariationOn f U := add_le_add le_rfl htail
        _ ≤ eVariationOn f (Ioo (a 0) (b 0) ∪ U) :=
              eVariationOn.add_le_union f (fun x hx y hy => horder y hy x hx)
        _ = eVariationOn f (⋃ i : Fin (n + 1), Ioo (a i) (b i)) := by rw [hU]

private lemma rankCellMean_near_point (f : ℝ → ℝ) (a b l r c : ℝ)
    (hsub : Ioo l r ⊆ Ioo a b) (hc : c ∈ Ioo a b) (hlr : l < r)
    (hf : IntegrableOn f (Ioo l r)) (hvar : BoundedVariationOn f (Ioo a b)) :
    |rankCellMean f l r - f c| ≤ (eVariationOn f (Ioo a b)).toReal := by
  let C := (eVariationOn f (Ioo a b)).toReal
  have hfinite : volume (Ioo l r) < ∞ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hmeasure : volume.real (Ioo l r) = r - l := by
    simp [sub_nonneg.mpr hlr.le]
  have hconst : IntegrableOn (fun _ : ℝ => f c) (Ioo l r) :=
    integrableOn_const (ne_of_lt hfinite)
  have hdiff : IntegrableOn (fun x => f x - f c) (Ioo l r) := hf.sub hconst
  have hpoint : ∀ x ∈ Ioo l r, ‖f x - f c‖ ≤ C := by
    intro x hx
    have hd := hvar.dist_le (hsub hx) hc
    simpa [C, Real.dist_eq, Real.norm_eq_abs] using hd
  have hbound := norm_setIntegral_le_of_norm_le_const (μ := volume) hfinite hpoint
  have hident : (∫ x in Ioo l r, (f x - f c)) =
      (∫ x in Ioo l r, f x) - (r - l) * f c := by
    calc
      (∫ x in Ioo l r, (f x - f c)) =
          (∫ x in Ioo l r, f x) - (∫ x in Ioo l r, f c) := integral_sub hf hconst
      _ = (∫ x in Ioo l r, f x) - (r - l) * f c := by
        rw [setIntegral_const, smul_eq_mul, hmeasure]
  have hmean : rankCellMean f l r - f c =
      (∫ x in Ioo l r, (f x - f c)) / (r - l) := by
    rw [rankCellMean, hident]
    field_simp [ne_of_gt (sub_pos.mpr hlr)]
  have habs : |∫ x in Ioo l r, (f x - f c)| ≤ C * (r - l) := by
    simpa [Real.norm_eq_abs, hmeasure, C] using hbound
  rw [hmean, abs_div, abs_of_pos (sub_pos.mpr hlr)]
  calc
    |∫ x in Ioo l r, (f x - f c)| / (r - l) ≤ (C * (r - l)) / (r - l) :=
      div_le_div_of_nonneg_right habs (le_of_lt (sub_pos.mpr hlr))
    _ = C := by field_simp [ne_of_gt (sub_pos.mpr hlr)]

private lemma rankCellContrast_le_variation (f : ℝ → ℝ) (a b : ℝ)
    (hlt : a < b) (hf : IntegrableOn f (Ioo a b))
    (hvar : BoundedVariationOn f (Ioo a b)) :
    |(rankCellMean f a ((a + b) / 2) - rankCellMean f ((a + b) / 2) b) / 2| ≤
      (eVariationOn f (Ioo a b)).toReal := by
  let m := (a + b) / 2
  have hleft : a < m := by dsimp [m]; linarith
  have hright : m < b := by dsimp [m]; linarith
  have hm : m ∈ Ioo a b := ⟨hleft, hright⟩
  have hfl : IntegrableOn f (Ioo a m) := hf.mono_set (Ioo_subset_Ioo le_rfl hright.le)
  have hfr : IntegrableOn f (Ioo m b) := hf.mono_set (Ioo_subset_Ioo hleft.le le_rfl)
  have hml := rankCellMean_near_point f a b a m m
    (Ioo_subset_Ioo le_rfl hright.le) hm hleft hfl hvar
  have hmr := rankCellMean_near_point f a b m b m
    (Ioo_subset_Ioo hleft.le le_rfl) hm hright hfr hvar
  have hsum : |(rankCellMean f a m - f m) - (rankCellMean f m b - f m)| ≤
      2 * (eVariationOn f (Ioo a b)).toReal := by
    calc
      |(rankCellMean f a m - f m) - (rankCellMean f m b - f m)| ≤
          |rankCellMean f a m - f m| + |rankCellMean f m b - f m| := abs_sub _ _
      _ ≤ (eVariationOn f (Ioo a b)).toReal + (eVariationOn f (Ioo a b)).toReal :=
          add_le_add hml hmr
      _ = 2 * (eVariationOn f (Ioo a b)).toReal := by ring
  have halg :
      (rankCellMean f a m - rankCellMean f m b) =
        (rankCellMean f a m - f m) - (rankCellMean f m b - f m) := by ring
  rw [halg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith

theorem W.K_II_rank_contrast_sum_8a5a02668d5f.main :
    RankContrastVariationSumStatement := by
  intro f D n a b hBV hcell hsep
  have hsumvar : (∑ i : Fin n, eVariationOn f (Ioo (a i) (b i))) ≤ eVariationOn f D := by
    apply (rank_open_variation_sum_le f n a b hsep).trans
    apply eVariationOn.mono f
    intro x hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨i, hxi⟩ := hx
    exact (hcell i).2.1 hxi
  have hlocal (i : Fin n) :
      |(rankCellMean f (a i) ((a i + b i) / 2) -
          rankCellMean f ((a i + b i) / 2) (b i)) / 2| ≤
        (eVariationOn f (Ioo (a i) (b i))).toReal := by
    exact rankCellContrast_le_variation f (a i) (b i) (hcell i).1 (hcell i).2.2
      (hBV.mono (hcell i).2.1)
  calc
    (∑ i : Fin n, |(rankCellMean f (a i) ((a i + b i) / 2) -
        rankCellMean f ((a i + b i) / 2) (b i)) / 2|) ≤
        ∑ i : Fin n, (eVariationOn f (Ioo (a i) (b i))).toReal :=
          Finset.sum_le_sum fun i _ => hlocal i
    _ = (∑ i : Fin n, eVariationOn f (Ioo (a i) (b i))).toReal := by
      exact (ENNReal.toReal_sum (s := Finset.univ)
        (f := fun i : Fin n => eVariationOn f (Ioo (a i) (b i)))
        (fun i _ => hBV.mono (hcell i).2.1)).symm
    _ ≤ (eVariationOn f D).toReal := ENNReal.toReal_mono hBV hsumvar
