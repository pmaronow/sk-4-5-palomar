module
public import SX.Lower.Statements.Costs

namespace SKSharp.Lower.Proofs

open MeasureTheory Set
open scoped ENNReal

private theorem vol_cell (t L : ℝ) :
    volume (Ioc t (t + L)) = ENNReal.ofReal L := by
  rw [Real.volume_Ioc, add_sub_cancel_left]

private theorem restrict_cell_univ (t L : ℝ) :
    (volume.restrict (Ioc t (t + L))) univ = ENNReal.ofReal L := by
  rw [Measure.restrict_apply_univ, vol_cell]

private theorem cancel_left {L : ℝ} (hL : 0 < L) (x : ENNReal) :
    ENNReal.ofReal L⁻¹ * (x * ENNReal.ofReal L) = x := by
  rw [mul_comm x, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hL.le),
    inv_mul_cancel₀ hL.ne', ENNReal.ofReal_one, one_mul]

private theorem cancel_right {L : ℝ} (hL : 0 < L) (x : ENNReal) :
    ENNReal.ofReal L⁻¹ * (ENNReal.ofReal L * x) = x := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hL.le),
    inv_mul_cancel₀ hL.ne', ENNReal.ofReal_one, one_mul]

private theorem restrict_union_eq {ι : Type} (S : Finset ι) (t : ι → ℝ) (L : ℝ)
    (hdisj : Pairwise fun i j => Disjoint (Ioc (t i) (t i + L)) (Ioc (t j) (t j + L))) :
    volume.restrict (⋃ i ∈ S, Ioc (t i) (t i + L)) =
      ∑ i ∈ S, volume.restrict (Ioc (t i) (t i + L)) := by
  ext A hA
  have hd : (S : Set ι).PairwiseDisjoint (fun i => A ∩ Ioc (t i) (t i + L)) :=
    fun i _ j _ hij => Disjoint.mono inter_subset_right inter_subset_right (hdisj hij)
  have hm : ∀ i ∈ S, MeasurableSet (A ∩ Ioc (t i) (t i + L)) :=
    fun i _ => hA.inter measurableSet_Ioc
  rw [Measure.restrict_apply hA]
  calc volume (A ∩ ⋃ i ∈ S, Ioc (t i) (t i + L))
      = volume (⋃ i ∈ S, A ∩ Ioc (t i) (t i + L)) := by rw [Set.inter_iUnion₂]
    _ = ∑ i ∈ S, volume (A ∩ Ioc (t i) (t i + L)) := measure_biUnion_finset hd hm
    _ = ∑ i ∈ S, volume.restrict (Ioc (t i) (t i + L)) A :=
        Finset.sum_congr rfl fun i _ => (Measure.restrict_apply hA).symm
    _ = (∑ i ∈ S, volume.restrict (Ioc (t i) (t i + L))) A := by
        rw [Measure.finsetSum_apply]

private theorem square_apply {ι : Type} (S : Finset ι) (t : ι → ℝ) (L : ℝ) (A : Set (ℝ × ℝ)) :
    (∑ i ∈ S, ENNReal.ofReal L⁻¹ •
        ((volume.restrict (Ioc (t i) (t i + L))).prod (volume.restrict (Ioc (t i) (t i + L))))) A =
      ∑ i ∈ S, ENNReal.ofReal L⁻¹ *
        ((volume.restrict (Ioc (t i) (t i + L))).prod (volume.restrict (Ioc (t i) (t i + L)))) A := by
  rw [Measure.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Measure.smul_apply, smul_eq_mul]

private theorem square_finite {ι : Type} (S : Finset ι) (t : ι → ℝ) (L : ℝ) :
    IsFiniteMeasure (∑ i ∈ S, ENNReal.ofReal L⁻¹ •
        ((volume.restrict (Ioc (t i) (t i + L))).prod (volume.restrict (Ioc (t i) (t i + L))))) := by
  refine ⟨?_⟩
  rw [square_apply]
  refine ENNReal.sum_lt_top.2 fun i _ => ?_
  rw [← Set.univ_prod_univ, Measure.prod_prod, restrict_cell_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

private theorem cell_pair_good {ι : Type} (S : Finset ι) (t : ι → ℝ) (L : ℝ) {i : ι} (hi : i ∈ S)
    {z : ℝ × ℝ} (hz : z ∈ Ioc (t i) (t i + L) ×ˢ Ioc (t i) (t i + L)) :
    z.1 ∈ ⋃ i ∈ S, Ioc (t i) (t i + L) ∧ z.2 ∈ ⋃ i ∈ S, Ioc (t i) (t i + L) ∧
      |z.2 - z.1| ≤ L := by
  obtain ⟨h1, h2⟩ := hz
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  exact ⟨mem_iUnion₂.2 ⟨i, hi, ⟨a1, a2⟩⟩, mem_iUnion₂.2 ⟨i, hi, ⟨b1, b2⟩⟩,
    abs_le.2 ⟨by linarith, by linarith⟩⟩

private theorem square_supp {ι : Type} (S : Finset ι) (t : ι → ℝ) (L : ℝ) :
    ∀ᵐ z ∂(∑ i ∈ S, ENNReal.ofReal L⁻¹ •
        ((volume.restrict (Ioc (t i) (t i + L))).prod (volume.restrict (Ioc (t i) (t i + L))))),
      z.1 ∈ ⋃ i ∈ S, Ioc (t i) (t i + L) ∧ z.2 ∈ ⋃ i ∈ S, Ioc (t i) (t i + L) ∧
        |z.2 - z.1| ≤ L := by
  rw [ae_iff, square_apply]
  refine Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _ ?_
  rw [Measure.prod_restrict,
    Measure.restrict_apply' (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc)]
  refine measure_mono_null (fun z hz => ?_) measure_empty
  obtain ⟨hz1, hz2⟩ := hz
  simp only [Set.mem_ofPred_eq] at hz1
  exact False.elim (hz1 (cell_pair_good S t L hi hz2))

private theorem square_map_fst {ι : Type} (S : Finset ι) (t : ι → ℝ) (L : ℝ) (hL : 0 < L)
    (hdisj : Pairwise fun i j => Disjoint (Ioc (t i) (t i + L)) (Ioc (t j) (t j + L))) :
    (∑ i ∈ S, ENNReal.ofReal L⁻¹ •
        ((volume.restrict (Ioc (t i) (t i + L))).prod (volume.restrict (Ioc (t i) (t i + L))))).map
          Prod.fst = volume.restrict (⋃ i ∈ S, Ioc (t i) (t i + L)) := by
  rw [restrict_union_eq S t L hdisj]
  ext A hA
  have hpre : Prod.fst ⁻¹' A = A ×ˢ (univ : Set ℝ) := by ext z; simp
  rw [Measure.map_apply measurable_fst hA, hpre, square_apply, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.prod_prod, restrict_cell_univ, cancel_left hL]

private theorem square_map_snd {ι : Type} (S : Finset ι) (t : ι → ℝ) (L : ℝ) (hL : 0 < L)
    (hdisj : Pairwise fun i j => Disjoint (Ioc (t i) (t i + L)) (Ioc (t j) (t j + L))) :
    (∑ i ∈ S, ENNReal.ofReal L⁻¹ •
        ((volume.restrict (Ioc (t i) (t i + L))).prod (volume.restrict (Ioc (t i) (t i + L))))).map
          Prod.snd = volume.restrict (⋃ i ∈ S, Ioc (t i) (t i + L)) := by
  rw [restrict_union_eq S t L hdisj]
  ext A hA
  have hpre : Prod.snd ⁻¹' A = (univ : Set ℝ) ×ˢ A := by ext z; simp
  rw [Measure.map_apply measurable_snd hA, hpre, square_apply, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.prod_prod, restrict_cell_univ, cancel_right hL]

private theorem near_of_uIcc {t L q a b : ℝ} (ha : a ∈ Ioc t (t + L))
    (hb : b ∈ Ioc t (t + L)) (hq : q ∈ uIcc a b) : a ∈ Icc (q - L) (q + L) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  rcases Set.mem_uIcc.mp hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

private theorem pair_mass_le (t L q : ℝ) :
    ((volume.restrict (Ioc t (t + L))).prod (volume.restrict (Ioc t (t + L))))
        {z : ℝ × ℝ | q ∈ uIcc z.1 z.2} ≤
      (volume.restrict (Ioc t (t + L))) (Icc (q - L) (q + L)) * ENNReal.ofReal L := by
  rw [Measure.prod_restrict,
    Measure.restrict_apply' (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc)]
  calc (Measure.prod (volume : Measure ℝ) (volume : Measure ℝ))
        ({z : ℝ × ℝ | q ∈ uIcc z.1 z.2} ∩ (Ioc t (t + L) ×ˢ Ioc t (t + L)))
      ≤ (Measure.prod (volume : Measure ℝ) (volume : Measure ℝ))
        ((Icc (q - L) (q + L) ∩ Ioc t (t + L)) ×ˢ Ioc t (t + L)) := by
        apply measure_mono
        rintro ⟨a, b⟩ ⟨hq, ha, hb⟩
        exact ⟨⟨near_of_uIcc ha hb hq, ha⟩, hb⟩
    _ = volume (Icc (q - L) (q + L) ∩ Ioc t (t + L)) * volume (Ioc t (t + L)) :=
        Measure.prod_prod _ _
    _ = (volume.restrict (Ioc t (t + L))) (Icc (q - L) (q + L)) * ENNReal.ofReal L := by
        rw [Measure.restrict_apply measurableSet_Icc, vol_cell]

private theorem square_cross {ι : Type} (S : Finset ι) (t : ι → ℝ) (L : ℝ) (hL : 0 < L)
    (hdisj : Pairwise fun i j => Disjoint (Ioc (t i) (t i + L)) (Ioc (t j) (t j + L)))
    (q : ℝ) :
    (∑ i ∈ S, ENNReal.ofReal L⁻¹ •
        ((volume.restrict (Ioc (t i) (t i + L))).prod (volume.restrict (Ioc (t i) (t i + L))))).real
      {z : ℝ × ℝ | q ∈ uIcc z.1 z.2} ≤ 2 * L := by
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
  rw [square_apply]
  calc ∑ i ∈ S, ENNReal.ofReal L⁻¹ *
        ((volume.restrict (Ioc (t i) (t i + L))).prod (volume.restrict (Ioc (t i) (t i + L))))
          {z : ℝ × ℝ | q ∈ uIcc z.1 z.2}
      ≤ ∑ i ∈ S, volume.restrict (Ioc (t i) (t i + L)) (Icc (q - L) (q + L)) :=
        Finset.sum_le_sum fun i _ =>
          calc ENNReal.ofReal L⁻¹ *
                ((volume.restrict (Ioc (t i) (t i + L))).prod (volume.restrict (Ioc (t i) (t i + L))))
                  {z : ℝ × ℝ | q ∈ uIcc z.1 z.2}
              ≤ ENNReal.ofReal L⁻¹ * (volume.restrict (Ioc (t i) (t i + L)) (Icc (q - L) (q + L))
                  * ENNReal.ofReal L) :=
                mul_le_mul_of_nonneg_left (pair_mass_le (t i) L q) zero_le
            _ = volume.restrict (Ioc (t i) (t i + L)) (Icc (q - L) (q + L)) :=
                cancel_left hL _
    _ = (∑ i ∈ S, volume.restrict (Ioc (t i) (t i + L))) (Icc (q - L) (q + L)) := by
        rw [Measure.finsetSum_apply]
    _ = volume.restrict (⋃ i ∈ S, Ioc (t i) (t i + L)) (Icc (q - L) (q + L)) := by
        rw [restrict_union_eq S t L hdisj]
    _ ≤ volume (Icc (q - L) (q + L)) := Measure.restrict_apply_le _ _
    _ = ENNReal.ofReal (2 * L) := by
        rw [Real.volume_Icc]
        congr 1
        ring

private theorem shift_mass (R : Set ℝ) (u q : ℝ) (hu : 0 ≤ u) :
    (volume.restrict R).real {x : ℝ | q ∈ Icc x (x + u)} ≤ u := by
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal hu ?_
  calc (volume.restrict R) {x : ℝ | q ∈ Icc x (x + u)}
      ≤ volume {x : ℝ | q ∈ Icc x (x + u)} := Measure.restrict_apply_le _ _
    _ ≤ volume (Icc (q - u) q) :=
        measure_mono fun x (hx : q ∈ Icc x (x + u)) => ⟨by linarith [hx.2], hx.1⟩
    _ = ENNReal.ofReal u := by
        rw [Real.volume_Icc]
        congr 1
        ring

private theorem marg_integrable {ν : Measure (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ)
    {χ : Measure ℝ} (h : ν.map φ = χ) {g : ℝ → ℝ} (hg : Integrable g χ) :
    Integrable (fun z => g (φ z)) ν := by
  have hg' : AEStronglyMeasurable g (ν.map φ) := by
    rw [h]; exact hg.aestronglyMeasurable
  have hi : Integrable g (ν.map φ) := by rw [h]; exact hg
  exact (integrable_map_measure hg' hφ.aemeasurable).mp hi

private theorem marg_integral {ν : Measure (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ)
    {χ : Measure ℝ} (h : ν.map φ = χ) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g χ) :
    ∫ x, g x ∂χ = ∫ z, g (φ z) ∂ν := by
  have hg' : AEStronglyMeasurable g (ν.map φ) := by
    rw [h]; exact hg
  rw [← h]
  exact integral_map hφ.aemeasurable hg'

private theorem twice_of_marginals {ν : Measure (ℝ × ℝ)} {χ : Measure ℝ}
    (hfst : ν.map Prod.fst = χ) (hsnd : ν.map Prod.snd = χ) (f : ℝ → ℝ) (K : ℝ)
    (hf : Integrable f χ) (hK : ∫ x, |f x| ∂χ ≤ K) :
    Integrable (fun z : ℝ × ℝ => f z.2 - f z.1) ν ∧
      ∫ z, |f z.2 - f z.1| ∂ν ≤ K + K := by
  have i1 : Integrable (fun z : ℝ × ℝ => f z.1) ν := marg_integrable measurable_fst hfst hf
  have i2 : Integrable (fun z : ℝ × ℝ => f z.2) ν := marg_integrable measurable_snd hsnd hf
  have a1 : Integrable (fun z : ℝ × ℝ => |f z.1|) ν :=
    marg_integrable measurable_fst hfst hf.abs
  have a2 : Integrable (fun z : ℝ × ℝ => |f z.2|) ν :=
    marg_integrable measurable_snd hsnd hf.abs
  have e1 : ∫ z : ℝ × ℝ, |f z.1| ∂ν = ∫ x, |f x| ∂χ :=
    (marg_integral (g := fun x => |f x|) measurable_fst hfst hf.abs.aestronglyMeasurable).symm
  have e2 : ∫ z : ℝ × ℝ, |f z.2| ∂ν = ∫ x, |f x| ∂χ :=
    (marg_integral (g := fun x => |f x|) measurable_snd hsnd hf.abs.aestronglyMeasurable).symm
  refine ⟨i2.sub i1, ?_⟩
  calc ∫ z : ℝ × ℝ, |f z.2 - f z.1| ∂ν
      ≤ ∫ z : ℝ × ℝ, (|f z.2| + |f z.1|) ∂ν :=
        integral_mono (i2.sub i1).abs (a2.add a1) fun z => abs_sub _ _
    _ = (∫ z : ℝ × ℝ, |f z.2| ∂ν) + ∫ z : ℝ × ℝ, |f z.1| ∂ν := integral_add a2 a1
    _ ≤ K + K := by linarith

public theorem Square : SKSharp.Low.SquareStatement := by
  intro P X hT
  have hL : 0 < X.L := hT.length
  have hdisj : Pairwise fun i j : Fin X.m =>
      Disjoint (Ioc (X.t i) (X.t i + X.L)) (Ioc (X.t j) (X.t j + X.L)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Set.Ioc_disjoint_Ioc_of_le (by linarith [hT.ordered i j h])
    · exact (Set.Ioc_disjoint_Ioc_of_le (by linarith [hT.ordered j i h])).symm
  refine ⟨square_finite X.S X.t X.L, square_supp X.S X.t X.L,
    square_map_fst X.S X.t X.L hL hdisj, square_map_snd X.S X.t X.L hL hdisj,
    fun q => square_cross X.S X.t X.L hL hdisj q,
    fun u q hu => shift_mass X.region u q hu, ?_⟩
  intro f K hb
  obtain ⟨hf, hK⟩ := hb
  exact twice_of_marginals (square_map_fst X.S X.t X.L hL hdisj)
    (square_map_snd X.S X.t X.L hL hdisj) f K hf hK

end SKSharp.Lower.Proofs
