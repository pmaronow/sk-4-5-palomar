module
public import SX.Short.Statements.MeanHigh

open scoped Classical

namespace SKSharp.Short.Proofs

private theorem majorantConst {Z : Type*} [MeasurableSpace Z] {χ : MeasureTheory.Measure Z}
    [MeasureTheory.IsFiniteMeasure χ] (hm : χ.real Set.univ ≤ 1) {c : ℝ} (hc : 0 ≤ c) :
    SKSharp.Moving.Majorant χ (fun _ => c) c := by
  refine ⟨fun _ => c, MeasureTheory.integrable_const c, ?_,
    Filter.Eventually.of_forall fun _ => ⟨hc, le_rfl⟩⟩
  show ∫ _z, c ∂χ ≤ c
  rw [MeasureTheory.integral_const, smul_eq_mul]
  exact mul_le_of_le_one_left hc hm

private theorem majorantSum {Z I : Type*} [MeasurableSpace Z] {χ : MeasureTheory.Measure Z}
    (A : Finset I) (F : I → Z → ℝ) (C : I → ℝ)
    (h : ∀ i ∈ A, SKSharp.Moving.Majorant χ (F i) (C i)) :
    SKSharp.Moving.Majorant χ (fun z => ∑ i ∈ A, F i z) (∑ i ∈ A, C i) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, MeasureTheory.integrable_zero _ _ _, by simp,
      Filter.Eventually.of_forall fun _ => ⟨le_rfl, by simp⟩⟩
  | insert i A hi ih =>
    have e : (fun z => ∑ j ∈ insert i A, F j z) = F i + (fun z => ∑ j ∈ A, F j z) := by
      funext z
      simp only [Finset.sum_insert hi, Pi.add_apply]
    rw [e, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem splitVariance (s r k v : ℝ) :
    s * v + s⁻¹ * (9 * k * (s ^ 2 * v + r ^ 12)) =
      (1 + 9 * k) * s * v + 9 * k * r ^ 12 / s := by
  rcases eq_or_ne s 0 with h | h
  · simp [h]
  · have hs : s⁻¹ * s = 1 := inv_mul_cancel₀ h
    linear_combination (9 * k * s * v) * hs

public theorem MeanSections : SKSharp.Mean.SectionsStatement := by
  unfold SKSharp.Mean.SectionsStatement
  intro s n x f hBase a c ha R hmix _hreg i u k hblk hfar hthird
  unfold SKSharp.Mean.sections
  intro σ hσ
  obtain ⟨hmass, _, hae⟩ := hBase
  obtain ⟨_, hlive, _⟩ := hmix
  have : MeasureTheory.IsFiniteMeasure x.η₀ := x.finiteBase

  have hA1 : 1 ≤ x.A := x.one
  have hr0 : 0 ≤ x.r := by
    show 0 ≤ SKSharp.radius x.D.N
    unfold SKSharp.radius
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hstar : 0 ≤ x.star := by
    unfold SKSharp.ShortCase.star
    exact mul_nonneg hr0 (Real.rpow_nonneg (by linarith) _)
  have hρ : 0 < x.D.ρ := by
    have hh : 0 ≤ SKPortable.hardStart x.D.N := by
      unfold SKPortable.hardStart
      exact sq_nonneg _
    by_contra hneg
    have hneg' : x.D.ρ ≤ 0 := not_lt.mp hneg
    have hdiv : x.A ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg' hh
    linarith

  have hT : SKSharp.Heat.Sites.frozenReplicaTotal x.D R.tree (SKSharp.Mean.charged c R) σ 1 =
      ∑ j ∈ SKSharp.Mean.charged c R, SKSharp.replicaVariance x.D (σ (SKSharp.Mean.slot R j)) := by
    unfold SKSharp.Heat.Sites.frozenReplicaTotal
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr : j ∈ Finset.range a := by
      unfold SKSharp.Mean.charged at hj
      exact (Finset.mem_filter.mp hj).1
    unfold SKSharp.Heat.Sites.frozenReplicaCharge
    simp only [hlive j hjr, ↓reduceIte]
    unfold SKSharp.Heat.Sites.evenReplicaCharge
    simpa using SKSharp.replica_centered_second x.D hρ (σ (SKSharp.Mean.slot R j))

  have ha4 : a ≤ 4 := (Finset.mem_Icc.mp ha).2
  have hcard : (SKSharp.Mean.charged c R).card ≤ 4 := by
    unfold SKSharp.Mean.charged
    exact (Finset.card_filter_le _ _).trans (by simpa using ha4)
  have hcardR : ((SKSharp.Mean.charged c R).card : ℝ) ≤ 4 := by
    exact_mod_cast hcard

  have hkey : ∀ j ∈ SKSharp.Mean.charged c R,
      SKSharp.Moving.Majorant x.η₀
        (fun p => x.star * SKSharp.replicaVariance x.D (σ (SKSharp.Mean.slot R j)) +
          x.star⁻¹ * (x.W ^ 2 * c.taggedCross f R (SKSharp.Mean.chart p) σ i j 2))
        (x.star * SKSharp.replicaVariance x.D (σ (SKSharp.Mean.slot R j)) +
          x.star⁻¹ * (9 * (k : ℝ) * (x.star ^ 2 * SKSharp.replicaVariance x.D
            (σ (SKSharp.Mean.slot R j)) + x.r ^ 12))) := by
    intro j hj
    exact (majorantConst hmass
      (mul_nonneg hstar (SKSharp.replicaVariance_nonneg x.D (σ (SKSharp.Mean.slot R j))))).add
      ((hfar j hj σ hσ).scale (inv_nonneg.mpr hstar))

  obtain ⟨hM3int, hM3L⟩ := hthird
  have hM3 : SKSharp.Moving.Majorant x.η₀ (fun p => SKSharp.Path.replicaMoment x.D p 1 3)
      ((k : ℝ) * x.A ^ (1 / 100 : ℝ) / x.M) :=
    ⟨fun p => |SKSharp.Path.replicaMoment x.D p 1 3|, hM3int.abs, hM3L,
      Filter.Eventually.of_forall fun p => ⟨abs_nonneg _, le_abs_self _⟩⟩
  have hM8 := hM3.scale (by norm_num : (0 : ℝ) ≤ 8)
  have hsum := majorantSum (SKSharp.Mean.charged c R) _ _ hkey
  obtain ⟨g, hgint, hgC, hgae⟩ := hM8.add hsum

  have hpt : ∀ᵐ p ∂x.η₀, |SKSharp.Mean.reading f c R (p, σ)| ≤ (2 : ℝ) ^ u * g p := by
    filter_upwards [hae, hgae] with p hp hgp
    have h1 := hblk p hp.1 σ
    have e : SKSharp.Mean.pointCap f c R i p σ =
        8 * SKSharp.Path.replicaMoment x.D p 1 3 +
          ∑ j ∈ SKSharp.Mean.charged c R,
            (x.star * SKSharp.replicaVariance x.D (σ (SKSharp.Mean.slot R j)) +
              x.star⁻¹ * (x.W ^ 2 * c.taggedCross f R (SKSharp.Mean.chart p) σ i j 2)) := by
      unfold SKSharp.Mean.pointCap
      simp only [div_eq_inv_mul]
    have h2 : SKSharp.Mean.pointCap f c R i p σ ≤ g p := by
      rw [e]
      exact hgp.2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hint : ∫ p, |SKSharp.Mean.reading f c R (p, σ)| ∂x.η₀ ≤
      (2 : ℝ) ^ u * ∫ p, g p ∂x.η₀ := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hgint.const_mul _) hpt

  have hq : 0 ≤ 9 * (k : ℝ) * x.r ^ 12 / x.star := div_nonneg (by positivity) hstar
  have hsplitEq : ∑ j ∈ SKSharp.Mean.charged c R,
      (x.star * SKSharp.replicaVariance x.D (σ (SKSharp.Mean.slot R j)) +
        x.star⁻¹ * (9 * (k : ℝ) * (x.star ^ 2 * SKSharp.replicaVariance x.D
          (σ (SKSharp.Mean.slot R j)) + x.r ^ 12))) =
      (1 + 9 * (k : ℝ)) * x.star *
          (∑ j ∈ SKSharp.Mean.charged c R, SKSharp.replicaVariance x.D (σ (SKSharp.Mean.slot R j))) +
        ((SKSharp.Mean.charged c R).card : ℝ) * (9 * (k : ℝ) * x.r ^ 12 / x.star) := by
    simp only [splitVariance]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hbound_inner : 8 * ((k : ℝ) * x.A ^ (1 / 100 : ℝ) / x.M) +
      ∑ j ∈ SKSharp.Mean.charged c R,
        (x.star * SKSharp.replicaVariance x.D (σ (SKSharp.Mean.slot R j)) +
          x.star⁻¹ * (9 * (k : ℝ) * (x.star ^ 2 * SKSharp.replicaVariance x.D
            (σ (SKSharp.Mean.slot R j)) + x.r ^ 12))) ≤
      8 * ((k : ℝ) * x.A ^ (1 / 100 : ℝ) / x.M) + 36 * (k : ℝ) * x.r ^ 12 / x.star +
        (1 + 9 * (k : ℝ)) * x.star *
          (∑ j ∈ SKSharp.Mean.charged c R, SKSharp.replicaVariance x.D (σ (SKSharp.Mean.slot R j))) := by
    have hcardq := mul_le_mul_of_nonneg_right hcardR hq
    have h36 : 36 * (k : ℝ) * x.r ^ 12 / x.star = 4 * (9 * (k : ℝ) * x.r ^ 12 / x.star) := by
      ring
    rw [hsplitEq, h36]
    linarith

  unfold SKSharp.UpperFlank.listAbs
  refine le_trans hint ?_
  have hmid := mul_le_mul_of_nonneg_left (hgC.trans hbound_inner)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ u)
  refine le_trans hmid (le_of_eq ?_)
  unfold SKSharp.Mean.bill SKSharp.Mean.total
  rw [hT]

end SKSharp.Short.Proofs
