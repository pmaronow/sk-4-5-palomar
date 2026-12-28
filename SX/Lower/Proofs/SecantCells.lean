module
public import SX.Lower.Statements.Secant

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter

private theorem cell_sub_union {m : ℕ} (t : Fin m → ℝ) (L : ℝ) (S : Finset (Fin m))
    {i : Fin m} (hi : i ∈ S) :
    Ioc (t i) (t i + L) ⊆ ⋃ j ∈ S, Ioc (t j) (t j + L) :=
  fun _ hy => mem_iUnion₂.2 ⟨i, hi, hy⟩

private theorem integrableOn_cells {m : ℕ} (t : Fin m → ℝ) (L : ℝ) (S : Finset (Fin m))
    (f : ℝ → ℝ) :
    IntegrableOn f (⋃ i ∈ S, Ioc (t i) (t i + L)) volume ↔
      ∀ i ∈ S, IntegrableOn f (Ioc (t i) (t i + L)) volume :=
  integrableOn_finite_biUnion S.finite_toSet

private theorem integral_cells {m : ℕ} (t : Fin m → ℝ) (L : ℝ) (S : Finset (Fin m))
    (hd : Set.Pairwise (↑S : Set (Fin m)) (Function.onFun Disjoint fun i => Ioc (t i) (t i + L)))
    (f : ℝ → ℝ) (hf : ∀ i ∈ S, IntegrableOn f (Ioc (t i) (t i + L)) volume) :
    ∫ x in (⋃ i ∈ S, Ioc (t i) (t i + L)), f x =
      ∑ i ∈ S, ∫ x in Ioc (t i) (t i + L), f x :=
  integral_biUnion_finset S (fun _ _ => measurableSet_Ioc) hd hf

private theorem cells_pairwise {β : ℝ} {J : SKSharp.Core β} {n : ℕ} {l : Fin n → ℝ} {L : ℝ}
    (T : SKSharp.Tiling J l L) (S : Finset (Fin n)) :
    Set.Pairwise (↑S : Set (Fin n)) (Function.onFun Disjoint fun i => Ioc (l i) (l i + L)) := by
  intro i _ j _ hij
  have h1 : Ioc (l i) (l i + L) ⊆ Ioc (l i - L) (l i + 2 * L) :=
    Ioc_subset_Ioc (by linarith [T.length]) (by linarith [T.length])
  have h2 : Ioc (l j) (l j + L) ⊆ Ioc (l j - L) (l j + 2 * L) :=
    Ioc_subset_Ioc (by linarith [T.length]) (by linarith [T.length])
  exact Disjoint.mono h1 h2 (T.separate hij)

private theorem bill_iff_paid {m : ℕ} (t : Fin m → ℝ) (L : ℝ) (S : Finset (Fin m)) (hL : 0 ≤ L)
    (hd : Set.Pairwise (↑S : Set (Fin m)) (Function.onFun Disjoint fun i => Ioc (t i) (t i + L)))
    (f : ℝ → ℝ) (K : ℝ) :
    (Integrable f (volume.restrict (⋃ i ∈ S, Ioc (t i) (t i + L))) ∧
        ∫ x in (⋃ i ∈ S, Ioc (t i) (t i + L)), |f x| ≤ K) ↔
      SKSharp.History.Paid t L S f K := by
  have hcost : SKSharp.History.cost t L S f = ∑ i ∈ S, ∫ x in Ioc (t i) (t i + L), |f x| := by
    unfold SKSharp.History.cost
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold SKSharp.cellAbs
    exact intervalIntegral.integral_of_le (le_add_of_nonneg_right (a := t i) hL)
  constructor
  · rintro ⟨hf, hK⟩
    have hon : ∀ i ∈ S, IntegrableOn f (Ioc (t i) (t i + L)) volume :=
      (integrableOn_cells t L S f).1 hf
    refine ⟨hon, ?_⟩
    rw [hcost]
    exact (integral_cells t L S hd (fun x => |f x|) (fun i hi => (hon i hi).abs)).symm.le.trans hK
  · intro h
    have hon : ∀ i ∈ S, IntegrableOn f (Ioc (t i) (t i + L)) volume := h.regular
    refine ⟨(integrableOn_cells t L S f).2 hon, ?_⟩
    have e := integral_cells t L S hd (fun x => |f x|) (fun i hi => (hon i hi).abs)
    have hb := h.bound
    rw [hcost] at hb
    exact e.le.trans hb

public theorem SecantCells : SKSharp.Low.SecantCellsStatement := by
  intro P G X hX
  have hL : 0 ≤ X.L := hX.tiling.length.le
  have hd := cells_pairwise hX.tiling X.S
  have hn2 : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have hr : 0 ≤ X.r := by
    show 0 ≤ SKSharp.radius X.n
    exact (SKSharp.radius_pos (by have := X.hn; omega)).le
  have hsh : 0 ≤ SKSharp.LowerFork.shift X.r X.d := by
    unfold SKSharp.LowerFork.shift
    exact mul_nonneg (mul_nonneg (by norm_num) hr) (by positivity)
  have hβ0 : (0:ℝ) < P.β := by linarith [P.hβ]
  have hspeed : SKUpper.scalarSpeed X.D ∈ Icc (P.β ^ 2 / 2) (P.β ^ 2) := by
    have h := SKSharp.speedBounds X.D hn2
    rw [X.hβ] at h
    exact h
  obtain ⟨K, hK0, hK⟩ := SKSharp.Scalar.multiplierLip hβ0

  have hLip : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      |SKSharp.scalarSlope X.D t - SKSharp.scalarSlope X.D s| ≤ K * |t - s| := by
    intro s hs t ht
    have h := hK _ hspeed (SKUpper.imageProfile X.D) s hs t ht
    unfold SKSharp.scalarSlope
    rwa [sub_sub_sub_cancel_right]
  have hlip : LipschitzOnWith (Real.toNNReal K) (SKSharp.scalarSlope X.D) (Icc (0:ℝ) 1) :=
    LipschitzOnWith.of_dist_le' fun x hx y hy => by
      simp only [Real.dist_eq]
      exact hLip y hy x hx
  have hcont : ContinuousOn (SKSharp.scalarSlope X.D) (Icc (0:ℝ) 1) := hlip.continuousOn

  have hmaps : MapsTo (SKSharp.clock X.D X.D.profile) X.region (Icc (0:ℝ) 1) := by
    intro x hx
    have hz := (hX.supp x hx x ⟨le_refl x, by linarith [hsh]⟩).2.2
    exact ⟨by linarith [hz.1, P.J.start], by linarith [hz.2, P.J.interior, P.J.top.2]⟩
  have hgc : ContinuousOn (fun x => SKSharp.scalarSlope X.D (SKSharp.clock X.D X.D.profile x))
      X.region :=
    hcont.comp (SKSharp.clockCont X.D X.D.profile).continuousOn hmaps
  have habs : ContinuousOn (fun x => |SKSharp.scalarSlope X.D (SKSharp.clock X.D X.D.profile x)|)
      X.region :=
    continuous_abs.comp_continuousOn hgc
  have hbound : ∀ x ∈ X.region,
      |SKSharp.scalarSlope X.D (SKSharp.clock X.D X.D.profile x)| ≤
        K + |SKSharp.scalarSlope X.D 0| := by
    intro x hx
    have hc := hmaps hx
    have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
    have hb1 : |SKSharp.clock X.D X.D.profile x - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg hc.1]
      exact hc.2
    have h1 := (hLip 0 h0 _ hc).trans (mul_le_of_le_one_right hK0 hb1)
    have h2 := abs_add_le (SKSharp.scalarSlope X.D (SKSharp.clock X.D X.D.profile x) -
      SKSharp.scalarSlope X.D 0) (SKSharp.scalarSlope X.D 0)
    rw [sub_add_cancel] at h2
    linarith

  have hInt : Integrable X.secOmega X.χ := by
    have := hX.finite
    have hmeas : AEStronglyMeasurable
        (fun x => |SKSharp.scalarSlope X.D (SKSharp.clock X.D X.D.profile x)|) X.χ :=
      habs.aestronglyMeasurable (LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η)
    have hae : ∀ᵐ x ∂X.χ,
        ‖|SKSharp.scalarSlope X.D (SKSharp.clock X.D X.D.profile x)|‖ ≤
          K + |SKSharp.scalarSlope X.D 0| :=
      ae_restrict_of_forall_mem (LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η)
        fun x hx => by
          rw [Real.norm_eq_abs, abs_abs]
          exact hbound x hx
    exact Integrable.of_bound hmeas _ hae
  have hIntOn : IntegrableOn X.secOmega X.region volume := hInt
  have hcell : ∀ i ∈ X.S, IntegrableOn X.secOmega (Ioc (X.t i) (X.t i + X.L)) volume :=
    fun i hi => hIntOn.mono_set (cell_sub_union X.t X.L X.S hi)

  have hsum := integral_cells X.t X.L X.S hd X.secOmega hcell
  refine ⟨fun f K => bill_iff_paid X.t X.L X.S hL hd f K, hInt, ?_⟩
  change ∫ x in (⋃ i ∈ X.S, Ioc (X.t i) (X.t i + X.L)), X.secOmega x =
    SKSharp.slopeCost X.D X.t X.L X.S
  rw [hsum]
  unfold SKSharp.slopeCost
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold SKSharp.cellAbs
  exact (intervalIntegral.integral_of_le (le_add_of_nonneg_right (a := X.t i) hL)).symm

end SKSharp.Lower.Proofs
