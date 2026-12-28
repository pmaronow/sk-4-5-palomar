module
public import SX.Short.Statements.Mixed

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter

private lemma abs_sixteen_le (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ℝ) :
    |(a1 + a2 + a3 + a4) - (a5 + a6 + a7 + a8) + ((a9 + a10 + a11 + a12) - (a13 + a14 + a15 + a16))|
      ≤ |a1| + |a2| + |a3| + |a4| + |a5| + |a6| + |a7| + |a8|
        + |a9| + |a10| + |a11| + |a12| + |a13| + |a14| + |a15| + |a16| := by
  rw [abs_le]
  constructor <;>
    linarith [neg_abs_le a1, neg_abs_le a2, neg_abs_le a3, neg_abs_le a4, neg_abs_le a5,
      neg_abs_le a6, neg_abs_le a7, neg_abs_le a8, neg_abs_le a9, neg_abs_le a10,
      neg_abs_le a11, neg_abs_le a12, neg_abs_le a13, neg_abs_le a14, neg_abs_le a15,
      neg_abs_le a16, le_abs_self a1, le_abs_self a2, le_abs_self a3, le_abs_self a4,
      le_abs_self a5, le_abs_self a6, le_abs_self a7, le_abs_self a8, le_abs_self a9,
      le_abs_self a10, le_abs_self a11, le_abs_self a12, le_abs_self a13, le_abs_self a14,
      le_abs_self a15, le_abs_self a16]

private lemma integrable_fsum {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {ι : Type}
    (s : Finset ι) (F : ι → Z → ℝ) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun z => ∑ i ∈ s, F i z) μ := by
  have h := integrable_finsetSum' s hF
  convert h using 1
  funext z
  exact (Finset.sum_apply z s F).symm

private lemma list_abs_integrable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    (L : List (Z → ℝ)) (hL : ∀ f ∈ L, Integrable f μ) :
    Integrable (fun z => (L.map (fun f => |f z|)).sum) μ := by
  induction L with
  | nil => simp
  | cons f L ih =>
    have hf : Integrable (fun z => |f z|) μ := (hL f (by simp)).abs
    have hr : Integrable (fun z => (L.map (fun g => |g z|)).sum) μ :=
      ih (fun g hg => hL g (by simp [hg]))
    simp only [List.map_cons, List.sum_cons]
    exact hf.add hr

private lemma list_abs_integral {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    (L : List (Z → ℝ)) (hL : ∀ f ∈ L, Integrable f μ) :
    ∫ z, (L.map (fun f => |f z|)).sum ∂μ = (L.map (fun f => ∫ z, |f z| ∂μ)).sum := by
  induction L with
  | nil => simp
  | cons f L ih =>
    have hf : Integrable (fun z => |f z|) μ := (hL f (by simp)).abs
    have hr := list_abs_integrable L (fun g hg => hL g (by simp [hg]))
    have ih' := ih (fun g hg => hL g (by simp [hg]))
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add hf hr, ih']

private lemma listAbs_le_list_sum {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    (L : List (Z → ℝ)) (hL : ∀ f ∈ L, Integrable f μ) (G : Z → ℝ) (hG : Integrable G μ)
    (hpt : ∀ z, |G z| ≤ (L.map (fun f => |f z|)).sum) :
    SKSharp.UpperFlank.listAbs μ G ≤ (L.map (fun f => SKSharp.UpperFlank.listAbs μ f)).sum := by
  simp only [SKSharp.UpperFlank.listAbs]
  rw [← list_abs_integral L hL]
  exact integral_mono hG.abs (list_abs_integrable L hL) hpt

private lemma listAbs_smul_sum_le {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {ι : Type}
    (s : Finset ι) (F : ι → Z → ℝ) (c : ℝ) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    SKSharp.UpperFlank.listAbs μ (fun z => c * ∑ i ∈ s, F i z)
      ≤ |c| * ∑ i ∈ s, SKSharp.UpperFlank.listAbs μ (F i) := by
  have hsum : Integrable (fun z => ∑ i ∈ s, F i z) μ := integrable_fsum s F hF
  have hI : Integrable (fun z => ∑ i ∈ s, |F i z|) μ :=
    integrable_fsum s (fun i z => |F i z|) (fun i hi => (hF i hi).abs)
  simp only [SKSharp.UpperFlank.listAbs]
  calc ∫ z, |c * ∑ i ∈ s, F i z| ∂μ ≤ ∫ z, |c| * ∑ i ∈ s, |F i z| ∂μ := by
        apply integral_mono (hsum.const_mul c).abs (hI.const_mul |c|)
        intro z
        dsimp only
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ = |c| * ∑ i ∈ s, ∫ z, |F i z| ∂μ := by
        rw [integral_const_mul, integral_finsetSum s (fun i hi => (hF i hi).abs)]

private noncomputable def pairE {Z : Type} (G : ℕ → ℕ → Bool → SKSharp.ShortLocation → Z → ℝ)
    (i j : ℕ) (z : Z) : ℝ :=
  SKSharp.shortResidualSum (fun c => G i j false c z)
    - SKSharp.shortResidualSum (fun c => G i j true c z)

private noncomputable def pairList {Z : Type} (G : ℕ → ℕ → Bool → SKSharp.ShortLocation → Z → ℝ)
    (i j : ℕ) : List (Z → ℝ) :=
  [G i j false .prescribed, G i j false .freshBefore, G i j false .added, G i j false .after,
    G i j true .prescribed, G i j true .freshBefore, G i j true .added, G i j true .after,
    G j i false .prescribed, G j i false .freshBefore, G j i false .added, G j i false .after,
    G j i true .prescribed, G j i true .freshBefore, G j i true .added, G j i true .after]

private lemma integrable_quad {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    (F : SKSharp.ShortLocation → Z → ℝ) (h : ∀ c, Integrable (F c) μ) :
    Integrable (fun z => F .prescribed z + F .freshBefore z + F .added z + F .after z) μ :=
  (((h _).add (h _)).add (h _)).add (h _)

private lemma pairTerm {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    (G : ℕ → ℕ → Bool → SKSharp.ShortLocation → Z → ℝ) (i j : ℕ) (b : ℝ)
    (hi : ∀ (aug : Bool) (c : SKSharp.ShortLocation),
      Integrable (G i j aug c) μ ∧ SKSharp.UpperFlank.listAbs μ (G i j aug c) ≤ b)
    (hj : ∀ (aug : Bool) (c : SKSharp.ShortLocation),
      Integrable (G j i aug c) μ ∧ SKSharp.UpperFlank.listAbs μ (G j i aug c) ≤ b) :
    Integrable (fun z => pairE G i j z + pairE G j i z) μ ∧
      SKSharp.UpperFlank.listAbs μ (fun z => pairE G i j z + pairE G j i z) ≤ 16 * b := by
  have hL : ∀ f ∈ pairList G i j, Integrable f μ := by
    intro f hf
    simp only [pairList, List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;>
      first | exact (hi _ _).1 | exact (hj _ _).1
  have hint : Integrable (fun z => pairE G i j z + pairE G j i z) μ :=
    ((integrable_quad _ (fun c => (hi false c).1)).sub
        (integrable_quad _ (fun c => (hi true c).1))).add
      ((integrable_quad _ (fun c => (hj false c).1)).sub
        (integrable_quad _ (fun c => (hj true c).1)))
  have hpt : ∀ z, |pairE G i j z + pairE G j i z| ≤ (pairList G i j |>.map (fun f => |f z|)).sum := by
    intro z
    simp only [pairList, pairE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, SKSharp.shortResidualSum]
    linarith [abs_sixteen_le (G i j false .prescribed z) (G i j false .freshBefore z)
      (G i j false .added z) (G i j false .after z) (G i j true .prescribed z)
      (G i j true .freshBefore z) (G i j true .added z) (G i j true .after z)
      (G j i false .prescribed z) (G j i false .freshBefore z) (G j i false .added z)
      (G j i false .after z) (G j i true .prescribed z) (G j i true .freshBefore z)
      (G j i true .added z) (G j i true .after z)]
  refine ⟨hint, (listAbs_le_list_sum (pairList G i j) hL _ hint hpt).trans ?_⟩
  simp only [pairList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  linarith [(hi false .prescribed).2, (hi false .freshBefore).2, (hi false .added).2,
    (hi false .after).2, (hi true .prescribed).2, (hi true .freshBefore).2,
    (hi true .added).2, (hi true .after).2, (hj false .prescribed).2,
    (hj false .freshBefore).2, (hj false .added).2, (hj false .after).2,
    (hj true .prescribed).2, (hj true .freshBefore).2, (hj true .added).2,
    (hj true .after).2]

private noncomputable def EA {Z : Type} (G : ℕ → ℕ → Bool → SKSharp.ShortLocation → Z → ℝ)
    (A : Finset ℕ) (z : Z) : ℝ :=
  pairE G (SKSharp.Heat.Sites.combMark A)
      (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A))) z
    + pairE G (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A)))
      (SKSharp.Heat.Sites.combMark A) z

private lemma comb_pair_mem {A : Finset ℕ} (hA : A.card = 2) :
    SKSharp.Heat.Sites.combMark A ∈ A ∧
      SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A)) ∈ A ∧
      SKSharp.Heat.Sites.combMark A
        ≠ SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A)) := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hi : SKSharp.Heat.Sites.combMark A ∈ A := SKSharp.Heat.Sites.combMark_mem hne
  have hc1 : (A.erase (SKSharp.Heat.Sites.combMark A)).card = 1 := by
    rw [Finset.card_erase_of_mem hi, hA]
  have hne2 : (A.erase (SKSharp.Heat.Sites.combMark A)).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hj := SKSharp.Heat.Sites.combMark_mem hne2
  exact ⟨hi, Finset.mem_of_mem_erase hj, (Finset.ne_of_mem_erase hj).symm⟩

private lemma pool_card_ten : ((SKSharp.shortTiePool.powersetCard 2).card : ℝ) = 10 := by
  have h5 : SKSharp.shortTiePool.card = 5 := by simp [SKSharp.shortTiePool]
  have h10 : Nat.choose 5 2 = 10 := by decide
  rw [Finset.card_powersetCard, h5, h10]
  norm_num

private lemma pool_unfold {Z : Type} (α : ℝ)
    (G : ℕ → ℕ → Bool → SKSharp.ShortLocation → Z → ℝ) (z : Z) :
    SKSharp.shortPoolResidual α (fun i j aug c => G i j aug c z)
      = (α ^ 2 / 8 * (10:ℝ)⁻¹) * ∑ A ∈ SKSharp.shortTiePool.powersetCard 2, EA G A z := by
  have h10 : ((SKSharp.shortTiePool.card).choose 2 : ℝ) = 10 := by
    have h5 : SKSharp.shortTiePool.card = 5 := by simp [SKSharp.shortTiePool]
    have h : Nat.choose 5 2 = 10 := by decide
    rw [h5]
    norm_num [h]
  simp only [SKSharp.shortPoolResidual, SKSharp.Cavity.poolAverage, EA, pairE, h10]
  ring

private lemma pool_bill {Z : Type} [MeasurableSpace Z] {μ : Measure Z} (α : ℝ)
    (G : ℕ → ℕ → Bool → SKSharp.ShortLocation → Z → ℝ) (b : ℝ)
    (hG : ∀ i ∈ SKSharp.shortTiePool, ∀ j ∈ SKSharp.shortTiePool, i ≠ j →
      ∀ (aug : Bool) (c : SKSharp.ShortLocation),
        Integrable (G i j aug c) μ ∧ SKSharp.UpperFlank.listAbs μ (G i j aug c) ≤ b) :
    Integrable (fun z => SKSharp.shortPoolResidual α (fun i j aug c => G i j aug c z)) μ ∧
      SKSharp.UpperFlank.listAbs μ
        (fun z => SKSharp.shortPoolResidual α (fun i j aug c => G i j aug c z))
        ≤ 2 * α ^ 2 * b := by
  have hEA : ∀ A ∈ SKSharp.shortTiePool.powersetCard 2,
      Integrable (fun z => EA G A z) μ ∧
        SKSharp.UpperFlank.listAbs μ (fun z => EA G A z) ≤ 16 * b := by
    intro A hA
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hA
    obtain ⟨h1, h2, h3⟩ := comb_pair_mem hcard
    exact pairTerm G _ _ b
      (fun aug c => hG _ (hsub h1) _ (hsub h2) h3 aug c)
      (fun aug c => hG _ (hsub h2) _ (hsub h1) h3.symm aug c)
  have hΦ : (fun z => SKSharp.shortPoolResidual α (fun i j aug c => G i j aug c z))
      = fun z => (α ^ 2 / 8 * (10:ℝ)⁻¹) * ∑ A ∈ SKSharp.shortTiePool.powersetCard 2, EA G A z :=
    funext (pool_unfold α G)
  rw [hΦ]
  refine ⟨?_, ?_⟩
  · exact (integrable_fsum _ (fun A z => EA G A z) (fun A hA => (hEA A hA).1)).const_mul _
  · have h := listAbs_smul_sum_le (μ := μ) (SKSharp.shortTiePool.powersetCard 2)
      (fun A z => EA G A z) (α ^ 2 / 8 * (10:ℝ)⁻¹) (fun A hA => (hEA A hA).1)
    refine h.trans ?_
    have hsum : ∑ A ∈ SKSharp.shortTiePool.powersetCard 2,
        SKSharp.UpperFlank.listAbs μ (fun z => EA G A z)
          ≤ ∑ A ∈ SKSharp.shortTiePool.powersetCard 2, 16 * b :=
      Finset.sum_le_sum (fun A hA => (hEA A hA).2)
    rw [Finset.sum_const, nsmul_eq_mul, pool_card_ten] at hsum
    have hc : 0 ≤ |α ^ 2 / 8 * (10:ℝ)⁻¹| := abs_nonneg _
    calc |α ^ 2 / 8 * (10:ℝ)⁻¹| * ∑ A ∈ SKSharp.shortTiePool.powersetCard 2,
          SKSharp.UpperFlank.listAbs μ (fun z => EA G A z)
        ≤ |α ^ 2 / 8 * (10:ℝ)⁻¹| * (10 * (16 * b)) :=
          mul_le_mul_of_nonneg_left (by linarith [hsum]) hc
      _ = 2 * α ^ 2 * b := by
          rw [abs_of_nonneg (by positivity)]
          ring

private lemma rM_real (N : ℕ) (hN : 0 < N) (β ρ : ℝ) :
    (SKSharp.radius N) ^ 3 * SKUpper.clockMass N β ρ = β ^ 2 * (ρ / SKUpper.hardStart N) := by
  have hNpos : (0:ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (N:ℝ) ^ ((1:ℝ) / 5) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact Real.rpow_pos_of_pos hNpos _
  have hN5 : (N:ℝ) = q ^ 5 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num
  have hr : SKSharp.radius N = q⁻¹ := by
    unfold SKSharp.radius
    rw [hq, Real.rpow_neg hNpos.le]
  have hw : SKUpper.endpointWidth N = q⁻¹ := by
    unfold SKUpper.endpointWidth
    rw [hq, Real.rpow_neg hNpos.le]
  unfold SKUpper.hardStart SKUpper.clockMass SKUpper.fieldSpeed
  rw [hr, hw, hN5]
  field_simp

private lemma arith_bound (α β A r M k : ℝ) (hβ : 0 < β) (hα : 0 ≤ α) (hαβ : α ≤ β ^ 2)
    (hA : (2 * β ^ 2) ^ 20 ≤ A) (hk : 0 ≤ k) (hr : 0 < r) (hM : r ^ 3 * M = β ^ 2 * A) :
    2 * α ^ 2 * (k * A ^ (9/10:ℝ) / M) ≤ k * r ^ 3 * A ^ (-(1/20:ℝ)) := by
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hy0 : 0 < A ^ (-(1/20:ℝ)) := Real.rpow_pos_of_pos hA0 _
  have hA1 : A ^ (9/10:ℝ) = (A ^ (-(1/20:ℝ))) ^ 2 * A := by
    have h1 : A ^ (9/10:ℝ) = A ^ (-(1/10:ℝ)) * A := by
      rw [show (9/10:ℝ) = -(1/10) + 1 by norm_num, Real.rpow_add hA0, Real.rpow_one]
    have h2 : A ^ (-(1/10:ℝ)) = (A ^ (-(1/20:ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
      norm_num
    rw [h1, h2]
  have hpos : 0 < A ^ ((1:ℝ)/20) := Real.rpow_pos_of_pos hA0 _
  have hroot : 2 * β ^ 2 ≤ A ^ ((1:ℝ)/20) := by
    have h20 : ((2 * β ^ 2) ^ (20:ℕ)) ^ ((1:ℝ)/20) = 2 * β ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [← h20]
    exact Real.rpow_le_rpow (by positivity) hA (by norm_num)
  have hyeq : A ^ (-(1/20:ℝ)) = (A ^ ((1:ℝ)/20))⁻¹ := by
    rw [Real.rpow_neg hA0.le]
  have hgt : 2 * β ^ 2 * A ^ (-(1/20:ℝ)) ≤ 1 := by
    rw [hyeq, ← div_eq_mul_inv, div_le_one hpos]
    exact hroot
  have hMne : M ≠ 0 := by
    intro h
    rw [h, mul_zero] at hM
    have : 0 < β ^ 2 * A := by positivity
    linarith
  set y := A ^ (-(1/20:ℝ)) with hy
  have hkey : k * A ^ (9/10:ℝ) / M = k * r ^ 3 * y ^ 2 / β ^ 2 := by
    rw [div_eq_div_iff hMne (by positivity), hA1]
    linear_combination (-(k * y ^ 2)) * hM
  rw [hkey]
  have hα2 : α ^ 2 ≤ β ^ 4 := by
    have h := pow_le_pow_left₀ hα hαβ 2
    calc α ^ 2 ≤ (β ^ 2) ^ 2 := h
      _ = β ^ 4 := by ring
  have hkr : 0 ≤ k * r ^ 3 * y := by positivity
  calc 2 * α ^ 2 * (k * r ^ 3 * y ^ 2 / β ^ 2)
      ≤ 2 * β ^ 4 * (k * r ^ 3 * y ^ 2 / β ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    _ = 2 * β ^ 2 * (k * r ^ 3 * y ^ 2) := by
        field_simp
    _ = (k * r ^ 3 * y) * (2 * β ^ 2 * y) := by ring
    _ ≤ (k * r ^ 3 * y) * 1 := mul_le_mul_of_nonneg_left hgt hkr
    _ = k * r ^ 3 * y := mul_one _

private lemma x_N_pos {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    0 < x.D.N := by
  have hNn : x.D.N = n := x.time.1
  have h2 := x.size
  omega

private lemma rM_x {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    x.r ^ 3 * x.M = s.β ^ 2 * x.A := by
  have hN : 0 < x.D.N := x_N_pos x
  have hβ : x.D.β = s.β := x.time.2.1
  show (SKSharp.radius x.D.N) ^ 3 * SKUpper.clockMass x.D.N x.D.β x.D.ρ
      = s.β ^ 2 * (x.D.ρ / SKUpper.hardStart x.D.N)
  rw [hβ]
  exact rM_real x.D.N hN s.β x.D.ρ

private lemma ae_interior {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    ∀ᵐ p ∂x.η₀, p ∈ Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport x.D := by
  have hle : x.η₀ ≤ SKUpper.freeMeasure x.D :=
    x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self
  have clock := x.geometry.2.1
  have mass := x.geometry.2.2.1
  have h0 : SKUpper.freeMeasure x.D {0} = 0 := SKSharp.actualFree_atomless clock mass 0
  have h1 : SKUpper.freeMeasure x.D {1} = 0 := SKSharp.actualFree_atomless clock mass 1
  have hS : ∀ᵐ p ∂(SKUpper.freeMeasure x.D), p ∈ Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport x.D := by
    have hsup : ∀ᵐ p ∂(SKUpper.freeMeasure x.D), p ∈ (SKUpper.freeMeasure x.D).support :=
      Measure.support_mem_ae
    have h01 : SKUpper.freeMeasure x.D ({0} ∪ {1}) = 0 := measure_union_null h0 h1
    filter_upwards [hsup, measure_eq_zero_iff_ae_notMem.mp h01] with q hq hq01
    have hq0 : q ≠ 0 := fun h => hq01 (Set.mem_union_left _ (mem_singleton_iff.mpr h))
    have hq1 : q ≠ 1 := fun h => hq01 (Set.mem_union_right _ (mem_singleton_iff.mpr h))
    exact ⟨⟨lt_of_le_of_ne (show (0:SKUpper.Level) ≤ q from q.2.1) (Ne.symm hq0),
      lt_of_le_of_ne (show q ≤ (1:SKUpper.Level) from q.2.2) hq1⟩, hq⟩
  exact ae_mono hle hS

private lemma pmem_single (D : SKUpper.Trial) (rel : SKUpper.Level → SKUpper.Level → Prop)
    (p : SKUpper.Level) (hp : p ∈ Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D) :
    ((fun _ : Fin 0 => p), p) ∈ SKSharp.jointDomain D 0 rel := by
  change List.Pairwise rel [p] ∧
    ∀ q ∈ ([p] : List SKUpper.Level), q ∈ Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D
  refine ⟨List.pairwise_singleton rel p, fun q hq => ?_⟩
  rw [List.mem_singleton.mp hq]
  exact hp

private lemma meanMixed_pool {s : SKSharp.ShortScope} {n : ℕ}
    (hLim : SKSharp.ShortReplacementLimitStatement)
    (hIdent : SKSharp.ShortReplacementIdentityStatement) (hIn : SKSharp.ShortInputs)
    {x : SKSharp.ShortCase s n} (f : SKSharp.ShortFrame x) (p : SKUpper.Level)
    (hp : p ∈ Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport x.D) :
    f.meanMixed p = SKSharp.shortPoolResidual f.Q.alpha
      (SKSharp.shortResidual f ((fun _ : Fin 0 => p), p) (fun _ => (1:ℝ))) := by
  have hG : SKSharp.shortTieIgnores (j := 0) x.D (fun _ => (1:ℝ)) := fun _ _ _ => rfl
  have hL := hLim f 0 ((fun _ : Fin 0 => p), p) (pmem_single x.D (· ≤ ·) p hp)
    (fun i => i.elim0) (fun _ => (1:ℝ)) hG
  have hI := hIdent hIn.move f 0 ((fun _ : Fin 0 => p), p) (pmem_single x.D (· < ·) p hp)
    (fun _ => (1:ℝ)) hG hL
  dsimp only at hI
  have key : f.meanValue p = f.T.slope (0 + 1)
      ((SKSharp.shortTieAppend ((fun _ : Fin 0 => p), p), p),
        SKSharp.shortTieChild x.D (fun _ => (1:ℝ)) p x.W) := by
    unfold SKSharp.ShortFrame.meanValue
    congr
    all_goals first
      | rfl
      | (funext i; fin_cases i <;> rfl)
      | (funext w; unfold SKSharp.shortTieChild; (try simp only [one_mul]); rfl)
  unfold SKSharp.ShortFrame.meanMixed SKSharp.ShortFrame.meanEntry
  rw [hI, key]
  ring

private lemma bill_at {s : SKSharp.ShortScope} {n : ℕ}
    (hLim : SKSharp.ShortReplacementLimitStatement)
    (hIdent : SKSharp.ShortReplacementIdentityStatement) (hIn : SKSharp.ShortInputs)
    {x : SKSharp.ShortCase s n} (f : SKSharp.ShortFrame x) (k : ℕ)
    (hres : ∀ c, x.Residual f k c) (hA : (2 * s.β ^ 2) ^ 20 ≤ x.A) :
    SKSharp.ShortBill x.η₀ f.meanMixed ((k:ℝ) * x.r ^ 3 * x.A ^ (-(1/20:ℝ))) := by
  have hβ : x.D.β = s.β := x.time.2.1
  have hβpos : 0 < s.β := by linarith [s.beta]
  have hαβ : f.Q.alpha ≤ s.β ^ 2 := by
    have h := SKSharp.Heat.Sites.alpha_le f.Q
    have hb : f.Q.beta = s.β := x.time.2.1
    rw [hb] at h
    exact h
  have hα0 : 0 ≤ f.Q.alpha := f.Q.alpha_pos.le
  have hae := ae_interior x
  have hEq : (fun p : SKUpper.Level => f.meanMixed p) =ᵐ[x.η₀]
      (fun p : SKUpper.Level => SKSharp.shortPoolResidual f.Q.alpha
        (SKSharp.shortResidual f ((fun _ : Fin 0 => p), p) (fun _ => (1:ℝ)))) :=
    hae.mono fun p hp => meanMixed_pool hLim hIdent hIn f p hp
  have hG : ∀ i ∈ SKSharp.shortTiePool, ∀ j ∈ SKSharp.shortTiePool, i ≠ j →
      ∀ (aug : Bool) (c : SKSharp.ShortLocation),
        Integrable (fun q : SKUpper.Level => SKSharp.shortResidual f
            ((fun _ : Fin 0 => q), q) (fun _ => (1:ℝ)) i j aug c) x.η₀ ∧
          SKSharp.UpperFlank.listAbs x.η₀ (fun q : SKUpper.Level => SKSharp.shortResidual f
            ((fun _ : Fin 0 => q), q) (fun _ => (1:ℝ)) i j aug c) ≤ x.small k := by
    intro i hi j hj hij aug c
    exact hres c i hi j hj hij aug
  obtain ⟨hint, hbd⟩ := pool_bill (μ := x.η₀) f.Q.alpha
    (fun i j aug c (q : SKUpper.Level) => SKSharp.shortResidual f
      ((fun _ : Fin 0 => q), q) (fun _ => (1:ℝ)) i j aug c) (x.small k) hG
  have hlist : SKSharp.UpperFlank.listAbs x.η₀ (fun p => f.meanMixed p)
      = SKSharp.UpperFlank.listAbs x.η₀ (fun z => SKSharp.shortPoolResidual f.Q.alpha
          (SKSharp.shortResidual f ((fun _ : Fin 0 => z), z) (fun _ => (1:ℝ)))) := by
    simp only [SKSharp.UpperFlank.listAbs]
    exact integral_congr_ae (hEq.mono fun p hp => congrArg (fun t : ℝ => |t|) hp)
  have hr : 0 < x.r := SKSharp.radius_pos (x_N_pos x)
  have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  have hfin := arith_bound f.Q.alpha s.β x.A x.r x.M (k:ℝ) hβpos hα0 hαβ hA hk hr (rM_x x)
  unfold SKSharp.ShortBill
  refine ⟨?_, ?_⟩
  · exact hint.congr hEq.symm
  · rw [hlist]
    exact hbd.trans (by simpa [SKSharp.ShortCase.small] using hfin)

public theorem ShortMeanPool : SKSharp.ShortMeanPoolStatement := by
  intro hLim hIdent hIn hRes
  unfold SKSharp.ShortFrequently
  intro s
  have hR : ∀ c : SKSharp.ShortLocation, ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ x : SKSharp.ShortCase s n, (k:ℝ) ≤ x.A → ∀ f : SKSharp.ShortFrame x, x.Residual f k c := by
    intro c
    have h := hRes c
    unfold SKSharp.ShortFrequently at h
    exact h s
  have h4 : ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ x : SKSharp.ShortCase s n,
      (k:ℝ) ≤ x.A → ∀ f : SKSharp.ShortFrame x, ∀ c : SKSharp.ShortLocation, x.Residual f k c := by
    filter_upwards [(hR .prescribed).and ((hR .freshBefore).and ((hR .added).and (hR .after)))]
      with k hk
    filter_upwards [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2] with n h1 h2 h3 h4 x hx f c
    cases c
    · exact h1 x hx f
    · exact h2 x hx f
    · exact h3 x hx f
    · exact h4 x hx f
  have hK : ∀ᶠ k : ℕ in atTop, ⌈(2 * s.β ^ 2) ^ 20⌉₊ ≤ k := eventually_ge_atTop _
  filter_upwards [h4, hK] with k hk1 hk2
  filter_upwards [hk1] with n hn
  intro x hx f
  have hA : (2 * s.β ^ 2) ^ 20 ≤ x.A := by
    have h1 : (2 * s.β ^ 2) ^ 20 ≤ ((⌈(2 * s.β ^ 2) ^ 20⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈(2 * s.β ^ 2) ^ 20⌉₊ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  exact bill_at hLim hIdent hIn f k (fun c => hn x hx f c) hA

end SKSharp.Short.Proofs
