module
public import SX.Long.Statements.TaylorParity

namespace SKSharp.Long.Proofs

open SKSharp.Cavity

private lemma abs_mul_le_aux {u v p q : ℝ} (hu : |u| ≤ p) (hv : |v| ≤ q) (hp : 0 ≤ p) :
    |u * v| ≤ p * q := by
  rw [abs_mul]
  exact mul_le_mul hu hv (abs_nonneg _) hp

private lemma single_bound (m : ScalarMoment) (i : ℕ) (K : ℝ)
    (h0 : |m true ∅| ≤ 1) (hT : |m true {i}| ≤ K) (hF : |m false {i}| ≤ K) :
    |cumulant m {i}| ≤ 2 * K := by
  rw [cumulant_one m i, abs_le]
  have h1 := abs_le.mp (abs_mul_le_aux h0 hF zero_le_one)
  have h2 := abs_le.mp hT
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma pair_bound (m : ScalarMoment) {i j : ℕ} (hij : i ≠ j)
    (h0 : |m true ∅| ≤ 1) (hT2 : |m true {i, j}| ≤ 1) (hF2 : |m false {i, j}| ≤ 1)
    (hFi : |m false {i}| ≤ 1) (hFj : |m false {j}| ≤ 1)
    (hi : |cumulant m {i}| ≤ 2) (hj : |cumulant m {j}| ≤ 2) :
    |cumulant m {i, j}| ≤ 6 := by
  rw [cumulant_two m i j hij, abs_le]
  have p1 := abs_le.mp (abs_mul_le_aux h0 hF2 zero_le_one)
  have p2 := abs_le.mp (abs_mul_le_aux hi hFj (by norm_num : (0:ℝ) ≤ 2))
  have p3 := abs_le.mp (abs_mul_le_aux hj hFi (by norm_num : (0:ℝ) ≤ 2))
  have p4 := abs_le.mp hT2
  constructor <;> linarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2]

private lemma cumulant_three_eq (m : ScalarMoment) {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    cumulant m {x, y, z} = m true {x, y, z} -
      (cumulant m ∅ * m false {x, y, z} + cumulant m {x} * m false {y, z} +
        cumulant m {y} * m false {x, z} + cumulant m {z} * m false {x, y} +
        cumulant m {x, y} * m false {z} + cumulant m {x, z} * m false {y} +
        cumulant m {y, z} * m false {x}) := by
  have n1 : x ∉ ({y, z} : Labels) := by simp [hxy, hxz]
  have n2 : y ∉ ({z} : Labels) := by simp [hyz]
  have n3 : (∅ : Labels) ∉ ({{z}} : Finset Labels) := by
    rw [Finset.mem_singleton]
    exact (Finset.singleton_ne_empty z).symm
  have hzpow : ({z} : Labels).powerset = {∅, {z}} := by
    ext S
    simp [Finset.subset_singleton_iff]
  have d1 : ({x, y, z} : Labels) \ ∅ = {x, y, z} := by simp
  have d2 : ({x, y, z} : Labels) \ {x} = {y, z} := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro h <;> omega
  have d3 : ({x, y, z} : Labels) \ {y} = {x, z} := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro h <;> omega
  have d4 : ({x, y, z} : Labels) \ {z} = {x, y} := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro h <;> omega
  have d5 : ({x, y, z} : Labels) \ {x, y} = {z} := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro h <;> omega
  have d6 : ({x, y, z} : Labels) \ {x, z} = {y} := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro h <;> omega
  have d7 : ({x, y, z} : Labels) \ {y, z} = {x} := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro h <;> omega
  have d8 : ({x, y, z} : Labels) \ {x, y, z} = ∅ := by simp
  rw [cumulant_eq m {x, y, z}, Finset.sum_erase_eq_sub (Finset.mem_powerset_self _)]
  simp only [Finset.sum_powerset_insert n1, Finset.sum_powerset_insert n2, hzpow,
    Finset.sum_insert n3, Finset.sum_singleton, insert_empty_eq,
    d1, d2, d3, d4, d5, d6, d7, d8]
  ring

private lemma core3 (m : ScalarMoment) {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (c : ℝ) (hc : 0 ≤ c)
    (hb : ∀ (b : Bool) (S : Labels), S ⊆ ({x, y, z} : Labels) → |m b S| ≤ 1)
    (ho : ∀ (b : Bool) (S : Labels), S ⊆ ({x, y, z} : Labels) → Odd S.card → |m b S| ≤ c) :
    |cumulant m {x, y, z}| ≤ 26 * c := by
  have sx : ({x} : Labels) ⊆ {x, y, z} := by simp
  have sy : ({y} : Labels) ⊆ {x, y, z} := by simp
  have sz : ({z} : Labels) ⊆ {x, y, z} := by simp
  have sxy : ({x, y} : Labels) ⊆ {x, y, z} := by simp
  have sxz : ({x, z} : Labels) ⊆ {x, y, z} := by simp
  have syz : ({y, z} : Labels) ⊆ {x, y, z} := by simp
  have hA : ({x, y, z} : Labels) ⊆ {x, y, z} := subset_refl _
  have e0 : (∅ : Labels) ⊆ {x, y, z} := Finset.empty_subset _
  have oddA : Odd ({x, y, z} : Labels).card := by
    rw [Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩]
    exact ⟨1, rfl⟩
  have odd1 : ∀ i : ℕ, Odd ({i} : Labels).card := fun i => by simp
  have h0 : |m true ∅| ≤ 1 := hb true ∅ e0
  have kE : |cumulant m ∅| ≤ 1 := by
    rw [cumulant_empty m]
    exact h0

  have k1x : |cumulant m {x}| ≤ 2 := by
    have := single_bound m x 1 h0 (hb true _ sx) (hb false _ sx)
    linarith
  have k1y : |cumulant m {y}| ≤ 2 := by
    have := single_bound m y 1 h0 (hb true _ sy) (hb false _ sy)
    linarith
  have k1z : |cumulant m {z}| ≤ 2 := by
    have := single_bound m z 1 h0 (hb true _ sz) (hb false _ sz)
    linarith
  have gx : |cumulant m {x}| ≤ 2 * c :=
    single_bound m x c h0 (ho true _ sx (odd1 x)) (ho false _ sx (odd1 x))
  have gy : |cumulant m {y}| ≤ 2 * c :=
    single_bound m y c h0 (ho true _ sy (odd1 y)) (ho false _ sy (odd1 y))
  have gz : |cumulant m {z}| ≤ 2 * c :=
    single_bound m z c h0 (ho true _ sz (odd1 z)) (ho false _ sz (odd1 z))

  have pxy : |cumulant m {x, y}| ≤ 6 :=
    pair_bound m hxy h0 (hb true _ sxy) (hb false _ sxy) (hb false _ sx) (hb false _ sy) k1x k1y
  have pxz : |cumulant m {x, z}| ≤ 6 :=
    pair_bound m hxz h0 (hb true _ sxz) (hb false _ sxz) (hb false _ sx) (hb false _ sz) k1x k1z
  have pyz : |cumulant m {y, z}| ≤ 6 :=
    pair_bound m hyz h0 (hb true _ syz) (hb false _ syz) (hb false _ sy) (hb false _ sz) k1y k1z

  have tA : |m true {x, y, z}| ≤ c := ho true _ hA oddA
  have t0 : |cumulant m ∅ * m false {x, y, z}| ≤ 1 * c :=
    abs_mul_le_aux kE (ho false _ hA oddA) zero_le_one
  have tx : |cumulant m {x} * m false {y, z}| ≤ 2 * c * 1 :=
    abs_mul_le_aux gx (hb false _ syz) (by linarith)
  have ty : |cumulant m {y} * m false {x, z}| ≤ 2 * c * 1 :=
    abs_mul_le_aux gy (hb false _ sxz) (by linarith)
  have tz : |cumulant m {z} * m false {x, y}| ≤ 2 * c * 1 :=
    abs_mul_le_aux gz (hb false _ sxy) (by linarith)
  have txy : |cumulant m {x, y} * m false {z}| ≤ 6 * c :=
    abs_mul_le_aux pxy (ho false _ sz (odd1 z)) (by norm_num)
  have txz : |cumulant m {x, z} * m false {y}| ≤ 6 * c :=
    abs_mul_le_aux pxz (ho false _ sy (odd1 y)) (by norm_num)
  have tyz : |cumulant m {y, z} * m false {x}| ≤ 6 * c :=
    abs_mul_le_aux pyz (ho false _ sx (odd1 x)) (by norm_num)
  rw [cumulant_three_eq m hxy hxz hyz, abs_le]
  constructor
  · linarith [(abs_le.mp tA).1, (abs_le.mp tA).2, (abs_le.mp t0).1, (abs_le.mp t0).2,
      (abs_le.mp tx).1, (abs_le.mp tx).2, (abs_le.mp ty).1, (abs_le.mp ty).2,
      (abs_le.mp tz).1, (abs_le.mp tz).2, (abs_le.mp txy).1, (abs_le.mp txy).2,
      (abs_le.mp txz).1, (abs_le.mp txz).2, (abs_le.mp tyz).1, (abs_le.mp tyz).2]
  · linarith [(abs_le.mp tA).1, (abs_le.mp tA).2, (abs_le.mp t0).1, (abs_le.mp t0).2,
      (abs_le.mp tx).1, (abs_le.mp tx).2, (abs_le.mp ty).1, (abs_le.mp ty).2,
      (abs_le.mp tz).1, (abs_le.mp tz).2, (abs_le.mp txy).1, (abs_le.mp txy).2,
      (abs_le.mp txz).1, (abs_le.mp txz).2, (abs_le.mp tyz).1, (abs_le.mp tyz).2]

public theorem TaylorOddCoefficient : SKSharp.Long.Taylor.OddCoefficientStatement := by
  intro d t ht hOdd
  unfold SKSharp.Long.Taylor.OddMoment at hOdd
  unfold SKSharp.Long.Taylor.OddCoefficient
  intro T A hcard hsize hfwd hlab u hBlocks
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  unfold SKSharp.Long.Taylor.OddBlocks at hBlocks
  have hφ : (0:ℝ) ≤ (SKUpper.varianceMap d.D u : ℝ) := (SKUpper.varianceMap d.D u).property.1
  have key := core3 (fun o U => d.Q.m d.D.profile.val
      (SKSharp.Heat.Sites.pair SKSharp.Long.Taylor.a SKSharp.Long.Taylor.b) o U T)
    hxy hxz hyz (t * (SKUpper.varianceMap d.D u : ℝ)) (mul_nonneg ht hφ)
    (fun o S _ => d.Q.abs_m d.D.profile.val
      (SKSharp.Heat.Sites.pair SKSharp.Long.Taylor.a SKSharp.Long.Taylor.b)
      le_rfl (fun w => (SKSharp.Heat.Sites.pair_abs SKSharp.Long.Taylor.a SKSharp.Long.Taylor.b w).le) o S T)
    (fun o S hS hodd => hOdd T _ hsize hfwd hlab o S hS u (hBlocks o S hS hodd))
  unfold SKSharp.Heat.Sites.scalarFactor
  linarith

end SKSharp.Long.Proofs
