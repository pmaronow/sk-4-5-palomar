module
public import Tiles

@[expose] public section

open MeasureTheory SKUpper Set SKSharp.Scalar
namespace SKSharp
noncomputable section

variable {β B M L δ R : ℝ} {J : Core β} {n : ℕ} {l : Fin n → ℝ} {O : Trial}

def Formula {s : ℝ} (p : Profile s) (f : ℝ → ℝ) (l : Fin n → ℝ) (L δ : ℝ)
    (v : Fin n → Bool) :=
  ∀ x ∈ Icc (0:ℝ) 1, Paper.parisiCDF p.val x = f x + taps l L δ v x

structure Design (O : Trial) (J : Core β) (l : Fin n → ℝ) (B M L δ R : ℝ) : Prop where
  beta : O.β = β
  tiling : Tiling J l L
  shape : ShapeBound M
  floor : O.s ≤ equilibrium β J.a
  spread : 0 < R
  top : J.c ≤ J.q-R
  height : L ≤ δ
  small : 10*M*δ ≤ J.k
  lipschitz : 2*J.H+M ≤ B
  mass : 2 ≤ B*equilibrium β J.a
  density : 1 ≤ (J.c-J.a)/6*B*(J.k/2)

namespace Design

variable (d : Design O J l B M L δ R)

include d

theorem hot : 0 < β := d.beta ▸ O.positiveBeta
theorem positive : 0 < B := by linarith [J.bound,d.shape.pos,d.lipschitz]

theorem smoothEq (x : ℝ) (hx : x ∈ Icc J.a J.c) :
    J.spreadCDF O.s R x = equilibrium β x :=
  (J.spreadBefore d.hot _ d.spread (J.inside hx).1.le (hx.2.trans d.top)).trans
    (J.coreEq d.floor hx)

theorem make (v : Fin n → Bool) (f : ℝ → ℝ) (hf : Monotone f)
    (he : ∀ x ∈ Icc J.a J.c, f x = equilibrium β x)
    (h₀ : O.s ≤ f 0) (h₁ : f 1 = 1) (hc : ∀ x, ContinuousWithinAt f (Ici x) x) :
    ∃ p : Profile O.s, Formula p f l L δ v := by
  have hm (x y : ℝ) (hxy : x ≤ y) :=
    d.tiling.increments (d.tiling.length.trans_le d.height) d.shape d.small v hf he x y hxy
  have hz : taps l L δ v 0 = 0 := d.tiling.off v (fun h => J.start.not_gt h.1)
  have ht : taps l L δ v 1 = 0 :=
    d.tiling.off v (fun h => (J.interior.trans J.top.2).not_gt h.2)
  have h : Monotone (fun x => f x+taps l L δ v x) := by
    intro x y hxy
    dsimp only
    linarith only [(hm x y hxy).1,hf hxy]
  obtain ⟨μ,hμ⟩ := realize h.measurable (h.monotoneOn _)
    (by rw [hz,add_zero]; exact O.floorRange.1.le.trans h₀)
    (by rw [ht,add_zero,h₁]) (fun x => (hc x).add (tapsCont l L δ v).continuousWithinAt)
  refine ⟨⟨μ,?_⟩,hμ⟩
  rw [QuantitativePaper.mem_scalarFloor_iff,QuantitativePaper.zeroMass_eq_parisiCDF_zero,
    hμ 0 ⟨le_rfl,zero_le_one⟩,hz,add_zero]
  exact h₀

theorem both (v : Fin n → Bool) :
    (∃ p : Profile O.s, Formula p (initial β O.s) l L δ v) ∧
    (∃ m : Profile O.s, Formula m (J.spreadCDF O.s R) l L δ v) := by
  have hs := (floorBound O).2
  have h1 := J.top.2.le
  constructor
  · refine d.make v _ (initialMono _ _) (fun _ hx => J.coreEq d.floor hx) (le_max_left _ _) ?_
      (fun x => continuousWithinAt_const.max (FRSB.parisiCDF_right_continuous _ x))
    rw [initial,J.tail h1,max_eq_right hs]
  · exact d.make v _ (J.spreadMono d.hot _ d.spread) d.smoothEq (le_max_left _ _)
      (J.spreadAt hs d.spread h1) (fun _ => (J.spreadCont d.hot O.s R).continuousWithinAt)

theorem move (v : Fin n → Bool) {p m : Profile O.s}
    (hp : Formula p (initial β O.s) l L δ v)
    (hm : Formula m (J.spreadCDF O.s R) l L δ v) :
    rankDistanceSq O.s (canonicalFreeRank (atProfile O m))
      (canonicalFreeRank (atProfile O p)) ≤ R^2 := by
  have hs := (floorBound O).2
  apply rankMotion O p m d.spread.le
  · intro x hx
    rw [hp _ hx,hm _ hx]
    exact add_le_add (J.spreadAbove d.hot hs d.spread hx.1) le_rfl
  intro x hx
  rcases le_or_gt x (J.q-R) with h|h
  · apply le_trans _ (Paper.parisiCDF_monotone p.val (le_add_of_nonneg_right d.spread.le))
    rw [hp _ hx,hm _ hx,J.spreadBefore d.hot _ d.spread hx.1 h]
  have hh : Paper.parisiCDF p.val J.q = 1 := by
    rw [hp _ (Ioo_subset_Icc_self J.top),initial,J.tail le_rfl,max_eq_right hs,
      d.tiling.off v (fun h => J.interior.not_gt h.2),add_zero]
  exact (Paper.parisiCDF_le_one _ _).trans (hh.symm.trans_le
    (Paper.parisiCDF_monotone p.val (by linarith)))

theorem law (v : Fin n → Bool) {m : Profile O.s}
    (hm : Formula m (J.spreadCDF O.s R) l L δ v) :
    (1:Level) ∉ freeSupport (atProfile O m) ∧
    ∀ z : Level, z ≠ 0 → (m.val : Measure Level) {z} = 0 := by
  have hq : Paper.parisiCDF m.val J.q = 1 := by
    rw [hm _ (Ioo_subset_Icc_self J.top),J.spreadAt (floorBound O).2 d.spread le_rfl,
      d.tiling.off v (fun h => J.interior.not_gt h.2),add_zero]
  refine ⟨belowOne _ J.top.2 hq,diffuse m.val ?_⟩
  intro x hx
  rcases lt_or_ge x 1 with h|h
  · refine ((J.spreadCont d.hot O.s R).continuousAt.add (tapsCont l L δ v).continuousAt).congr ?_
    filter_upwards [Icc_mem_nhds hx h] with y hy
    exact (hm y hy).symm
  refine (continuousAt_const (y := (1:ℝ))).congr ?_
  filter_upwards [Ioi_mem_nhds (J.top.2.trans_le h)] with y hy
  exact le_antisymm (hq.symm.trans_le (Paper.parisiCDF_monotone m.val (le_of_lt hy)))
    (Paper.parisiCDF_le_one _ _)

theorem increments (v : Fin n → Bool) {m : Profile O.s}
    (hm : Formula m (J.spreadCDF O.s R) l L δ v)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    let e := Paper.parisiCDF m.val y - Paper.parisiCDF m.val x
    let f := J.spreadCDF O.s R
    4*(f y-f x) ≤ 5*e ∧ 5*e ≤ 6*(f y-f x) := by
  rw [hm _ hx,hm _ hy]
  exact d.tiling.increments (d.tiling.length.trans_le d.height) d.shape d.small v
    (J.spreadMono d.hot _ d.spread) d.smoothEq x y hxy

theorem dominates (v : Fin n → Bool) {m : Profile O.s}
    (hm : Formula m (J.spreadCDF O.s R) l L δ v) :
    (∑ i, window (l i) L) ≤ ENNReal.ofReal (B*n) • freeMeasure (atProfile O m) := by
  have hB := d.positive
  have hk := J.positive
  have hn : 1 ≤ L * (B*n) * (J.k/2) :=
    d.density.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right d.tiling.cover hB.le) (by positivity : 0 ≤ J.k/2)).trans_eq (by ring))
  refine coreWindows _ l d.tiling.length hB.le hn (fun i =>
    Ioc_subset_Ioc ((d.tiling.inside i (left_mem_Icc.mpr (by linarith [d.tiling.length]))).1)
      ((d.tiling.inside i (right_mem_Icc.mpr (by linarith [d.tiling.length]))).2))
    d.tiling.separate (coreMass _ J.start J.width.le (by positivity) ?_ ?_)
  · exact ((J.spreadCont d.hot O.s R).add (tapsCont l L δ v)).continuousOn.congr
      (fun x hx => hm _ (Ioo_subset_Icc_self (J.inside hx)))
  · intro x hx y hy hxy
    have h := (d.increments v hm x (Ioo_subset_Icc_self (J.inside hx)) y
      (Ioo_subset_Icc_self (J.inside hy)) hxy).1
    rw [d.smoothEq _ hx,d.smoothEq _ hy] at h
    change J.k/2 * (y-x) ≤ Paper.parisiCDF m.val y-Paper.parisiCDF m.val x
    linarith only [h,J.lower _ hx _ hy hxy,mul_nonneg hk.le (sub_nonneg.mpr hxy)]

def cells (d : Design O J l B M L δ R) (m : (Fin n → Bool) → Profile O.s)
    (hm : ∀ v, Formula (m v) (J.spreadCDF O.s R) l L δ v) : Cells O n B L δ where
  smooth := m
  left := l
  base := J.spreadCDF O.s R
  location i := by
    have hu := d.tiling.inside i
    refine ⟨hu.trans J.inside,J.spreadMono d.hot O.s d.spread,fun y hy z hz => ?_⟩
    rw [d.smoothEq _ (hu hy),d.smoothEq _ (hu hz)]
    exact (J.lip _ (hu hz) _ (hu hy)).trans
      (mul_le_mul_of_nonneg_right (by linarith [J.bound,d.lipschitz,d.shape.pos]) (abs_nonneg _))
  positive i := by
    have hx := d.tiling.inner i (left_mem_Icc.mpr (by linarith [d.tiling.length]))
    rw [d.smoothEq _ hx]
    exact d.mass.trans (mul_le_mul_of_nonneg_left
      (Paper.parisiCDF_monotone _ hx.1) d.positive.le)
  interior v := (d.law v (hm v)).1
  noAtoms v := (d.law v (hm v)).2
  band v i x hx := by
    rw [hm v _ (Ioo_subset_Icc_self (J.inside (d.tiling.inside i hx))),d.tiling.one v i hx]
    rfl
  outside v x hx h := by
    rw [hm v x hx,tapsZero d.tiling.length v (fun i h' => h i (Ioo_subset_Ioc_self h')),add_zero]
  increments v := d.increments v (hm v)
  density v := d.dominates v (hm v)

end Design

theorem rawPrice (hβ : 1 < β) (J : Core β) (hm : ShapeBound M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} {l : Fin n → ℝ} {O : Trial} {B L δ R : ℝ},
      Design O J l B M L δ R → ∀ (v : Fin n → Bool) (p : Profile O.s),
        Formula p (initial β O.s) l L δ v → scalarExcess β p.val ≤ K*(O.s+δ^2*L^4) := by
  obtain ⟨K,hk,h⟩ := totalPrice hβ (show 0 ≤ 2*J.H+M by
    have := J.bound
    have := hm.pos
    positivity)
  refine ⟨K,hk,fun {n l O B L δ R} d v p hp => ?_⟩
  apply h l (fun i => signVal (v i)) p.val L δ O.s d.tiling.length d.height d.tiling.total
    O.floorRange.1.le (fun i => absSign (v i))
  · exact d.tiling.onCell d.height hm le_rfl v _ fun x hx => by
      rw [hp _ (Ioo_subset_Icc_self (J.inside hx)),J.coreEq d.floor hx]
  intro x hx
  rw [hp x hx]
  change |initial β O.s x + taps l L δ v x - equilibrium β x - taps l L δ v x| ≤ _
  rw [add_sub_right_comm,add_sub_cancel_right]
  exact clip O.floorRange.1.le β x

end
end SKSharp
