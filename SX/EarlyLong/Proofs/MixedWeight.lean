module
public import SX.EarlyLong.Statements.Mixed
public import KPlacementRectangleWeight
public import HeatTwoCap
public import PlacementDomain
public import PlacementWeight
public import HeatCubicAssignment
public import UCoarseBand

namespace SKSharp.EarlyLong.Proofs

open Filter MeasureTheory Set SKUpper SKSharp.EL
open scoped Classical
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.Moving

private noncomputable def massCap : ℝ := (4:ℝ)^4 * (1 + 3 * (1 + ((11:ℕ):ℝ)))^4

private noncomputable def wOf (s : SKSharp.EL.Site) : CompactWeights :=
  CompactWeights.ofFree s.D.s (freeMeasure s.D)

private noncomputable def coeffProd (ds : List Draw) (w : CompactWeights) (σ : Times) : ℝ :=
  (ds.map fun P => P.coeff w σ).prod

private theorem lev_zero_ne_one : (0 : Level) ≠ 1 := by
  intro h
  have h' : (0:ℝ) = 1 := congrArg Subtype.val h
  norm_num at h'

private theorem clamp01 (y : Level) : clampLevel 0 1 y = y := by
  apply clampLevel_eq
  rw [Set.mem_Icc]
  exact ⟨show (0:ℝ) ≤ (y:ℝ) from y.2.1, show (y:ℝ) ≤ 1 from y.2.2⟩

private theorem telescope_bound (F L : Level → ℝ) (hL : Monotone L)
    (hLb : ∀ z, 0 ≤ L z ∧ L z ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ x y : Level, x ≤ y → |F y - F x| ≤ C * (L y - L x)) (S : Set Level) :
    eVariationOn F S ≤ ENNReal.ofReal C := by
  unfold eVariationOn
  refine iSup_le ?_
  rintro ⟨n, ⟨u, hu, -⟩⟩
  dsimp only
  calc ∑ i ∈ Finset.range n, edist (F (u (i+1))) (F (u i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (C * (L (u (i+1)) - L (u i))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal (hF _ _ (hu (Nat.le_succ i)))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, C * (L (u (i+1)) - L (u i))) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _
        exact mul_nonneg hC (sub_nonneg.mpr (hL (hu (Nat.le_succ i))))
    _ ≤ ENNReal.ofReal C := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum]
        have ht := Finset.sum_range_sub (fun i => L (u i)) n
        rw [ht]
        nlinarith [mul_nonneg hC (sub_nonneg.mpr (hLb (u n)).2), mul_nonneg hC (hLb (u 0)).1]

private theorem clock_bounds (D : Trial) (hC : Continuous (fun q : Level => cdf D q))
    (hφc : Continuous (varianceMap D)) (hφm : Monotone (varianceMap D)) (z : Level) :
    0 ≤ placementVariationClock D hC hφc hφm z ∧ placementVariationClock D hC hφc hφm z ≤ 1 := by
  rw [placementVariationClock_at]
  have hz : (0:ℝ) ≤ (z:ℝ) ∧ (z:ℝ) ≤ 1 := z.2
  have hc : cdf D z ∈ Icc (0:ℝ) 1 := ⟨Paper.parisiCDF_nonneg _ _, Paper.parisiCDF_le_one _ _⟩
  have hv : (varianceMap D z : ℝ) ∈ Icc (0:ℝ) 1 := (varianceMap D z).2
  constructor <;> linarith [hz.1, hz.2, hc.1, hc.2, hv.1, hv.2]

private theorem tree_size (r : SKSharp.EL.MixRoute) :
    (historyTree mLeft mRight r.pivot []).size = 3 := rfl

private theorem slots_length (r : SKSharp.EL.MixRoute) : r.slots.length = 4 := by
  have hp : ∀ i : ℕ, (SKSharp.Heat.MarkedNames.marks (O := JointName 0) i).length = 2 :=
    fun i => rfl
  have h := congrArg List.length r.template.tags_eq
  rw [List.length_map, SKSharp.Cavity.tags_len hp, Finset.card_pair r.diff] at h
  omega

private theorem route_facts (r : SKSharp.EL.MixRoute) :
    r.path.draws.length = 4 ∧ ∀ d ∈ r.path.draws, d.degree ≤ 11 := by
  obtain ⟨_, hlen, hdeg⟩ := route_size r.valid
  have hs := slots_length r
  refine ⟨by rw [hlen, hs], fun d hd => ?_⟩
  have h := hdeg d hd
  rw [tree_size r, hs] at h
  omega

private theorem birth_not_mem (r : SKSharp.EL.MixRoute) (hv : r.Valid) :
    r.birth ∉ ({0, r.pivot, 1} : Finset ClockLevel) := by
  intro hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h0 | hπ | h1
  · have hπ0 : (0 : ClockLevel) ≠ r.pivot := h0 ▸ r.different
    have key := hv.slot (fun _ => (1 : ClockLevel)) r.pivot
    rw [h0] at key
    unfold SKSharp.EL.MixRoute.assign at key
    rw [patchTimes_of_mem ({0, r.pivot, 1} : Finset ClockLevel) _ _
      (show (0 : ClockLevel) ∈ ({0, r.pivot, 1} : Finset ClockLevel) by simp),
      Function.update_of_ne hπ0] at key
    exact lev_zero_ne_one key
  · exact r.different hπ
  · have k1 := hv.slot (fun _ => (0 : ClockLevel)) r.pivot
    have k2 := hv.top (fun _ => (0 : ClockLevel)) r.pivot
    rw [h1] at k1
    exact lev_zero_ne_one (k1.symm.trans k2)

private theorem assign_update (r : SKSharp.EL.MixRoute) (hv : r.Valid) (σ : Times) (p z : Level) :
    r.assign (Function.update σ r.birth z) p = Function.update (r.assign σ p) r.birth z := by
  unfold SKSharp.EL.MixRoute.assign
  exact patchTimes_update _ _ _ (birth_not_mem r hv) z

private theorem fiber_ordConnected (r : SKSharp.EL.MixRoute) (hv : r.Valid) (σ : Times) (p : Level) :
    (r.fiber σ p).OrdConnected := by
  by_cases hp : p ∈ physicalInterior
  · have h : r.fiber σ p =
        SKSharp.Heat.Placement.domain 0 r.path.tree (r.assign σ p) r.birth := by
      ext z
      simp only [SKSharp.EL.MixRoute.fiber, SKSharp.EL.MixRoute.cell,
        SKSharp.EL.MixRoute.tree, Set.mem_ofPred_eq, assign_update r hv, hp, true_and,
        SKSharp.Heat.Placement.domain]
    rw [h]
    exact SKSharp.Heat.Placement.interval_domain _ _ _ _
  · have h : r.fiber σ p = ∅ := by
      ext z
      simp only [SKSharp.EL.MixRoute.fiber, SKSharp.EL.MixRoute.cell, Set.mem_ofPred_eq, hp,
        false_and, Set.mem_empty_iff_false]
    rw [h]
    exact Set.ordConnected_empty

private theorem factor_bound (s : SKSharp.EL.Site) (r : SKSharp.EL.MixRoute) (hv : r.Valid)
    (σ : Times) (p : Level) :
    VBound (r.fiber σ p) (r.factor s σ p) (max 1 massCap) := by
  have hφ : StrictMono (varianceMap s.D) := s.clock.2.2.2.2.1
  have hφc : Continuous (varianceMap s.D) := SKSharp.UpperFlank.varianceMap_continuous s.clock
  obtain ⟨hlen, hdeg⟩ := route_facts r
  have hR := draws_coeff_rectangle s.D hφc hφ s.transport (r.assign σ p) r.birth r.birth
    0 1 0 1 r.path.draws
  dsimp only at hR
  set Lc := placementVariationClock s.D s.transport.2.2.2.1 hφc hφ.monotone with hLc
  have hF : ∀ z, r.factor s σ p z =
      coeffProd r.path.draws (wOf s) (Function.update (r.assign σ p) r.birth z) := by
    intro z
    unfold SKSharp.EL.MixRoute.factor SKSharp.Heat.Placement.Route.multiplier coeffProd wOf
    rw [assign_update r hv σ p z]
  have hcap := draws_cap 11 r.path.draws hdeg
  have hp1 : (r.path.draws.map Draw.coefficientCap).prod ≤ (1 + 3 * (1 + ((11:ℕ):ℝ)))^4 := by
    have h := hcap.2
    rwa [hlen] at h
  have hC0 : 0 ≤ (4:ℝ)^r.path.draws.length * (r.path.draws.map Draw.coefficientCap).prod :=
    mul_nonneg (by positivity) hcap.1
  set C : ℝ := (4:ℝ)^r.path.draws.length * (r.path.draws.map Draw.coefficientCap).prod
    with hCdef
  have hCle : C ≤ massCap := by
    rw [hCdef, hlen]
    unfold massCap
    exact mul_le_mul_of_nonneg_left hp1 (by positivity)
  have hsize : ∀ y : Level,
      |coeffProd r.path.draws (wOf s) (Function.update (r.assign σ p) r.birth y)| ≤ C := by
    intro y
    have h := (hR.slice y).size 0
    simpa only [coeffProd, wOf, Function.update_idem, clamp01] using h
  have hinc : ∀ x y : Level, x ≤ y →
      |coeffProd r.path.draws (wOf s) (Function.update (r.assign σ p) r.birth y) -
        coeffProd r.path.draws (wOf s) (Function.update (r.assign σ p) r.birth x)|
        ≤ C * (Lc y - Lc x) := by
    intro x y hxy
    have h := (hR.increment x y hxy).size 0
    simpa only [coeffProd, wOf, Function.update_idem, clamp01] using h
  have hvar := telescope_bound
    (fun z => coeffProd r.path.draws (wOf s) (Function.update (r.assign σ p) r.birth z))
    Lc Lc.mono (fun z => clock_bounds s.D s.transport.2.2.2.1 hφc hφ.monotone z) hC0 hinc
    (r.fiber σ p)
  have hfun : r.factor s σ p =
      fun z => coeffProd r.path.draws (wOf s) (Function.update (r.assign σ p) r.birth z) :=
    funext hF
  unfold VBound
  refine ⟨fun z _ => ?_, ?_⟩
  · rw [hF z]
    exact (hsize z).trans (hCle.trans (le_max_right _ _))
  · rw [hfun]
    exact hvar.trans (ENNReal.ofReal_le_ofReal (hCle.trans (le_max_right _ _)))

public theorem MixedWeight : SKSharp.EL.MixedWeightStatement := by
  unfold SKSharp.EL.MixedWeightStatement
  exact ⟨max 1 massCap, le_max_left _ _,
    fun s r hv σ p => ⟨fiber_ordConnected r hv σ p, factor_bound s r hv σ p⟩⟩

end SKSharp.EarlyLong.Proofs
