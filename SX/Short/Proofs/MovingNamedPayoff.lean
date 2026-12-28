module
public import SX.Short.Statements.MovingDistinct
public import KScalarExteriorSlope
public import KScalarExteriorShapePayoff
public import KSitesAnchoredExterior
public import ShortThermalJetBV
public import SitesClipped
public import SidesGrowth
public import KSpineShapePlug
public import KChoiceFrameMeas
public import KCompactClockGate
public import KSpineOutsideVariation
public import KSitesImageClock
public import HeatCompactMarks

namespace SKSharp.Short.Proofs

open MeasureTheory Set SKUpper
open scoped Classical
open SKSharp SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Sites SKSharp.Scalar

private theorem speed_window_aux (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ0 : 0 ≤ D.ρ)
    (hρ1 : D.ρ ≤ 1/2) :
    D.β^2/2 ≤ SKUpper.scalarSpeed D ∧ SKUpper.scalarSpeed D ≤ D.β^2 := by
  have hN' : (2:ℝ) ≤ (D.N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < D.N := by linarith
  have hNne : (D.N:ℝ) ≠ 0 := hNpos.ne'
  have hq0 : 0 ≤ (1 - D.ρ)/(D.N:ℝ) := div_nonneg (by linarith) hNpos.le
  have hq1 : (1 - D.ρ)/(D.N:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ hNpos]
    nlinarith
  have key : SKUpper.scalarSpeed D = D.β^2 * (1 - (1 - D.ρ)/(D.N:ℝ)) := by
    unfold SKUpper.scalarSpeed SKUpper.fieldSpeed SKUpper.incidentVariance SKUpper.oldTime
    field_simp
    ring
  have hb : 0 ≤ D.β^2 := sq_nonneg _
  rw [key]
  constructor
  · nlinarith
  · nlinarith

private theorem cut_comb_cons {X : Type} (a : ClockLevel) (p : Level × X × X)
    (L : Placement.Observations X) :
    Spine.cut a (Placement.comb (p :: L)) = Spine.cut p.1 (Placement.comb L) := by
  obtain ⟨q, c, d⟩ := p
  rfl

private theorem cut_comb_ofFn {X : Type} : ∀ (k : ℕ) (a : ClockLevel)
    (F : Fin (k+1) → Level × X × X),
    Spine.cut a (Placement.comb (List.ofFn F)) = (F (Fin.last k)).1
  | 0, a, F => by
    rw [List.ofFn_succ, cut_comb_cons]
    rfl
  | k+1, a, F => by
    rw [List.ofFn_succ, cut_comb_cons, cut_comb_ofFn k (F 0).1 (fun i => F i.succ)]
    rfl

section Helpers

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x} {h : ℕ}

private theorem cut_spine (d : MovingProbe f h) (hs : d.strict) :
    d.spine.cut 0 = varianceMap x.D d.t := by
  obtain ⟨i, hi⟩ := d.last
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by have := i.pos; omega⟩
  have hc : (List.ofFn d.v ++ [d.t]).Pairwise (· ≤ ·) := d.chart.1
  have hle : ∀ j, d.v j ≤ d.t := fun j =>
    (List.pairwise_append.1 hc).2.2 (d.v j) (List.mem_ofFn.2 ⟨j, rfl⟩) d.t
      (List.mem_singleton_self _)
  have hmono : ∀ j, d.v j ≤ d.v (Fin.last k) := fun j => by
    rcases (Fin.le_last j).lt_or_eq with hlt | heq
    · exact le_of_lt (List.pairwise_ofFn.1 hs hlt)
    · rw [heq]
  have hlast : d.v (Fin.last k) = d.t :=
    le_antisymm (hle _) (by rw [← hi]; exact hmono i)
  unfold MovingProbe.spine SKSharp.jointPast
  rw [cut_comb_ofFn]
  show varianceMap x.D (d.v (Fin.last k)) = _
  rw [hlast]

private theorem project_sum (d : MovingProbe f h) (hs : d.strict) (y : Level) :
    MovingPlacement.project d y = ∑ i, Set.indicator {d.v i} (fun _ => d.pair (d.v i)) y := by
  have hinj : Function.Injective d.v := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := List.pairwise_ofFn.1 hs hlt
      rw [hij] at this
      exact lt_irrefl _ this
    · have := List.pairwise_ofFn.1 hs hlt
      rw [hij] at this
      exact lt_irrefl _ this
  unfold MovingPlacement.project
  split_ifs with hy
  · obtain ⟨j, rfl⟩ := hy
    rw [Finset.sum_eq_single j]
    · rw [Set.indicator_of_mem (Set.mem_singleton _)]
    · intro i _ hij
      rw [Set.indicator_of_notMem]
      intro hm
      exact hij (hinj (Set.mem_singleton_iff.1 hm).symm)
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · symm
    apply Finset.sum_eq_zero
    intro i _
    rw [Set.indicator_of_notMem]
    intro hm
    exact hy ⟨i, (Set.mem_singleton_iff.1 hm).symm⟩

private theorem project_measurable (d : MovingProbe f h) (hs : d.strict) :
    Measurable (MovingPlacement.project d) := by
  have hfun : MovingPlacement.project d =
      fun y => ∑ i, Set.indicator {d.v i} (fun _ => d.pair (d.v i)) y :=
    funext (project_sum d hs)
  rw [hfun]
  exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator (measurableSet_singleton _))

private theorem project_bound (d : MovingProbe f h) (hs : d.strict) (y : Level) :
    |MovingPlacement.project d y| ≤ ∑ i, |d.pair (d.v i)| := by
  rw [project_sum d hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hm : y ∈ ({d.v i} : Set Level)
  · rw [Set.indicator_of_mem hm]
  · rw [Set.indicator_of_notMem hm, abs_zero]
    exact abs_nonneg _

private theorem symm_one (f : ShortFrame x) :
    (trialClockEquiv x.D f.hc).symm 1 = 1 := by
  rw [Homeomorph.symm_apply_eq]
  have h1 : varianceMap x.D 1 = 1 := f.hc.2.2.2.2.2.2.1
  have h2 := congrFun (trialClockEquiv_eq x.D f.hc) 1
  rw [h2, h1]

private theorem level_eq (f : ShortFrame x) (d : MovingProbe f h) (e : Option Bool)
    (P : Spine (MovingPlacement.N h)) :
    MovingPlacement.project d (MovingPlacement.level (MovingPlacement.view d e P)) =
      MovingPlacement.project d ((trialClockEquiv x.D f.hc).symm
        ((P.plug (exteriorLeaf 0 e)).sharedLevel (mark 0 false) (mark 0 true))) := by
  unfold MovingPlacement.level MovingPlacement.view
  rw [CompactTree.retime_sharedLevel _ (symm_one f)]

private theorem project_view_measurable (f : ShortFrame x) (d : MovingProbe f h) (hs : d.strict)
    (e : Option Bool) :
    SpineTestMeasurable (fun _ : Unit => fun P : Spine (MovingPlacement.N h) =>
      MovingPlacement.project d (MovingPlacement.level (MovingPlacement.view d e P))) := by
  intro S
  let F : CompactTree (MovingPlacement.N h) → ℝ := fun T =>
    MovingPlacement.project d ((trialClockEquiv x.D f.hc).symm
      (T.sharedLevel (mark 0 false) (mark 0 true)))
  have hF : TreeTestMeasurable (fun _ : Unit => F) := by
    intro t
    have := CompactShape.clockBorel t
    exact (project_measurable d hs).comp (((trialClockEquiv x.D f.hc).symm.continuous.measurable).comp
      ((CompactShape.continuous_sharedLevel (mark 0 false) (mark 0 true) t).measurable.comp
        measurable_snd))
  have hcm := SpineShape.plug_clockMeasurable S
    (Prod.snd : Unit × SpineShape.clocks S → SpineShape.clocks S) measurable_snd
    (CompactTree.ClockMeasurable.const (exteriorLeaf 0 e))
  have htest := hcm.test hF
  show Measurable (fun p : Unit × SpineShape.clocks S =>
    MovingPlacement.project d (MovingPlacement.level (MovingPlacement.view d e (S.realize p.2))))
  have heq : (fun p : Unit × SpineShape.clocks S =>
      MovingPlacement.project d (MovingPlacement.level (MovingPlacement.view d e (S.realize p.2)))) =
      fun z => F ((S.realize z.2).plug (exteriorLeaf 0 e)) := by
    funext p
    exact level_eq f d e (S.realize p.2)
  rw [heq]
  exact htest

private theorem slope_meas (d : MovingProbe f h) (hβ : siteScalarBeta x.D ≠ 0) (e : Option Bool)
    (q : Level) :
    SpineTestMeasurable (fun _ : Unit => fun P : Spine (MovingPlacement.N h) =>
      MovingPlacement.slope d q e P) :=
  (anchoredExteriorSlope_measurable (siteScalarBeta x.D) hβ (imageProfile x.D)
    (MovingPlacement.A d) (exteriorMarkerMask 0 e) (d.spine.cut 0) e.isSome).specialize
    (varianceMap x.D q)

private theorem delta_meas (d : MovingProbe f h) (hβ : siteScalarBeta x.D ≠ 0) (e : Option Bool)
    (a b : Level) :
    SpineTestMeasurable (fun _ : Unit => fun P : Spine (MovingPlacement.N h) =>
      MovingPlacement.delta d a b e P) :=
  fun S => ((slope_meas d hβ e b) S).sub ((slope_meas d hβ e a) S)

private theorem delta_bound {B₀ : ℝ} {R : ℕ → ℝ} (d : MovingProbe f h) (e : Option Bool)
    (a b : Level) (hβ : siteScalarBeta x.D ≠ 0) (hB : (siteScalarBeta x.D)^2 ≤ B₀^2)
    (hJ : Thermal.JetCaps (siteScalarBeta x.D) R) (hR0 : ∀ j, 0 ≤ R j)
    (htq : d.spine.cut 0 ≤ varianceMap x.D a) (hab : varianceMap x.D a ≤ varianceMap x.D b)
    (P : Spine (MovingPlacement.N h)) :
    |MovingPlacement.delta d a b e P| ≤
      |exteriorCovarianceRate B₀ R| * ((varianceMap x.D b : ℝ) - varianceMap x.D a) := by
  have hl := anchoredExteriorSlope_lip hβ hB hJ hR0 (imageProfile x.D) (MovingPlacement.A d)
    (exteriorMarkerMask 0 e) (d.spine.cut 0) e.isSome P (varianceMap x.D a) (varianceMap x.D b)
    htq hab
  have hd : (0:ℝ) ≤ (varianceMap x.D b : ℝ) - varianceMap x.D a := by
    have : (varianceMap x.D a : ℝ) ≤ varianceMap x.D b := by exact_mod_cast hab
    linarith
  have key : |MovingPlacement.delta d a b e P| = ‖MovingPlacement.delta d a b e P‖ :=
    (Real.norm_eq_abs _).symm
  rw [key]
  exact hl.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hd)

private theorem exterior_eq_charge (d : MovingProbe f h) (e : Option Bool)
    (P : Spine (MovingPlacement.N h)) (hU : MovingPlacement.Regular d (MovingPlacement.view d e P)) :
    exteriorPhysicalWeight x.D f.hc f.ht.1 d.G 0 e P =
      MovingPlacement.charge d (MovingPlacement.view d e P) := by
  have hn : (P.plug (exteriorLeaf 0 e)).labels.Nodup := by
    have h1 := hU.names
    rw [MovingPlacement.view, CompactTree.retime_labels] at h1
    exact h1
  have hl : ¬ (P.plug (exteriorLeaf 0 e)).shareLeaf (mark 0 false) (mark 0 true) := by
    have h1 := hU.live
    rw [MovingPlacement.view, CompactTree.retime_shareLeaf] at h1
    exact h1
  have hl' := hU.live
  unfold Sites.exteriorPhysicalWeight Sites.scalarClockResponse MovingPlacement.charge
    Sites.observedCharge
  have hA : (P.plug (exteriorLeaf 0 e)).labels.Nodup ∧
      ¬ (P.plug (exteriorLeaf 0 e)).shareLeaf (mark 0 false) (mark 0 true) := ⟨hn, hl⟩
  simp only [hA, hl', ↓reduceIte]
  show clipped x.D f.ht.1 d.G 0 (MovingPlacement.view d e P) = _
  exact clipped_ordered _ _ _ _ _ (Deletion.from_strict hU.ordered)

end Helpers

private theorem price_mono_aux (C : ℝ) (hC : 0 ≤ C) (h k : ℕ) (hk : ⌈C⌉₊ ≤ k) :
    C ≤ Sides.price h k := by
  refine (Sides.Small.fixed h hC).2.trans ?_
  unfold Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hk)

private theorem change_ok {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x} {h : ℕ}
    (d : MovingProbe f h) (hs : d.strict) (hβ : siteScalarBeta x.D ≠ 0) (a b : Level)
    (e : Option Bool) (C : ℝ) (hC : ∀ P, ‖exteriorPhysicalWeight x.D f.hc f.ht.1 d.G 0 e P‖ ≤ C)
    (Bδ : ℝ) (hδ : ∀ P, |MovingPlacement.delta d a b e P| ≤ Bδ) :
    MovingPlacement.ok (MovingPlacement.change d a b e) := by
  unfold MovingPlacement.ok
  refine ⟨?_, (C + ∑ i, |d.pair (d.v i)|) * Bδ, fun P => ?_⟩
  · intro S
    have hW := (Sites.exteriorPhysicalWeight_measurable (E := Unit) x.D f.hc f.ht.1 d.G 0 e) S
    have hpr := (project_view_measurable f d hs e) S
    have hδm := (delta_meas d hβ e a b) S
    show Measurable (fun p : Unit × SpineShape.clocks S =>
      (exteriorPhysicalWeight x.D f.hc f.ht.1 d.G 0 e (S.realize p.2) -
        MovingPlacement.project d (MovingPlacement.level (MovingPlacement.view d e (S.realize p.2)))) *
        MovingPlacement.delta d a b e (S.realize p.2))
    exact (hW.sub hpr).mul hδm
  · have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC P)
    have hM0 : 0 ≤ ∑ i, |d.pair (d.v i)| := Finset.sum_nonneg fun i _ => abs_nonneg _
    show |(exteriorPhysicalWeight x.D f.hc f.ht.1 d.G 0 e P -
        MovingPlacement.project d (MovingPlacement.level (MovingPlacement.view d e P))) *
        MovingPlacement.delta d a b e P| ≤ _
    rw [abs_mul]
    refine mul_le_mul ?_ (hδ P) (abs_nonneg _) (add_nonneg hC0 hM0)
    calc |exteriorPhysicalWeight x.D f.hc f.ht.1 d.G 0 e P -
          MovingPlacement.project d (MovingPlacement.level (MovingPlacement.view d e P))|
        ≤ |exteriorPhysicalWeight x.D f.hc f.ht.1 d.G 0 e P| +
          |MovingPlacement.project d (MovingPlacement.level (MovingPlacement.view d e P))| :=
          abs_sub _ _
      _ ≤ C + ∑ i, |d.pair (d.v i)| :=
          add_le_add (by rw [← Real.norm_eq_abs]; exact hC P) (project_bound d hs _)

public theorem MovingNamedPayoff : SKSharp.MovingPlacement.MovingNamedPayoffStatement := by
  intro s
  have hβ1 : 1 < s.β := s.beta
  obtain ⟨R, hR0, hR⟩ := Thermal.windowJetCaps s.β (by linarith)
  filter_upwards [Filter.eventually_ge_atTop ⌈|exteriorCovarianceRate s.β R|⌉₊] with k hk
  refine Filter.Eventually.of_forall fun n => ?_
  intro x f h d
  unfold SKSharp.MovingPlacement.namedPrice
  intro hs a ha b hb
  have hN : x.D.N = n := x.time.1
  have hN2 : 2 ≤ x.D.N := by rw [hN]; exact x.size
  have hβD : x.D.β = s.β := x.time.2.1
  have hρD : x.D.ρ = x.ρ := x.time.2.2.1
  have hρ0 : 0 ≤ x.D.ρ := x.D.timeRange.1
  have hρ1 : x.D.ρ ≤ 1/2 := by rw [hρD]; exact x.ht
  obtain ⟨hl, hu⟩ := speed_window_aux x.D hN2 hρ0 hρ1
  rw [hβD] at hl hu
  have hpos : 0 < SKUpper.scalarSpeed x.D :=
    lt_of_lt_of_le (by have := pow_pos (by linarith : (0:ℝ) < s.β) 2; linarith) hl
  have hsq : siteScalarBeta x.D ^ 2 = SKUpper.scalarSpeed x.D := by
    unfold siteScalarBeta; exact Real.sq_sqrt hpos.le
  have hβpos : 0 < siteScalarBeta x.D := by
    unfold siteScalarBeta; exact Real.sqrt_pos.2 hpos
  have hβne : siteScalarBeta x.D ≠ 0 := hβpos.ne'
  have hB : (siteScalarBeta x.D)^2 ≤ s.β^2 := by rw [hsq]; exact hu
  have hJ : Thermal.JetCaps (siteScalarBeta x.D) R :=
    hR _ hβpos (by rw [hsq]; exact ⟨hl, hu⟩)
  have hm : StrictMono (varianceMap x.D) := f.hc.2.2.2.2.1
  have hcut := cut_spine d hs
  have hat : d.t < a := ha.1
  have hab : a ≤ b := hb.1
  have htq : d.spine.cut 0 ≤ varianceMap x.D a := by
    rw [hcut]; exact hm.monotone hat.le
  have hvab : varianceMap x.D a ≤ varianceMap x.D b := hm.monotone hab
  have hprice : |exteriorCovarianceRate s.β R| ≤ Sides.price h k :=
    price_mono_aux _ (abs_nonneg _) h k hk
  have hvd : (0:ℝ) ≤ (varianceMap x.D b : ℝ) - varianceMap x.D a := by
    have : (varianceMap x.D a : ℝ) ≤ varianceMap x.D b := by exact_mod_cast hvab
    linarith
  have hδb : ∀ e P, |MovingPlacement.delta d a b e P| ≤
      Sides.price h k * ((varianceMap x.D b : ℝ) - varianceMap x.D a) := fun e P =>
    (delta_bound d e a b hβne hB hJ hR0 htq hvab P).trans
      (mul_le_mul_of_nonneg_right hprice hvd)
  obtain ⟨C, hC0, hC⟩ := Sites.exteriorPhysicalWeight_bdd x.D f.hc f.ht.1 d.G 0
  refine ⟨fun e => ⟨delta_meas d hβne e a b, ⟨_, fun P => hδb e P⟩⟩,
    fun e P => hδb e P,
    fun e => change_ok d hs hβne a b e C (fun P => hC e P) _ (fun P => hδb e P),
    fun e P hU => ?_⟩
  show (exteriorPhysicalWeight x.D f.hc f.ht.1 d.G 0 e P -
      MovingPlacement.project d (MovingPlacement.level (MovingPlacement.view d e P))) *
      MovingPlacement.delta d a b e P =
    (MovingPlacement.charge d (MovingPlacement.view d e P) -
      MovingPlacement.project d (MovingPlacement.level (MovingPlacement.view d e P))) *
      MovingPlacement.delta d a b e P
  rw [exterior_eq_charge d e P hU]

end SKSharp.Short.Proofs
