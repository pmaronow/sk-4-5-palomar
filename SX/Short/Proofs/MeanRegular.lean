module
public import SX.Short.Statements.MeanHigh
public import HeatCubicEndpointFamily
public import HeatCubicTrialFamily
public import PlacementFlatten
public import HeatCompactChooseMeasure
public import SitesObserve

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.Sites

private lemma measurableSet_carrier_aux {s : SKSharp.ShortScope} {n : ℕ}
    (x : SKSharp.ShortCase s n) : MeasurableSet (SKSharp.Mean.carrier x) := by
  have h1 : MeasurableSet {q : Level | 0 < (q:ℝ)} :=
    measurableSet_lt measurable_const measurable_subtype_coe
  have h2 : MeasurableSet {q : Level | (q:ℝ) < 1} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  have h3 : MeasurableSet (freeSupport x.D) :=
    (Measure.isClosed_support (μ := freeMeasure x.D)).measurableSet
  exact (h1.inter h2).inter h3

private lemma clock_chart_aux {a : ℕ} (c : SKSharp.ShortPanel 0 a) (p : Level)
    (σ : Times) :
    c.clock (SKSharp.Mean.chart p) σ =
      Function.update (Function.update (Function.update σ c.p p) 0 0) 1 1 := by
  simp [SKSharp.ShortPanel.clock]

private lemma measurable_clock_aux {a : ℕ} (c : SKSharp.ShortPanel 0 a) :
    Measurable (fun z : Level × Times => c.clock (SKSharp.Mean.chart z.1) z.2) := by
  have e : (fun z : Level × Times => c.clock (SKSharp.Mean.chart z.1) z.2) =
      fun z : Level × Times =>
        Function.update (Function.update (Function.update z.2 c.p z.1) 0 0) 1 1 :=
    funext fun z => clock_chart_aux c z.1 z.2
  rw [e]
  have h1 : Measurable (fun z : Level × Times => Function.update z.2 c.p z.1) :=
    (measurable_update' (a := c.p)).comp (measurable_snd.prodMk measurable_fst)
  have h2 : Measurable (fun z : Level × Times =>
      Function.update (Function.update z.2 c.p z.1) 0 0) :=
    (measurable_update' (a := (0 : ClockLevel))).comp (h1.prodMk measurable_const)
  exact (measurable_update' (a := (1 : ClockLevel))).comp (h2.prodMk measurable_const)

private lemma panel_meas_aux {n : ℕ} {D : SKUpper.Trial} (ht : 0 < D.ρ)
    (Q : SKSharp.Heat.CompactRow n) (L : (SKSharp.JointName 0 → Bool) → ℝ)
    (hL : ∀ z, |L z| ≤ 1) (A : Finset ℕ) (w : SKSharp.Heat.CompactWeights)
    (hLw : Measurable w.left) (hRw : Measurable w.right) (R : SKSharp.ShortRoute 0) :
    Measurable (fun σ : Times =>
      Route.panel w (endpointCubicTest D ht Q id (fun _ => 1) L A) R σ) := by
  have hF := endpointCubicTest_measurable (Z := Unit) D ht Q id measurable_id
    (fun (_ : Unit) => fun _ => (1:ℝ)) (fun _ => measurable_const) L hL A
  have hP := Route.panel_family_measurable hLw hRw _ hF R
  have hpair : Measurable (fun σ : Times => ((), σ) : Times → Unit × Times) :=
    measurable_const.prodMk measurable_id
  exact hP.comp hpair

private lemma productMoment_eq_aux {D : SKUpper.Trial} (ht : 0 < D.ρ) (A : Finset ℕ)
    (T : SKSharp.Mean.Tree) (hT : T.orderedForks) :
    productMoment D ht (fun _ => 1) A T = endpointProductMoment D ht id (fun _ => 1) A T := by
  rw [endpointProductMoment_ordered D ht id (fun _ => 1) A T hT]
  rfl

private lemma endpoint_bound_aux {D : SKUpper.Trial} (ht : 0 < D.ρ) (A : Finset ℕ)
    (T : SKSharp.Mean.Tree) :
    ‖endpointProductMoment D ht id (fun _ => 1) A T‖ ≤ 1 * (2:ℝ) ^ A.card := by
  have h := endpointProductMoment_bound D ht id (B := 2) (C := 1) (by norm_num) (by norm_num)
    (fun y hy => by simpa using hy) (fun _ => (1:ℝ)) (fun _ => by simp) A T
  simpa using h

public theorem MeanRegular : SKSharp.Mean.RegularStatement := by
  intro s n x f a c R hmix hg u hu
  unfold SKSharp.Mean.regular
  unfold SKSharp.ShortPanel.mixed at hmix
  unfold SKSharp.Mean.smallPanel at hu
  unfold SKSharp.Mean.geometry at hg
  have hRmem : R ∈ c.rs := hmix.1
  have hu2 : ∀ (p : Level) (σ : Times),
      ‖c.coeff f R (SKSharp.Mean.chart p) σ‖ ≤ (2:ℝ) ^ u := fun p σ => by
    rw [Real.norm_eq_abs]
    exact hu.2 R hRmem p σ
  have hgeo : ∀ p ∈ SKSharp.Mean.carrier x, ∀ σ : Times,
      (¬ c.legal R (SKSharp.Mean.chart p) σ → c.coeff f R (SKSharp.Mean.chart p) σ = 0) ∧
      (c.legal R (SKSharp.Mean.chart p) σ → (c.tree R (SKSharp.Mean.chart p) σ).orderedForks) := by
    intro p hp σ
    exact ⟨(hg.2.2.2 p hp σ).1, fun hl => ((hg.2.2.2 p hp σ).2 hl).1⟩
  have : IsFiniteMeasure (freeMeasure x.D) := by
    unfold freeMeasure
    infer_instance
  have hLw := CompactWeights.ofFree_left_measurable x.D.s (freeMeasure x.D)
  have hRw := CompactWeights.ofFree_right_measurable x.D.s (freeMeasure x.D)
  have hL : ∀ z : SKSharp.JointName 0 → Bool,
      |(pair (none, false) (none, true) : (SKSharp.JointName 0 → Bool) → ℝ) z| ≤ 1 :=
    fun z => (pair_abs _ _ z).le
  have hPM : ∀ T : SKSharp.Mean.Tree, T.orderedForks →
      productMoment x.D f.ht.1 (fun _ => 1) (Finset.range a) T =
        endpointProductMoment x.D f.ht.1 id (fun _ => 1) (Finset.range a) T :=
    fun T hT => productMoment_eq_aux f.ht.1 (Finset.range a) T hT
  have hB : ∀ T : SKSharp.Mean.Tree,
      ‖endpointProductMoment x.D f.ht.1 id (fun _ => 1) (Finset.range a) T‖ ≤ 1 * (2:ℝ) ^ a :=
    fun T => by
      have h := endpoint_bound_aux f.ht.1 (Finset.range a) T
      simpa using h
  have hkey : ∀ z : Level × Times, SKSharp.Mean.reading f c R z =
      if z.1 ∈ SKSharp.Mean.carrier x then
        Route.panel (CompactWeights.ofFree x.D.s (freeMeasure x.D))
          (endpointCubicTest x.D f.ht.1 f.Q id (fun _ => 1)
            (pair (none, false) (none, true) : (SKSharp.JointName 0 → Bool) → ℝ)
            (Finset.range a))
          R (c.clock (SKSharp.Mean.chart z.1) z.2)
      else 0 := by
    intro z
    unfold SKSharp.Mean.reading
    split_ifs with hz
    · by_cases hl : c.legal R (SKSharp.Mean.chart z.1) z.2
      · have hT : (R.tree.retimeClocks (c.clock (SKSharp.Mean.chart z.1) z.2)).orderedForks :=
          (hgeo z.1 hz z.2).2 hl
        simp only [SKSharp.ShortPanel.coeff, SKSharp.ShortPanel.phys,
          SKSharp.ShortPanel.tree, Route.panel, endpointCubicTest]
        rw [hPM _ hT]
        ring
      · have h0 := (hgeo z.1 hz z.2).1 hl
        obtain ⟨d, hd, hna⟩ : ∃ d ∈ R.draws,
            ¬ d.Allows (c.clock (SKSharp.Mean.chart z.1) z.2) := by
          unfold SKSharp.ShortPanel.legal at hl
          simp only [not_forall] at hl
          obtain ⟨d', hd', hna'⟩ := hl
          exact ⟨d', hd', hna'⟩
        have hfac : Route.factor (CompactWeights.ofFree x.D.s (freeMeasure x.D))
            R (c.clock (SKSharp.Mean.chart z.1) z.2) = 0 := by
          unfold Route.factor
          exact List.prod_eq_zero (List.mem_map.mpr ⟨d, hd, by simp [Draw.gate, hna]⟩)
        rw [h0, zero_mul]
        unfold Route.panel
        rw [hfac, zero_mul]
    · rfl
  have hset : MeasurableSet {z : Level × Times | z.1 ∈ SKSharp.Mean.carrier x} :=
    (measurableSet_carrier_aux x).preimage measurable_fst
  have hpan : Measurable (fun z : Level × Times =>
      Route.panel (CompactWeights.ofFree x.D.s (freeMeasure x.D))
        (endpointCubicTest x.D f.ht.1 f.Q id (fun _ => 1)
          (pair (none, false) (none, true) : (SKSharp.JointName 0 → Bool) → ℝ)
          (Finset.range a))
        R (c.clock (SKSharp.Mean.chart z.1) z.2)) :=
    (panel_meas_aux f.ht.1 f.Q
      (pair (none, false) (none, true) : (SKSharp.JointName 0 → Bool) → ℝ) hL (Finset.range a)
      (CompactWeights.ofFree x.D.s (freeMeasure x.D)) hLw hRw R).comp
      (measurable_clock_aux c)
  have hmeas : Measurable (SKSharp.Mean.reading f c R) := by
    have e : SKSharp.Mean.reading f c R = fun z : Level × Times =>
        if z.1 ∈ SKSharp.Mean.carrier x then
          Route.panel (CompactWeights.ofFree x.D.s (freeMeasure x.D))
            (endpointCubicTest x.D f.ht.1 f.Q id (fun _ => 1)
              (pair (none, false) (none, true) : (SKSharp.JointName 0 → Bool) → ℝ)
              (Finset.range a))
            R (c.clock (SKSharp.Mean.chart z.1) z.2)
        else 0 :=
      funext hkey
    rw [e]
    exact Measurable.ite hset hpan measurable_const
  refine ⟨hmeas, (2:ℝ) ^ u * (1 * (2:ℝ) ^ a), by positivity, fun z => ?_⟩
  unfold SKSharp.Mean.reading
  split_ifs with hz
  · by_cases hl : c.legal R (SKSharp.Mean.chart z.1) z.2
    · have hT : (R.tree.retimeClocks (c.clock (SKSharp.Mean.chart z.1) z.2)).orderedForks :=
        (hgeo z.1 hz z.2).2 hl
      have hph : ‖c.phys f R (SKSharp.Mean.chart z.1) (fun _ => 1) z.2‖ ≤ 1 * (2:ℝ) ^ a := by
        unfold SKSharp.ShortPanel.phys SKSharp.ShortPanel.tree
        rw [hPM _ hT]
        exact hB _
      rw [norm_mul]
      exact mul_le_mul (hu2 z.1 z.2) hph (norm_nonneg _) (by positivity)
    · have h0 := (hgeo z.1 hz z.2).1 hl
      rw [h0, zero_mul, norm_zero]
      positivity
  · rw [norm_zero]
    positivity

end SKSharp.Short.Proofs
