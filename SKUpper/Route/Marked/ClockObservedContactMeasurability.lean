module
public import SKUpper.Route.Marked.ClockObservedContactScore
public import SKUpper.Route.Marked.ConditionalFeatureMaps

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory FourPapersCommon FiniteTerminalGenealogy QuantitativePaper QuantitativeFollowup
open SKUpper.Marked SKUpper.Marked.ClockRetained SpinGlass.AT
open scoped Classical

set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency true

namespace SKUpper.Route.MarkedHeat

private theorem measurable_jointIntegral {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] (f : X × Y → ℝ) (hf : Measurable f) :
    Measurable (fun x => ∫ y, f (x,y) ∂ν) :=
  (hf.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable

private theorem measurable_strictFutureAtEntrance {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (F : Configuration m → ℝ) (a : Level) (w : Level → ℝ) (hw : Measurable w) :
    Measurable (fun z : RowEntrance m => ∫ r in Ioi a,
      sourceFutureSquare R z.1 a r z.2 F * w r ∂parisiFreeMeasure R.μ R.s) := by
  let ν := (parisiFreeMeasure R.μ R.s).restrict (Ioi a)
  let := parisiFreeMeasure_finite R.μ R.s
  let φ : RowEntrance m × Level → ℝ := fun z => sourceFutureSquare R z.1.1 a z.2 z.1.2 F
  have hφ : Measurable φ := measurable_futureSquare_at (α := RowEntrance m × Level) R hR F
    (fun z => z.1.1) (fun _ => a) Prod.snd (fun z => z.1.2)
    measurable_fst.fst measurable_const measurable_snd measurable_fst.snd
  let f : RowEntrance m × Level → ℝ := fun z => φ z * w z.2
  have hf : Measurable f := hφ.mul (hw.comp measurable_snd)
  change Measurable (fun z : RowEntrance m => ∫ r, f (z,r) ∂ν)
  exact measurable_jointIntegral ν f hf

private theorem measurable_paidClockRows {Ω I J : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    (floor : ℝ) (spin : I → Ω → ℝ) (mean future : J → Ω → ℝ)
    (charge : J → ℝ) (oldWeight : I → I → ℝ) (mixedWeight : I → J → ℝ)
    (pairWeight : J → J → ℝ) (contactWeight : J → ℝ)
    (hs : ∀ i, Measurable (spin i)) (hm : ∀ p, Measurable (mean p)) (hf : ∀ p, Measurable (future p)) :
    Measurable (fun z => floor +
      ((∑ i, ∑ l, if i=l then 0 else spin i z * spin l z * oldWeight i l) -
        2*(∑ i, ∑ p, spin i z * (charge p * mean p z) * mixedWeight i p) +
        (∑ p, ∑ r, (charge p * mean p z) * (charge r * mean r z) * pairWeight p r) +
        (∑ p, charge p * (contactWeight p * (mean p z)^2)) +
        (∑ p, charge p * future p z))) := by
  have h₁ : Measurable (fun z => ∑ i : I, ∑ l : I, if i=l then 0 else spin i z * spin l z * oldWeight i l) := by
    apply Finset.measurable_fun_sum _ (fun i _ => Finset.measurable_fun_sum _ (fun l _ => ?_))
    by_cases he : i = l
    · simpa only [ite_eq_left he] using (measurable_const (a:=0) : Measurable (fun _ : Ω => (0:ℝ)))
    · simpa only [ite_eq_right he,Pi.mul_apply] using ((hs i).mul (hs l)).mul_const (oldWeight i l)
  have h₂ : Measurable (fun z => ∑ i : I, ∑ p : J, spin i z * (charge p * mean p z) * mixedWeight i p) :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun p _ =>
      ((hs i).mul ((hm p).const_mul (charge p))).mul_const _
  have h₃ : Measurable (fun z => ∑ p : J, ∑ r : J, (charge p * mean p z) * (charge r * mean r z) * pairWeight p r) :=
    Finset.measurable_fun_sum _ fun p _ => Finset.measurable_fun_sum _ fun r _ =>
      (((hm p).const_mul (charge p)).mul ((hm r).const_mul (charge r))).mul_const _
  have h₄ : Measurable (fun z => ∑ p : J, charge p * (contactWeight p * (mean p z)^2)) :=
    Finset.measurable_fun_sum _ fun p _ => ((hm p).pow_const 2 |>.const_mul _).const_mul (charge p)
  have h₅ : Measurable (fun z => ∑ p : J, charge p * future p z) :=
    Finset.measurable_fun_sum _ fun p _ => (hf p).const_mul (charge p)
  exact (measurable_const (a:=floor)).add ((((h₁.sub (h₂.const_mul 2)).add h₃).add h₄).add h₅)

theorem measurable_clockObservedContactScore (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R)
    {k : ℕ} (G : OriginalTree k) (color : Fin 2) (α : ℝ) : Measurable (clockObservedContactScore D R G color α) := by
  let m := (D.N-1)+2
  let a := fun n => Paper.parisiCDF R.μ (G.level (n+1))
  let Q := fun n => α * extendedMean D (G.level n)
  let F := finiteClockSiteFeature (probeSite D color)
  let leaves := observationLeaves G.tree
  let charges := finiteCascadeVertexCharges a R.s G.tree
  let Ω := ObservedTreeSample m k charges.length
  let t (i : Fin leaves.length) := observationLeafVertex G.tree leaves[i.val]
  let v (p : Fin charges.length) := charges[p.val].2
  let c (p : Fin charges.length) := charges[p.val].1
  let w (u v : FiniteCascadeRecordVertex G.tree) := Q (finiteCascadeCommonPathDepth G.tree u v)
  let f (i : Fin leaves.length) (z : Ω) := F (z.2.1 (G.labels.symm leaves[i.val]))
  let entrance (p : Fin charges.length) (z : Ω) : RowEntrance m := (z.1,z.2.2 p)
  let mean (p : Fin charges.length) (z : Ω) := sourceConditionalMean R z.1 (G.level (v p).depth) (z.2.2 p) F
  let future (p : Fin charges.length) (z : Ω) :=
    ∫ r in Ioi (G.level (v p).depth), sourceFutureSquare R z.1 (G.level (v p).depth) r (z.2.2 p) F *
      (α*extendedMean D r) ∂parisiFreeMeasure R.μ R.s
  have hs (i : Fin leaves.length) : Measurable (f i) := by
    have hSpin : Measurable (fun z : Ω => z.2.1 (G.labels.symm leaves[i.val])) :=
      (measurable_pi_apply (G.labels.symm leaves[i.val])).comp measurable_snd.fst
    have hProbe : Measurable (fun σ : SourceSpin D => F σ) := measurable_of_finite _
    exact hProbe.comp hSpin
  have hE (p : Fin charges.length) : Measurable (entrance p) := measurable_fst.prodMk
    ((measurable_pi_apply p).comp measurable_snd.snd)
  have hm (p : Fin charges.length) : Measurable (mean p) :=
    measurable_conditionalMean_at (α := Ω) R hR F Prod.fst (fun _ => G.level (v p).depth)
      (fun z => z.2.2 p) measurable_fst measurable_const (hE p).snd
  have hf (p : Fin charges.length) : Measurable (future p) := by
    let w : Level → ℝ := fun r => α*extendedMean D r
    have hw : Measurable w := (measurable_extendedMean D).const_mul α
    let U : RowEntrance m → ℝ := fun z => ∫ r in Ioi (G.level (v p).depth),
      sourceFutureSquare R z.1 (G.level (v p).depth) r z.2 F * w r ∂parisiFreeMeasure R.μ R.s
    have hU : Measurable U := measurable_strictFutureAtEntrance R hR F (G.level (v p).depth) w hw
    change Measurable (U ∘ entrance p)
    exact hU.comp (hE p)
  have h := measurable_paidClockRows (Ω:=Ω) (I:=Fin leaves.length) (J:=Fin charges.length)
    (α*R.s) f mean future c
    (fun i l => w (t i) (t l)) (fun i p => w (t i) (v p)) (fun p r => w (v p) (v r))
    (fun p => Paper.parisiCDF R.μ (G.level (v p).depth)*Q (v p).depth) hs hm hf
  change Measurable (fun z : Ω => clockObservedContactScore D R G color α z)
  simp only [clockObservedContactScore]
  simpa only [f,mean,future,c,w,t,v,Q,F,leaves,charges,a] using h

end SKUpper.Route.MarkedHeat
