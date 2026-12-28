module
public import SKUpper.Assemblies.VI.ReservedClassScalarScheduleV5
public import SKUpper.Statements.VI.ReservedClassChoiceSpanV6
public import SKUpper.Statements.III.MatchLabelledAncestorLevels
public import SKUpper.Definitions.Local.II.VarianceClock

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace SKUpper
open FourPapersCommon QuantitativePaper QuantitativeFollowup

theorem measurable_reservedObservedRelabelV6 {m k l : ℕ} (e : Fin k ≃ Fin l) :
    Measurable (reservedObservedRelabelV6 (m := m) e) :=
  measurable_fst.prodMk
    ((Measurable.of_eval fun j => (measurable_pi_apply (e j)).comp measurable_snd.fst).prodMk
      measurable_snd.snd)

namespace ReservedClassTermRelabelV6

variable {D : Trial} {strict : Bool} {c : Fin 13} {H J : HistoryTree 4}
  {X : ConnectedSummand H} {Y : ConnectedSummand J}
  (R : ReservedClassTermRelabelV6 D strict c X Y)

theorem pair (l r : Fin 4) (b : Fin 3) :
    (R.spin (X.pair l r b).1, R.spin (X.pair l r b).2) = Y.pair l r b := by
  fin_cases b
  · exact Prod.ext (R.original l) (R.original r)
  · exact R.first
  · exact R.second

private def imageOriginal (D : Trial) {k : ℕ} (G : OriginalTree k)
    (clock : VarianceClockGeometry D) : OriginalTree k :=
  { G with level := varianceMap D ∘ G.level
           schedule := ⟨clock.2.2.2.2.1.monotone.comp_antitone G.schedule.1,
             by rw [Function.comp_apply, G.schedule.2.1, clock.2.2.2.2.2.2.1],
             by rw [Function.comp_apply, G.schedule.2.2, clock.2.2.2.2.2.1]⟩ }

private def nativeSpinLaw {k : ℕ} (A : CascadeRow 1) (G : OriginalTree k) :
    Measure (Fin k → Configuration 1) :=
  (rawLaw A G.level G.tree).map (fun z i => spinAt (E := VectorBrownianSample 1) (G.labels i) z.2)

private theorem integral_nativeSpinLaw {k : ℕ} (A : CascadeRow 1) (G : OriginalTree k)
    (f : (Fin k → Configuration 1) → ℝ) :
    (∫ σ, f σ ∂nativeSpinLaw A G) =
      ∫ z, f (fun i => spinAt (E := VectorBrownianSample 1) (G.labels i) z.2) ∂rawLaw A G.level G.tree := by
  apply integral_map
  · exact (Measurable.of_eval fun i => (measurable_observationLeafSpin G.tree (G.labels i)).comp
      measurable_snd).aemeasurable
  · exact (measurable_of_finite f).aestronglyMeasurable

include R in

theorem scalar_eq (clock : VarianceClockGeometry D)
    (row : AdmissibleRow (responseScalarRow D)) (matchLaw : MatchLabelledAncestorLevelsStatement) :
    scalarSourceCumulant D X 0 1 = scalarSourceCumulant D Y 0 1 := by
  let A := responseScalarRow D
  let G := imageOriginal D X.history.original clock
  let L := imageOriginal D Y.history.original clock
  let G' : OriginalTree X.arity := ⟨L.depth,L.tree,L.level,L.schedule,R.spin.trans L.labels⟩
  have hmeet (i j : Fin X.arity) :
      meetLevel G.level (G.labels i) (G.labels j) =
        meetLevel G'.level (G'.labels i) (G'.labels j) :=
    congrArg (varianceMap D) (R.meets i j)
  have hLaw : nativeSpinLaw A G = nativeSpinLaw A G' :=
    matchLaw 1 X.arity A row (Nat.zero_lt_of_lt (X.original 0).isLt) G G' hmeet
  have hMoment (B : Finset (Fin 3)) : scalarPairMoment D X 0 1 B = scalarPairMoment D Y 0 1 B := by
    let test (σ : Fin X.arity → Configuration 1) :=
      ∏ b ∈ B, Paper.spinSign (σ (X.pair 0 1 b).1 0) * Paper.spinSign (σ (X.pair 0 1 b).2 0)
    calc
      _ = ∫ σ, test σ ∂nativeSpinLaw A G := (integral_nativeSpinLaw A G test).symm
      _ = ∫ σ, test σ ∂nativeSpinLaw A G' := by rw [hLaw]
      _ = _ := by
        rw [integral_nativeSpinLaw]
        apply integral_congr_ae
        filter_upwards [] with z
        dsimp only [test, G', Equiv.trans_apply]
        apply Finset.prod_congr rfl
        intro b _
        have left : R.spin (X.pair 0 1 b).1 = (Y.pair 0 1 b).1 := congrArg Prod.fst (R.pair 0 1 b)
        have right : R.spin (X.pair 0 1 b).2 = (Y.pair 0 1 b).2 := congrArg Prod.snd (R.pair 0 1 b)
        simp only [left, right, L, imageOriginal]
        rfl
  simp only [scalarSourceCumulant, hMoment]

private theorem measurable_enteringSelfV6 (D : Trial) (q : Level) :
    Measurable (fun z : Couplings D.N × (Fin D.N → ℝ) => enteringSelf D q z.1 z.2) := by
  let inState : Couplings D.N × (Fin D.N → ℝ) → Level × VectorParameter D.N :=
    fun z => (q, ((z.1,0), WithLp.toLp 2 z.2))
  have hm : Measurable inState :=
    measurable_const.prodMk ((measurable_fst.prodMk measurable_const).prodMk
      ((WithLp.measurable_toLp 2 _).comp measurable_snd))
  have h := (measurable_vectorMeasureGradient D.profile.val D.β (oldTime D) (oldTimeBound D)).comp hm
  unfold enteringSelf
  simp only [← EuclideanSpace.real_norm_sq_eq]
  exact (h.norm.pow_const 2).div_const _

private theorem measurable_enteringClipV6 (D : Trial) (q : Level) :
    Measurable (fun z : Couplings D.N × (Fin D.N → ℝ) => enteringClip D q z.1 z.2) := by
  let κ := cavityVectorEndpointSpinKernel (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q
  let read (z : Couplings D.N × (Fin D.N → ℝ)) : VectorState D.N :=
    ((z.1,0), WithLp.toLp 2 z.2)
  have hread : Measurable read := (measurable_fst.prodMk measurable_const).prodMk
    ((WithLp.measurable_toLp 2 _).comp measurable_snd)
  have wt (s : Configuration D.N) : Measurable (fun z => (κ (read z)).real {s}) :=
    ((κ.measurable_coe (measurableSet_singleton s)).comp hread).ennreal_toReal
  unfold enteringClip
  exact Finset.measurable_sum _ fun s _ => Finset.measurable_sum _ fun t _ =>
    ((wt s).mul (wt t)).mul_const _

private theorem measurable_physicalComponentTestV6 (D : Trial) (q : Level) {H : HistoryTree 4}
    (X : ConnectedSummand H) (a b : OverlapPart) (p : ProtectedPart) :
    Measurable (fun y : ObservedTreeSample D.N X.arity 3 =>
      physicalProtectedPart q X y p *
      physicalPairPart D X.history.original X.first y.1 y.2.1 (y.2.2 1) a *
      physicalPairPart D X.history.original X.second y.1 y.2.1 (y.2.2 2) b) := by
  let Ω := ObservedTreeSample D.N X.arity 3
  have hfield (j : Fin 3) : Measurable (fun y : Ω => (y.1,y.2.2 j)) :=
    measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd.snd)
  have hwhole : Measurable (fun y : Ω => protectedValue q X y.2.1) :=
    (measurable_of_finite (protectedValue (D := D) q X)).comp measurable_snd.fst
  have hprojected := (measurable_enteringClipV6 D q).comp (hfield 0)
  have hP : Measurable (fun y : Ω => physicalProtectedPart q X y p) := by
    cases p
    · exact hwhole
    · exact hprojected
    · exact hwhole.sub hprojected
  have hPart (ab : Fin X.arity × Fin X.arity) (j : Fin 3) (s : OverlapPart) :
      Measurable (fun y : Ω => physicalPairPart D X.history.original ab y.1 y.2.1 (y.2.2 j) s) := by
    have hs := (measurable_enteringSelfV6 D (pairMeet X.history.original ab)).comp (hfield j)
    have hO : Measurable (fun y : Ω => overlap D.N (y.2.1 ab.1) (y.2.1 ab.2)) :=
      (measurable_of_finite (fun σ : Fin X.arity → Configuration D.N =>
        overlap D.N (σ ab.1) (σ ab.2))).comp measurable_snd.fst
    cases s
    · exact hs.sub_const _
    · exact hO.sub hs
  exact (hP.mul (hPart X.first 1 a)).mul (hPart X.second 2 b)

include R in

theorem physical_eq (q : Level) (a b : OverlapPart) (p : ProtectedPart) :
    physicalComponentMoment (D := D) q X a b p = physicalComponentMoment (D := D) q Y a b p := by
  let F := fun y : ObservedTreeSample D.N X.arity 3 =>
    physicalProtectedPart q X y p *
      physicalPairPart D X.history.original X.first y.1 y.2.1 (y.2.2 1) a *
      physicalPairPart D X.history.original X.second y.1 y.2.1 (y.2.2 2) b
  change (∫ y, F y ∂physicalSummandLaw D X 2 3) = _
  rw [← R.physical, integral_map (measurable_reservedObservedRelabelV6 R.spin).aemeasurable
    (measurable_physicalComponentTestV6 D q X a b p).aestronglyMeasurable]
  have eqFirst : pairMeet X.history.original X.first = pairMeet Y.history.original Y.first := by
    rw [← R.first]
    exact R.meets X.first.1 X.first.2
  have eqSecond : pairMeet X.history.original X.second = pairMeet Y.history.original Y.second := by
    rw [← R.second]
    exact R.meets X.second.1 X.second.2
  have leftFirst : R.spin X.first.1 = Y.first.1 := congrArg Prod.fst R.first
  have rightFirst : R.spin X.first.2 = Y.first.2 := congrArg Prod.snd R.first
  have leftSecond : R.spin X.second.1 = Y.second.1 := congrArg Prod.fst R.second
  have rightSecond : R.spin X.second.2 = Y.second.2 := congrArg Prod.snd R.second
  apply integral_congr_ae
  filter_upwards [] with y
  unfold physicalProtectedPart physicalPairPart protectedValue reservedObservedRelabelV6
  cases p <;> cases a <;> cases b <;>
    simp only [Function.comp_apply, R.original, eqFirst, eqSecond,
      leftFirst, rightFirst, leftSecond, rightSecond]

end ReservedClassTermRelabelV6

theorem componentClassValueWith_eq_classTermsV6 (D : Trial) (q : Level) (A : ConnectedAppends D 4)
    (strict : Bool) (c : Fin 13) :
    componentClassValueWith D q A strict c = sourcePrefactor D true *
      A.integral (fun u v => reservedClassTermValueV6 D q strict c (A.summand u v)) := rfl

theorem ReservedClassTermRelabelV6.value_eq {D : Trial} {strict : Bool} {c : Fin 13} {H J : HistoryTree 4}
    {X : ConnectedSummand H} {Y : ConnectedSummand J} (R : ReservedClassTermRelabelV6 D strict c X Y)
    (clock : VarianceClockGeometry D)
    (row : AdmissibleRow (responseScalarRow D)) (matchLaw : MatchLabelledAncestorLevelsStatement)
    (q : Level) :
    reservedClassTermValueV6 D q strict c X = reservedClassTermValueV6 D q strict c Y := by
  simp only [reservedClassTermValueV6, R.scalar_eq clock row matchLaw, R.selected, R.physical_eq]

end SKUpper
