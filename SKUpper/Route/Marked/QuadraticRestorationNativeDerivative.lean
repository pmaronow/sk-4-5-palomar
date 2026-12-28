module
public import SKUpper.Assemblies.III.TaylorEndpointRankChartsV2
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Statements.III.ActiveRowCornersParts
public import SKUpper.Marked.RankedSchedule
import SKUpper.Marked.ParameterIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory FourPapersCommon
open scoped BigOperators Topology
namespace SKUpper.Route.MarkedHeat.QuadraticRestoration

private theorem restJet_derivative
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (domain : sourceTestDomain D K trial) {A : SourceChoices D}
    (hA : RealizedSourceChoices D A) (factors : List (RawTreeTest D))
    (hfactors : ∀ X ∈ factors, 0 < X.arity) (moves : List (Fin 2))
    (hmoves : moves.length < 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x => sourceJet A (sourceFace 0 x) moves factors)
      (sourceJet A (sourceFace 0 t) (moves ++ [1]) factors) (Icc 0 1) t := by
  have axis (x : ℝ) : sourceAxis (sourceFace 0 t) 1 x = sourceFace 0 x := by
    ext i
    fin_cases i <;> simp [sourceAxis, sourceFace, Fin.isValue]
  have coord : ((sourceFace 0 t 1 : Level) : ℝ) = t := by
    change (sourceParameter t : ℝ) = t
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  simpa only [axis, coord] using
    (jets D K trial domain A hA factors hfactors moves (sourceFace 0 t) 1 hmoves).2.2

def withinRows {v k : ℕ} (F : WithinMove v k → ℝ) : RankedSourceTests v k where
  oldPair := fun i j => if h : i ≠ j then F (.oldPair i j h) else 0
  oldFresh := fun i a => F (.oldFresh i a)
  separate := fun a b => F (.separate a b)
  same := fun a => F (.same a)
  branch := fun a w => F (.branch a w)
  independent := fun _ => 0

private theorem integralWithRestDerivative {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f g : ℝ → Ω → ℝ)
    {C x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (f t) μ)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a,
      HasDerivWithinAt (fun r => f r a) (g t a) (Icc 0 1) t ∧ |g t a| ≤ C) :
    Integrable (g x) μ ∧ HasDerivWithinAt (fun t => ∫ a, f t a ∂μ)
      (∫ a, g x a ∂μ) (Icc 0 1) x := by
  let I := Icc (0 : ℝ) 1
  let L := 𝓝[I \ {x}] x
  have : L.NeBot := by
    dsimp [L, I]
    rw [← accPt_principal_iff_nhdsWithin, ← uniqueDiffWithinAt_iff_accPt]
    exact uniqueDiffOn_Icc_zero_one x hx
  let d (t : ℝ) (a : Ω) := (f (sourceParameter t : ℝ) a - f x a) / (t - x)
  have hm (t : ℝ) : AEStronglyMeasurable (d t) μ :=
    (((hf _ (sourceParameter t).property).sub (hf x hx)).div_const _).aestronglyMeasurable
  have hd (a : Ω) : Tendsto (fun t => d t a) L (𝓝 (g x a)) := by
    apply (hasDerivWithinAt_iff_tendsto_slope.mp (hg x hx a).1).congr'
    have hmem : ∀ᶠ t in L, t ∈ I \ {x} := self_mem_nhdsWithin
    filter_upwards [hmem] with t ht
    simp [d, slope_def_field, sourceParameter, projIcc_of_mem zero_le_one ht.1]
  have hC : Integrable (fun _ : Ω => C) μ := integrable_const C
  have hae : ∀ᵐ a ∂μ, ∀ t ∈ I, HasDerivWithinAt (fun r => f r a) (g t a) I t ∧ |g t a| ≤ C :=
    ae_of_all _ fun a t ht => hg t ht a
  exact ⟨hC.mono' (aestronglyMeasurable_of_tendsto_ae L hm (ae_of_all _ hd))
    (ae_of_all _ fun a => by simpa only [Real.norm_eq_abs] using (hg x hx a).2),
    Marked.withinIntegral μ f g _ hC hf hae x hx⟩

set_option maxHeartbeats 600000 in
private theorem withinMoveIntegral_derivative {D : Trial} {k : ℕ} (H : HistoryTree k)
    (f g : ℝ → WithinMove H.vertices k → ℝ) {C x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hC : 0 ≤ C)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, RankedSourceIntegrable D H.skeleton (withinRows (f t)))
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u,
      HasDerivWithinAt (fun r => f r u) (g t u) (Icc 0 1) t ∧ |g t u| ≤ C) :
    RankedSourceIntegrable D H.skeleton (withinRows (g x)) ∧
      HasDerivWithinAt (fun t => withinMoveIntegral (D := D) H (f t))
        (withinMoveIntegral (D := D) H (g x)) (Icc 0 1) x := by
  classical
  let T := H.skeleton
  let ω := addressRankMeasure D T
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ω := Marked.finite_addressRankMeasure D T
  let _ : IsFiniteMeasure ν := Marked.freeRanks_finite D
  let pair (F : WithinMove H.vertices k → ℝ) (i j : Fin k) :=
    if ne : i ≠ j then F (.oldPair i j ne) else 0
  let same (F : WithinMove H.vertices k → ℝ) (a : AddressChoice H.vertices) :=
    cdf D (choiceAddress D T a).2 * F (.same a)
  let cutoff (z : AddressChoice H.vertices × ℝ) :=
    (choiceAddress D T z.1).2 < freeQuantile D z.2
  let branch (F : WithinMove H.vertices k → ℝ) (z : AddressChoice H.vertices × ℝ) :=
    if cutoff z then F (.branch z.1 z.2) else 0
  have hp : HasDerivWithinAt (fun t => ∑ i, ∑ j, pair (f t) i j)
      (∑ i, ∑ j, pair (g x) i j) (Icc 0 1) x := by
    apply HasDerivWithinAt.fun_sum
    intro i _
    apply HasDerivWithinAt.fun_sum
    intro j _
    by_cases eq : i = j
    · simpa [pair, eq] using hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (0 : ℝ)
    · simpa [pair, eq] using (hg x hx (.oldPair i j eq)).1
  have h₁ (i : Fin k) := integralWithRestDerivative ω
    (fun t a => f t (.oldFresh i a)) (fun t a => g t (.oldFresh i a)) hx
    (fun t ht => (hf t ht).1 i) (fun t ht a => hg t ht (.oldFresh i a))
  have h₂ := integralWithRestDerivative (ω.prod ω)
    (fun t z => f t (.separate z.1 z.2)) (fun t z => g t (.separate z.1 z.2)) hx
    (fun t ht => (hf t ht).2.1) (fun t ht z => hg t ht (.separate z.1 z.2))
  have h₃ := integralWithRestDerivative ω (same ∘ f) (same ∘ g) hx
    (fun t ht => (hf t ht).2.2.1) (C := C) (by
      intro t ht a
      let m := cdf D (choiceAddress D T a).2
      have hm₀ : 0 ≤ m := Paper.parisiCDF_nonneg _ _
      have hm₁ : m ≤ 1 := Paper.parisiCDF_le_one _ _
      refine ⟨(hg t ht (.same a)).1.const_mul _, ?_⟩
      change |m * g t (.same a)| ≤ C
      rw [abs_mul, abs_of_nonneg hm₀]
      exact (mul_le_of_le_one_left (abs_nonneg _) hm₁).trans (hg t ht (.same a)).2)
  have h₄ := integralWithRestDerivative (ω.prod ν) (branch ∘ f) (branch ∘ g) hx
    (fun t ht => (hf t ht).2.2.2.1) (C := C) (by
      intro t ht z
      by_cases h : cutoff z
      · simpa [branch, h] using hg t ht (.branch z.1 z.2)
      · simp only [Function.comp_apply, branch, ite_eq_right h, abs_zero]
        exact ⟨hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ), hC⟩)
  have hi : RankedSourceIntegrable D T (withinRows (g x)) :=
    ⟨fun i => (h₁ i).1, h₂.1, h₃.1, h₄.1, integrable_zero _ _ _⟩
  have eval (F : WithinMove H.vertices k → ℝ) (hF : RankedSourceIntegrable D T (withinRows F)) :
      (∑ i, ∑ j, pair F i j) - 2 * (∑ i, ∫ a, F (.oldFresh i a) ∂ω) +
        (∫ z, F (.separate z.1 z.2) ∂ω.prod ω) + (∫ a, same F a ∂ω) +
        (∫ z, branch F z ∂ω.prod ν) = withinMoveIntegral (D := D) H F := by
    have hbr : (∫ z, branch F z ∂ω.prod ν) =
        ∫ a, ∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w}, F (.branch a w) ∂ν ∂ω := by
      have hint : Integrable (branch F) (ω.prod ν) := hF.2.2.2.1
      rw [integral_prod _ hint]
      congr 1
      funext a
      have hm : MeasurableSet {w | (choiceAddress D T a).2 < freeQuantile D w} :=
        measurableSet_lt measurable_const
          (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
      exact integral_indicator hm
    have hint : Integrable (fun z => F (.separate z.1 z.2)) (ω.prod ω) := hF.2.1
    rw [integral_prod _ hint, hbr]
    simp [withinMoveIntegral, rankedSourceEvaluation, pair, same, T, ω, ν]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      by_cases eq : i = j <;> simp [eq]
  have hsum := (HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun i (_ : i ∈ Finset.univ) => (h₁ i).2)).const_mul (2 : ℝ)
  have hder := (((hp.sub hsum).add h₂.2).add h₃.2).add h₄.2
  refine ⟨hi, ?_⟩
  exact (hder.congr_deriv (eval (g x) hi)).congr_of_mem
    (fun t ht => (eval (f t) (hf t ht)).symm) hx

private theorem withinMoveIntegral_abs_le {D : Trial} {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (F : WithinMove H.vertices k → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ u, |F u| ≤ C) :
    |withinMoveIntegral (D := D) H F| ≤ (4 * (k : ℝ)^2 + 2 * (k : ℝ) + 1) * C := by
  apply Marked.abs_rankedSourceEvaluation_le D H.skeleton hk (withinRows F) C hC
  · intro i j
    by_cases eq : i = j
    · simpa [withinRows, eq] using hC
    · simpa [withinRows, eq] using hF (.oldPair i j eq)
  · exact fun i a => hF (.oldFresh i a)
  · exact fun a b => hF (.separate a b)
  · exact fun a => hF (.same a)
  · exact fun a w => hF (.branch a w)
  · simpa [withinRows] using fun _ : ℝ => hC

private theorem connectedAppends_derivative {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (f g : ℝ → (u : A.FirstChoice) → A.SecondChoice u → ℝ)
    {C x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hC : 0 ≤ C)
    (inner : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, RankedSourceIntegrable D (u.apply A.first).after.skeleton
      (withinRows (f t u)))
    (outer : ∀ t ∈ Icc (0 : ℝ) 1, RankedSourceIntegrable D A.base.skeleton
      (withinRows (fun u => withinMoveIntegral (D := D) (u.apply A.first).after (f t u))))
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v,
      HasDerivWithinAt (fun r => f r u v) (g t u v) (Icc 0 1) t ∧ |g t u v| ≤ C) :
    (∀ u, RankedSourceIntegrable D (u.apply A.first).after.skeleton (withinRows (g x u))) ∧
    RankedSourceIntegrable D A.base.skeleton
      (withinRows (fun u => withinMoveIntegral (D := D) (u.apply A.first).after (g x u))) ∧
    HasDerivWithinAt (fun t => A.integral (f t)) (A.integral (g x)) (Icc 0 1) x := by
  have hinner (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (u : A.FirstChoice) :=
    withinMoveIntegral_derivative (u.apply A.first).after (fun r => f r u) (fun r => g r u)
      ht hC (fun r hr => inner r hr u) (fun r hr v => hg r hr u v)
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (u : A.FirstChoice) :
      |withinMoveIntegral (D := D) (u.apply A.first).after (g t u)| ≤
        (4 * ((k : ℝ) + 2)^2 + 2 * ((k : ℝ) + 2) + 1) * C := by
    let B := u.apply A.first
    have hk : 0 < B.arity := Nat.zero_lt_of_lt B.first.isLt
    have hle : (B.arity : ℝ) ≤ (k : ℝ) + 2 := by
      exact_mod_cast (Marked.addressedAppend_arity_bounds B).2
    refine (withinMoveIntegral_abs_le B.after hk (g t u) hC (fun v => (hg t ht u v).2)).trans ?_
    gcongr
  refine ⟨fun u => (hinner x hx u).1, ?_⟩
  exact withinMoveIntegral_derivative A.base
    (fun t u => withinMoveIntegral (D := D) (u.apply A.first).after (f t u))
    (fun t u => withinMoveIntegral (D := D) (u.apply A.first).after (g t u)) hx (by positivity)
    outer (fun t ht u => ⟨(hinner t ht u).2, hm t ht u⟩)

private theorem connectedAppends_second {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (prefactor : ℝ) (f g h : ℝ → (u : A.FirstChoice) → A.SecondChoice u → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (inner : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, RankedSourceIntegrable D (u.apply A.first).after.skeleton
      (withinRows (f t u)))
    (outer : ∀ t ∈ Icc (0 : ℝ) 1, RankedSourceIntegrable D A.base.skeleton
      (withinRows (fun u => withinMoveIntegral (D := D) (u.apply A.first).after (f t u))))
    (first : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v,
      HasDerivWithinAt (fun r => f r u v) (g t u v) (Icc 0 1) t ∧ |g t u v| ≤ C)
    (second : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v,
      HasDerivWithinAt (fun r => g r u v) (h t u v) (Icc 0 1) t ∧ |h t u v| ≤ C) :
    EqOn (iteratedDerivWithin 2 (fun t => prefactor * A.integral (f t)) (Icc (0 : ℝ) 1))
      (fun t => prefactor * A.integral (h t)) (Icc (0 : ℝ) 1) := by
  have hfirst (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    connectedAppends_derivative A f g ht hC inner outer first
  have heq : EqOn (derivWithin (fun t => prefactor * A.integral (f t)) (Icc (0 : ℝ) 1))
      (fun t => prefactor * A.integral (g t)) (Icc (0 : ℝ) 1) :=
    fun t ht => ((hfirst t ht).2.2.const_mul _).derivWithin (uniqueDiffOn_Icc_zero_one t ht)
  intro t ht
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr heq (heq ht)]
  have hd := (connectedAppends_derivative A g h ht hC (fun r hr => (hfirst r hr).1)
    (fun r hr => (hfirst r hr).2.1) second).2.2
  exact (hd.const_mul _).derivWithin (uniqueDiffOn_Icc_zero_one t ht)

def quadraticRestValue {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (test : Option (SourceTest D X.arity)) (t : ℝ) : ℝ :=
  match test with
  | none => originalTestValue D (sourceFace 0 t) X.history.original (appendRestMoment X false)
  | some P => restCovarianceAt X.history P (appendRestMoment X false) t

def quadraticRestJet {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : SourceChoices D) (X : ConnectedSummand H) (test : Option (SourceTest D X.arity))
    (moves : List (Fin 2)) (t : ℝ) : ℝ :=
  let P := appendRestMoment (D := D) X false
  match test with
  | none => sourceJet A (sourceFace 0 t) moves [⟨X.arity, X.history, P⟩]
  | some F => activeRowRawJet A 0 t [⟨X.arity, X.history, fun σ => F σ * P σ⟩]
      [⟨X.arity, X.history, F⟩, ⟨X.arity, X.history, P⟩] moves

private theorem quadraticRestJet_initial {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : SourceChoices D) (X : ConnectedSummand H) (test : Option (SourceTest D X.arity))
    (t : ℝ) : quadraticRestJet A X test [] t = quadraticRestValue X test t := by
  cases test <;>
    simp [quadraticRestJet, quadraticRestValue, activeRowRawJet, sourceJet, RawTreeTest.value,
      restCovarianceAt]

private theorem quadraticRestJet_derivative
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (domain : sourceTestDomain D K trial) {A : SourceChoices D}
    (hA : RealizedSourceChoices D A)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (test : Option (SourceTest D X.arity))
    (moves : List (Fin 2)) (hmoves : moves.length < 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (quadraticRestJet A X test moves)
      (quadraticRestJet A X test (moves ++ [1]) t) (Icc 0 1) t := by
  let P := appendRestMoment (D := D) X false
  have hk : 0 < X.arity := Nat.zero_lt_of_lt X.first.1.isLt
  cases test with
  | none =>
    exact restJet_derivative jets domain hA [⟨X.arity, X.history, P⟩] (by simp [hk])
      moves hmoves ht
  | some F =>
    let fs : List (RawTreeTest D) := [⟨X.arity, X.history, fun σ => F σ * P σ⟩]
    let gs : List (RawTreeTest D) := [⟨X.arity, X.history, F⟩, ⟨X.arity, X.history, P⟩]
    have hp : ∀ Y ∈ gs, 0 < Y.arity := by
      intro Y hy
      simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> exact hk
    exact (restJet_derivative jets domain hA fs (by simp [fs, hk]) moves hmoves ht).sub
      (restJet_derivative jets domain hA gs hp moves hmoves ht)

def connectedRestJet {D : Trial} {k : ℕ} (packet : ConnectedAppends D k)
    (left right : Fin k) (test : (X : ConnectedSummand packet.base) → Option (SourceTest D X.arity))
    (A : SourceChoices D) (moves : List (Fin 2)) (t : ℝ)
    (u : packet.FirstChoice) (v : packet.SecondChoice u) : ℝ :=
  let X := packet.summand u v
  scalarSourceCumulant D X left right * quadraticRestJet A X (test X) moves t

theorem connectedQuadratic_second_of_sections
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (domain : sourceTestDomain D K trial) {A : SourceChoices D} (hA : RealizedSourceChoices D A)
    {k : ℕ} (packet : ConnectedAppends D k) (hasProtected : Bool) (left right : Fin k)
    (test : (X : ConnectedSummand packet.base) → Option (SourceTest D X.arity))
    {C : ℝ} (hC : 0 ≤ C)
    (inner : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u,
      RankedSourceIntegrable D (u.apply packet.first).after.skeleton
        (withinRows (connectedRestJet packet left right test A [] t u)))
    (outer : ∀ t ∈ Icc (0 : ℝ) 1, RankedSourceIntegrable D packet.base.skeleton
      (withinRows (fun u => withinMoveIntegral (D := D) (u.apply packet.first).after
        (connectedRestJet packet left right test A [] t u))))
    (bound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v, ∀ moves : List (Fin 2),
      moves = [1] ∨ moves = [1, 1] →
        |connectedRestJet packet left right test A moves t u v| ≤ C) :
    EqOn (iteratedDerivWithin 2 (fun t => connectedQuadraticWith D hasProtected packet left right
      (fun X => quadraticRestValue X (test X) t)) (Icc (0 : ℝ) 1))
      (fun t => sourcePrefactor D hasProtected * packet.integral
        (connectedRestJet packet left right test A [1, 1] t)) (Icc (0 : ℝ) 1) := by
  let J := connectedRestJet packet left right test A
  have first (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (u) (v) :
      HasDerivWithinAt (fun r => J [] r u v) (J [1] t u v) (Icc 0 1) t :=
    (quadraticRestJet_derivative jets domain hA (packet.summand u v) (test (packet.summand u v))
      [] (by decide) ht).const_mul _
  have second (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (u) (v) :
      HasDerivWithinAt (fun r => J [1] r u v) (J [1, 1] t u v) (Icc 0 1) t :=
    (quadraticRestJet_derivative jets domain hA (packet.summand u v) (test (packet.summand u v))
      [1] (by decide) ht).const_mul _
  have e : (fun t => connectedQuadraticWith D hasProtected packet left right
      (fun X => quadraticRestValue X (test X) t)) =
      fun t => sourcePrefactor D hasProtected * packet.integral (J [] t) := by
    funext t
    unfold connectedQuadraticWith
    apply congrArg (sourcePrefactor D hasProtected * ·)
    apply congrArg packet.integral
    funext u v
    simp only [J, connectedRestJet, quadraticRestJet_initial]
  rw [e]
  exact connectedAppends_second packet (sourcePrefactor D hasProtected) (J []) (J [1]) (J [1, 1])
    hC inner outer (fun t ht u v => ⟨first t ht u v, bound t ht u v _ (Or.inl rfl)⟩)
    (fun t ht u v => ⟨second t ht u v, bound t ht u v _ (Or.inr rfl)⟩)

end SKUpper.Route.MarkedHeat.QuadraticRestoration
