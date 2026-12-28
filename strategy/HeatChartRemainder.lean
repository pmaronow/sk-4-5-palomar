module
public import WeakClock
public import HeatChartSquare
public import HeatSitePowers
public import HeatIntegratedThermal

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open CompactShape MarkedNames SKSharp.Thermal SKSharp.Path

variable {X O : Type} {n : ℕ} [Fintype O]

namespace CompactRow

theorem originalThermal_named (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    (H R : (O → Configuration n) → ℝ) (T : CompactTree (Name O)) :
    Q.originalThermal μ H R T = Q.namedEndpoint μ (active (O := O) ∅)
      (fun a => let w := SKRow.Schedule.oldReadOn _ a; H w*(R w)^2) T := by
  unfold originalThermal W namedEndpoint endpointValue
  dsimp only
  apply integral_congr_ae
  filter_upwards [] with z
  unfold fullObservable compactRestPart SKRow.Schedule.lastPart SKRow.Schedule.oldReadOn
  simp only [Finset.prod_empty,Bool.false_eq_true,ite_false,mul_one]
  have e (o : O) : readAssignment (readNames (active (O := O) ∅) (shapeOf T).1 z) (Sum.inl o) =
    readName (shapeOf T).1 z (Sum.inl o) := read_mem _ (active_original ∅ o)
  simp_rw [e]

private theorem namedEndpoint_reindex {a b : ℕ} (e : a=b) {β t : ℝ} (hβ : β≠0) (ht : t<1)
    (μ : Paper.ParisiMeasure) (s : ℝ) (T : CompactTree X) (M : Finset X) (F : Assignment (Configuration b) M → ℝ) :
    endpointValue (standardSKAnisotropicModel b β t hβ ht) μ s id (fun U _ z => F (readNames M U z)) T =
    endpointValue (standardSKAnisotropicModel a β t hβ ht) μ s id
      (fun U _ z => F (fun i => castConfiguration e ((readNames M U z) i))) T := by
  subst b
  rfl

theorem ofTrial_namedEndpoint (D : Trial) (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (T : CompactTree X)
    (M : Finset X) (F : Assignment (Configuration (n+1)) M → ℝ) :
    (ofTrial D hn hρ clock).namedEndpoint D.profile.val M F T =
      Spine.namedTrialEndpoint D hρ.1 M (fun v => F (fun i => castConfiguration hN (v i))) T :=
  namedEndpoint_reindex hN D.positiveBeta.ne' (ofTrial D hn hρ clock).time_range.2 D.profile.val D.s T M F

end CompactRow

namespace Spine

variable (D : Trial) (hρ : 0<D.ρ)

theorem namedTrialEndpoint_mono_scale (T : CompactTree X) (M : Finset X)
    (F G H : Assignment (Configuration D.N) M → ℝ) (a b : ℝ)
    (h : ∀ z, F z≤a*G z+b*H z) :
    namedTrialEndpoint D hρ M F T ≤ a*namedTrialEndpoint D hρ M G T+b*namedTrialEndpoint D hρ M H T := by
  let t := (shapeOf T).1
  let q := CompactShape.mapClocks id t (CompactShape.clip (0:ClockLevel) t (shapeOf T).2)
  let P := spinLaw (trialCompleted D hρ) D.profile.val D.s t q
  let _ := outcomeSingleton (S := Configuration D.N) t
  let _ := spinLaw_probability (trialCompleted D hρ) D.profile.val D.s t q
  let read := readNames M (S := Configuration D.N) t
  change (∫ z, F (read z)∂P) ≤ a*(∫ z, G (read z)∂P)+b*(∫ z, H (read z)∂P)
  have hG : Integrable (fun z => a*G (read z)) P := Integrable.of_finite
  have hH : Integrable (fun z => b*H (read z)) P := Integrable.of_finite
  exact (integral_mono Integrable.of_finite (hG.add hH) (fun _ => h _)).trans_eq
    (by rw [integral_add' hG hH,integral_const_mul,integral_const_mul])

variable {D hρ}

set_option backward.isDefEq.respectTransparency false in
theorem trial_originalChart_le (D : Trial) (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (a : Fin 4 → O) (ha : Function.Injective a) {x y : O} (hxy : x≠y)
    (p q : Level) (H : Configuration n × Configuration n → ℝ) (hH : ∀ τ, 0≤H τ)
    (hT : (chart (fun i => (Sum.inl (a i) : Name O)) (Sum.inl x) (Sum.inl y) p q).labels=(active (O := O) ∅).val) :
    let A : Fin 4 → Name O := fun i => .inl (a i)
    let M := active (O := O) ∅
    let T := chart A (.inl x) (.inl y) p q
    let H₁ (τ : PairSpin D) := H (SKRow.restConfiguration (CompactRow.castConfiguration hN τ.1),
      SKRow.restConfiguration (CompactRow.castConfiguration hN τ.2))
    let Q := CompactRow.ofTrial D hn hρ clock
    Q.originalThermal D.profile.val (fun w => H (w x,w y))
        (fun w => overlap n (w (a 0)) (w (a 2)) - overlap n (w (a 3)) (w (a 2))) T ≤
      4*(∫ ω, rawSidePair D p q H₁ ω*(2*(armTraceRead D p none none ω+armLongitudinalRead D p none ω)) ∂physicalLaw D) +
      (4*(4/(D.N:ℝ))^2)*namedTrialEndpoint D hρ.1 M
        (fun v => H₁ (readAssignment v (.inl x),readAssignment v (.inl y))) T := by
  let A : Fin 4 → Name O := fun i => .inl (a i)
  let M := active (O := O) ∅
  let T := chart A (.inl x) (.inl y) p q
  let H₁ (τ : PairSpin D) := H (SKRow.restConfiguration (CompactRow.castConfiguration hN τ.1),
    SKRow.restConfiguration (CompactRow.castConfiguration hN τ.2))
  let Q := CompactRow.ofTrial D hn hρ clock
  let K (z : Assignment (Configuration D.N) M) := H₁ (readAssignment z (.inl x),readAssignment z (.inl y))
  have hD : 2≤D.N := by omega
  have hnodup : T.labels.Nodup := hT.symm ▸ M.nodup
  have hCount (k : Name O) (hk : k∈M) : @Multiset.count (Name O) (fun a b => Classical.propDecidable (a=b)) k T.labels=1 := by
    rw [hT]
    exact @Multiset.count_eq_one_of_mem (Name O) (fun a b => Classical.propDecidable (a=b)) k M.val M.nodup hk
  have hA : Function.Injective A := Sum.inl_injective.comp ha
  have h₁ := chartSquare_namedEndpoint D hD hρ.1 A hA (Sum.inl_injective.ne hxy) p q H₁ M
    (active_original ∅ x) (active_original ∅ y) (fun i => active_original ∅ (a i)) hnodup hCount
  dsimp only
  rw [← h₁,Q.originalThermal_named,CompactRow.ofTrial_namedEndpoint D hn hN hρ clock]
  apply namedTrialEndpoint_mono_scale
  intro z
  dsimp only
  have read (o : O) : SKRow.Schedule.oldReadOn (active (O := O) ∅) (fun k => CompactRow.castConfiguration hN (z k)) o =
      SKRow.restConfiguration (CompactRow.castConfiguration hN (readAssignment z (.inl o))) := by
    unfold SKRow.Schedule.oldReadOn
    rw [read_mem _ (active_original ∅ o),read_mem _ (active_original ∅ o)]
  rw [read x,read y,read (a 0),read (a 2),read (a 3)]
  unfold chartPayoff
  let u := readAssignment z (A 0)
  let v := readAssignment z (A 3)
  let w := readAssignment z (A 2)
  have hs : (D.N:ℝ)=(n+1:ℝ) := by exact_mod_cast hN
  have h := SKRow.restOverlap_difference_square hn (CompactRow.castConfiguration hN u)
    (CompactRow.castConfiguration hN v) (CompactRow.castConfiguration hN w)
  rw [CompactRow.overlap_cast,CompactRow.overlap_cast,← hs] at h
  have he := mul_le_mul_of_nonneg_left h (hH (SKRow.restConfiguration (CompactRow.castConfiguration hN (readAssignment z (.inl x))),
    SKRow.restConfiguration (CompactRow.castConfiguration hN (readAssignment z (.inl y)))))
  change K z * _ ≤ 4*(K z*(overlap D.N u w-overlap D.N v w)^2)+(4*(4/(D.N:ℝ))^2)*K z
  exact he.trans_eq (by unfold K H₁; ring)

end Spine
end
end SKSharp.Heat
