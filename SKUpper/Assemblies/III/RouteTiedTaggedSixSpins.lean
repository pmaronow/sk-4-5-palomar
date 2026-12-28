module
public import SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
public import SKUpper.Assemblies.III.RouteProjectedSpinLaw
public import SKUpper.Assemblies.III.RouteSingleForkScalarProduct
import all SKUpper.Assemblies.III.RouteSingleForkScalarProduct
import all SKUpper.Assemblies.III.TaggedLaterV3

public section
noncomputable section

open Set MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open scoped Classical ENNReal BigOperators

set_option maxHeartbeats 700000

namespace SKUpper.Route
open Marked TaggedLaterV3

private abbrev arm : FiniteTerminalGenealogy 1 := .advance .leaf
private abbrev two : FiniteTerminalGenealogy 1 := .fork arm arm
private abbrev six : FiniteTerminalGenealogy 2 := .advance (.fork two (.fork two two))

private def sixLabels : Fin 6 ≃ SpinAddress six where
  toFun i := if i = 0 then .inl (.inl ()) else if i = 1 then .inl (.inr ())
    else if i = 2 then .inr (.inl (.inl ())) else if i = 3 then .inr (.inl (.inr ()))
    else if i = 4 then .inr (.inr (.inl ())) else .inr (.inr (.inr ()))
  invFun
    | .inl (.inl _) => 0
    | .inl (.inr _) => 1
    | .inr (.inl (.inl _)) => 2
    | .inr (.inl (.inr _)) => 3
    | .inr (.inr (.inl _)) => 4
    | .inr (.inr (.inr _)) => 5
  left_inv i := by fin_cases i <;> decide
  right_inv a := by rcases a with (u | u) | ((u | u) | (u | u)) <;> cases u <;> rfl

private def sixSchedule (a : Level) : ℕ → Level
  | 0 => 1
  | 1 => a
  | _ + 2 => 0

private theorem sixSchedule_antitone (a : Level) : Antitone (sixSchedule a) := by
  apply antitone_nat_of_succ_le
  intro n
  match n with
  | 0 => exact a.property.2
  | 1 => exact a.property.1
  | _ + 2 => exact le_rfl

private def sixOriginal (a : Level) : OriginalTree 6 :=
  ⟨2,six,sixSchedule a,⟨sixSchedule_antitone a,rfl,rfl⟩,sixLabels⟩

private theorem sixMeet (a : Level) (i j : Fin 6) :
    pairMeet (sixOriginal a) (i,j) = if i = j then 1 else a := by
  fin_cases i <;> fin_cases j <;> rfl

private abbrev SixSpins := ScalarPair × (ScalarPair × ScalarPair)

private def sixSigns (σ : Fin 6 → Configuration 1) : ℝ :=
  ((scalarSign (σ 0) * scalarSign (σ 1)) * (scalarSign (σ 2) * scalarSign (σ 3))) *
    (scalarSign (σ 4) * scalarSign (σ 5))

private theorem sixConditionalSigns (D : Trial) (hR : AdmissibleRow (responseScalarRow D)) (a : Level) :
    let R := responseScalarRow D
    let T := rowTerminalFromV3 R a
    let μ := rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
    (∫ σ, sixSigns σ ∂selectedTerminalLaw R (sixOriginal a) id) =
      ∫ x, (∫ s, scalarSign s ∂T x)^6 ∂μ := by
  dsimp only
  let R := responseScalarRow D
  let T := rowTerminalFromV3 R a
  let μ := rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
  let P := T ×ₖ T
  let K := P ×ₖ (P ×ₖ P)
  let _ := rootEntranceLaw_probability R hR
  let _ : IsMarkovKernel (rowFieldEndpointV3 R 0 a) := rowEndpoint_markov R hR (show (0 : Level) ≤ a from a.property.1)
  let _ := rowTerminalFromV3_markov R hR a
  let U := rawLaw R (sixSchedule a) six
  let F := fun s : SixSpins =>
    scalarSign s.1.1 * scalarSign s.1.2 *
      ((scalarSign s.2.1.1 * scalarSign s.2.1.2) * (scalarSign s.2.2.1 * scalarSign s.2.2.2))
  have hread : Measurable (fun z : RawSample 1 six => spins six z.2) :=
    (measurable_spins six).comp measurable_snd
  have hterm : Measurable (fun (z : RawSample 1 six) (i : Fin 6) => spinAt (sixLabels i) z.2) :=
    Measurable.of_eval fun i => (measurable_observationLeafSpin six (sixLabels i)).comp measurable_snd
  have he :
      (fun z : RawSample 1 six => sixSigns (fun i => spinAt (sixLabels i) z.2)) =
        fun z => F (spins six z.2) := by
    funext z
    simp only [sixSigns,F]
    change (scalarSign (spins six z.2).1.1 * scalarSign (spins six z.2).1.2 *
      (scalarSign (spins six z.2).2.1.1 * scalarSign (spins six z.2).2.1.2)) *
      (scalarSign (spins six z.2).2.2.1 * scalarSign (spins six z.2).2.2.2) = _
    ring
  change (∫ σ, sixSigns σ ∂U.map (fun (z : RawSample 1 six) (i : Fin 6) => spinAt (sixLabels i) z.2)) = _
  rw [integral_map hterm.aemeasurable (measurable_of_finite sixSigns).aestronglyMeasurable,
    he, ← integral_map hread.aemeasurable (measurable_of_finite F).aestronglyMeasurable]
  have law : U.map (fun z => spins six z.2) = K ∘ₘ μ := by
    rw [show U = rawLaw R (sixSchedule a) six from rfl,
      rawLaw_map_spins R hR (sixSchedule a) (sixSchedule_antitone a)]
    have hm := Subdivision.rowScheduleKernel_markov_admissible R hR _ (sixSchedule_antitone a)
    simp only [six,two,arm,rowSpinKernel_advance_fixed R hR (sixSchedule a) (sixSchedule_antitone a),
      rowSpinKernel_fork R (sixSchedule a) _ hm,rowSpinKernel_leaf]
    rw [Measure.comp_assoc]
    rfl
  rw [law, integral_measureComp _ _ (Integrable.of_finite (f := F))]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold K P
  simp only [Kernel.prod_apply]
  let F₂ := fun s : ScalarPair => scalarSign s.1 * scalarSign s.2
  change (∫ s : ScalarPair × (ScalarPair × ScalarPair), F₂ s.1 * (F₂ s.2.1 * F₂ s.2.2)
      ∂((T x).prod (T x)).prod (((T x).prod (T x)).prod ((T x).prod (T x)))) = _
  rw [integral_prod_mul F₂ (fun y : ScalarPair × ScalarPair => F₂ y.1 * F₂ y.2),
    integral_prod_mul F₂ F₂]
  have pair : (∫ s, F₂ s ∂(T x).prod (T x)) = (∫ s, scalarSign s ∂T x) ^ 2 := by
    unfold F₂
    rw [integral_prod_mul scalarSign scalarSign]
    ring
  rw [pair]
  ring

@[expose] def tiedSameSameSummand {D : Trial} {p : Level} (A : protectedAppendsChoice D p p) :
    ConnectedSummand A.val.base :=
  let i := (A.val.base.contraction.point [.advance]).1
  let u : A.val.FirstChoice := .same (.inl i)
  let U := u.apply A.val.first
  A.val.summand u (.same (.inl (U.keep.vertex i)))

private def sixActualLabels {D : Trial} {p : Level} (A : protectedAppendsChoice D p p) :
    Fin 6 → Fin (tiedSameSameSummand A).arity :=
  let X := tiedSameSameSummand A
  ![X.original 0,X.original 1,X.first.1,X.first.2,X.second.1,X.second.2]

private theorem sixActualLabels_injective {D : Trial} {p : Level} (A : protectedAppendsChoice D p p) :
    Function.Injective (sixActualLabels A) := by
  let i := (A.val.base.contraction.point [.advance]).1
  let u : A.val.FirstChoice := .same (.inl i)
  let U := u.apply A.val.first
  let c : AddressChoice U.after.vertices := Sum.inl (U.keep.vertex i)
  let V := (A.val.second u).same c
  obtain ⟨_,_,f₁,f₂,_,_,_⟩ := A.val.firstGeometry.2.2.2.1 (.inl i) trivial
  obtain ⟨_,_,s₁,s₂,_,_,_⟩ := (A.val.secondGeometry u).2.2.2.1 c trivial
  have h₁ (l : Fin 4) : U.keep.spin l ≠ U.first := f₁.1 l
  have h₂ (l : Fin 4) : U.keep.spin l ≠ U.second := f₂.1 l
  have g₁ (l : Fin U.arity) : V.keep.spin l ≠ V.first := s₁.1 l
  have g₂ (l : Fin U.arity) : V.keep.spin l ≠ V.second := s₂.1 l
  have hs : V.first ≠ V.second := V.distinct
  have hf : U.first ≠ U.second := U.distinct
  intro a b eq
  have h : sixActualLabels A =
      ![V.keep.spin (U.keep.spin 0),V.keep.spin (U.keep.spin 1),V.keep.spin U.first,
        V.keep.spin U.second,V.first,V.second] := rfl
  rw [h] at eq
  fin_cases a <;> fin_cases b <;> first | rfl | (
    first
    | exact (g₁ _ eq).elim
    | exact (g₂ _ eq).elim
    | exact (g₁ _ eq.symm).elim
    | exact (g₂ _ eq.symm).elim
    | exact (hs eq).elim
    | exact (hs eq.symm).elim
    | exact (hf (V.keep.spin_injective eq)).elim
    | exact (hf (V.keep.spin_injective eq.symm)).elim
    | exact (h₁ _ (V.keep.spin_injective eq)).elim
    | exact (h₂ _ (V.keep.spin_injective eq)).elim
    | exact (h₁ _ (V.keep.spin_injective eq.symm)).elim
    | exact (h₂ _ (V.keep.spin_injective eq.symm)).elim
    | exact (Fin.zero_ne_one (U.keep.spin_injective (V.keep.spin_injective eq))).elim
    | exact (Fin.zero_ne_one (U.keep.spin_injective (V.keep.spin_injective eq.symm))).elim)

theorem tiedSameSame_scalarMoment_eq_conditionalSixSigns {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (hp : p < 1)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) :
    let R := responseScalarRow D
    let a := varianceMap D p
    let μ := rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
    scalarPairMoment D (tiedSameSameSummand A) 0 1 {0,1,2} =
      ∫ x, (∫ s, scalarSign s ∂rowTerminalFromV3 R a x)^6 ∂μ := by
  dsimp only
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D clock
  let X := tiedSameSameSummand A
  let G := X.history.original
  let mono := clock.1.2.2.2.2.1.monotone
  let G' := imageOriginal D G mono clock.1.2.2.2.2.2.1 clock.1.2.2.2.2.2.2.1
  let read := sixActualLabels A
  let star := sixOriginal (varianceMap D p)
  have inj := sixActualLabels_injective A
  have ht (i j : Fin 6) : pairMeet G' (read i,read j) = pairMeet star (i,j) := by
    rw [show pairMeet star (i,j) = _ from sixMeet (varianceMap D p) i j]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl,pairMeet,meetLevel,observationCommonLevel_self,G'.schedule.2.1]
    · have c := tiedSameSame_contacts A hp (read i) (read j) (fun e => h (inj e))
      change pairMeet G (read i,read j) = p at c
      exact (congrArg (varianceMap D) c).trans (ite_eq_right h).symm
  have law := selectedTerminalLaw_eq_of_meets R hR G' star read id (by decide)
    (fun i j => ⟨fun h => inj h,fun h => congrArg read h⟩) ht
  have mr : Measurable (fun (z : RawSample 1 G.tree) i => spinAt (G.labels (read i)) z.2) :=
    Measurable.of_eval fun i => (measurable_observationLeafSpin G.tree _).comp measurable_snd
  have hv : scalarPairMoment D X 0 1 {0,1,2} = ∫ σ, sixSigns σ ∂selectedTerminalLaw R G' read := by
    unfold selectedTerminalLaw
    change _ = ∫ σ, sixSigns σ ∂(rawLaw R (varianceMap D ∘ G.level) G.tree).map
      (fun (z : RawSample 1 G.tree) i => spinAt (G.labels (read i)) z.2)
    rw [integral_map mr.aemeasurable (measurable_of_finite sixSigns).aestronglyMeasurable]
    unfold scalarPairMoment
    dsimp only
    apply integral_congr_ae
    filter_upwards [] with z
    let get := fun i : Fin X.arity => spinAt (G.labels i) z.2
    change (∏ b ∈ ({0,1,2} : Finset (Fin 3)),
      scalarSign (get (X.pair 0 1 b).1) * scalarSign (get (X.pair 0 1 b).2)) =
      sixSigns (fun i => get (read i))
    rw [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1,2} : Finset (Fin 3))),
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    exact (mul_assoc _ _ _).symm
  change scalarPairMoment D X 0 1 {0,1,2} = _
  rw [hv,law]
  exact sixConditionalSigns D hR _

end SKUpper.Route
