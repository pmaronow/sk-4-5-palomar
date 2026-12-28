module
public import SKUpper.Assemblies.VI.ReservedSkeletonRankRelabelV7

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical BigOperators
namespace SKUpper

def ReservedMoveTransportV6.HasRankInverseV13 {D : Trial} {k l : ℕ}
    {H : HistoryTree k} {J : HistoryTree l} (M : ReservedMoveTransportV6 D H J) : Prop :=
  ∃ inv : AddressChoice J.vertices → AddressChoice H.vertices, Measurable inv ∧
    ∀ᵐ x ∂addressRankMeasure D H.skeleton, inv (M.rank x) = x

private theorem integral_comp_of_aeLeftInverse {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableEq V] {μ : Measure U} {ν : Measure V} {f : U → V} {inv : V → U}
    (hf : Measurable f) (hi : Measurable inv) (push : μ.map f = ν)
    (left : ∀ᵐ x ∂μ, inv (f x) = x) (test : V → ℝ) :
    (∫ x, test (f x) ∂μ) = ∫ y, test y ∂ν := by
  by_cases hm : AEStronglyMeasurable test ν
  · exact (integral_map hf.aemeasurable (push.symm ▸ hm)).symm.trans
      (congrArg (fun law => ∫ y, test y ∂law) push)
  have right : ∀ᵐ y ∂ν, f (inv y) = y := by
    rw [← push]
    change ∀ᵐ y ∂μ.map f, (f ∘ inv) y = id y
    exact (ae_map_iff hf.aemeasurable (measurableSet_eq_fun (hf.comp hi) measurable_id)).mpr
      (left.mono fun _ h => congrArg f h)
  have pushInv : ν.map inv = μ := by
    have e : inv ∘ f =ᵐ[μ] id := left
    rw [← push, Measure.map_map hi hf, Measure.map_congr e, Measure.map_id]
  have hfalse : ¬AEStronglyMeasurable (test ∘ f) μ := by
    intro h
    apply hm
    have hr : AEStronglyMeasurable ((test ∘ f) ∘ inv) ν :=
      (pushInv.symm ▸ h).comp_measurable hi
    exact hr.congr (right.mono fun _ e => congrArg test e)
  change (∫ x, (test ∘ f) x ∂μ) = _
  rw [integral_non_aestronglyMeasurable hfalse, integral_non_aestronglyMeasurable hm]

private theorem measurableEq_addressChoice (v : ℕ) : MeasurableEq (AddressChoice v) := by
  let tag : AddressChoice v → ℕ := Sum.elim (fun i => i.val) (fun x => x.1.val + (v+1))
  let rank : AddressChoice v → ℝ := Sum.elim (fun _ => 0) Prod.snd
  have ht : Measurable tag := (measurable_of_finite _).sumElim
    ((measurable_of_finite (fun i : Fin (v+1) => i.val + (v+1))).comp measurable_fst)
  have hr : Measurable rank := measurable_const.sumElim measurable_snd
  have eq (a b : AddressChoice v) : a = b ↔ tag a = tag b ∧ rank a = rank b := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨h,g⟩
      cases a with
      | inl i =>
        cases b with
        | inl j => exact congrArg Sum.inl (Fin.ext h)
        | inr x =>
          have hi := i.isLt
          change i.val = x.1.val + (v+1) at h
          omega
      | inr x =>
        cases b with
        | inl j =>
          have hj := j.isLt
          change x.1.val + (v+1) = j.val at h
          omega
        | inr y =>
          change x.1.val + (v+1) = y.1.val + (v+1) at h
          exact congrArg Sum.inr (Prod.ext (Fin.ext (by omega)) g)
  constructor
  change MeasurableSet {p : AddressChoice v × AddressChoice v | p.1 = p.2}
  simp_rw [eq]
  exact (measurableSet_eq_fun (ht.comp measurable_fst) (ht.comp measurable_snd)).inter
    (measurableSet_eq_fun (hr.comp measurable_fst) (hr.comp measurable_snd))

namespace ReservedMoveTransportV6
variable {D : Trial} {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}

theorem within_eq_of_inverseV13 (M : ReservedMoveTransportV6 D H J)
    (inverse : M.HasRankInverseV13) (F : WithinMove J.vertices l → ℝ) :
    withinMoveIntegral (D := D) H (F ∘ M.move) = withinMoveIntegral (D := D) J F := by
  obtain ⟨inv,hi,hleft⟩ := inverse
  let μ := addressRankMeasure D H.skeleton
  let ν := addressRankMeasure D J.skeleton
  let τ := freeRanks D.s
  let f := M.rank
  let e := M.name
  let _ := measurableEq_addressChoice J.vertices
  have pull (test : AddressChoice J.vertices → ℝ) :
      (∫ a, test (f a) ∂μ) = ∫ a, test a ∂ν :=
    integral_comp_of_aeLeftInverse M.measurableRank hi M.rankLaw hleft test
  have fresh (i : Fin l) :
      (∫ a, F (.oldFresh i (f a)) ∂μ) = ∫ a, F (.oldFresh i a) ∂ν := pull (fun a => F (.oldFresh i a))
  have separate :
      (∫ a, (∫ b, F (.separate (f a) (f b)) ∂μ) ∂μ) =
      ∫ a, (∫ b, F (.separate a b) ∂ν) ∂ν := by
    calc
      _ = ∫ a, (∫ b, F (.separate (f a) b) ∂ν) ∂μ :=
        integral_congr_ae (.of_forall fun a => pull (fun b => F (.separate (f a) b)))
      _ = _ := pull (fun a => ∫ b, F (.separate a b) ∂ν)
  have same :
      (∫ a, cdf D (choiceAddress D H.skeleton a).2 * F (.same (f a)) ∂μ) =
      ∫ a, cdf D (choiceAddress D J.skeleton a).2 * F (.same a) ∂ν := by
    calc
      _ = ∫ a, cdf D (choiceAddress D J.skeleton (f a)).2 * F (.same (f a)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [M.levels] with a h
        rw [h]
      _ = _ := pull (fun a => cdf D (choiceAddress D J.skeleton a).2 * F (.same a))
  have branch :
      (∫ a, (∫ w in {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w},
        F (.branch (f a) w) ∂τ) ∂μ) =
      ∫ a, (∫ w in {w | (choiceAddress D J.skeleton a).2 < freeQuantile D w},
        F (.branch a w) ∂τ) ∂ν := by
    calc
      _ = ∫ a, (∫ w in {w | (choiceAddress D J.skeleton (f a)).2 < freeQuantile D w},
        F (.branch (f a) w) ∂τ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [M.levels] with a h
        rw [h]
      _ = _ := pull (fun a => ∫ w in {w | (choiceAddress D J.skeleton a).2 < freeQuantile D w},
        F (.branch a w) ∂τ)
  have pair (i j : Fin k) :
      (if h : i ≠ j then (F ∘ M.move) (.oldPair i j h) else 0) =
        if h : e i ≠ e j then F (.oldPair (e i) (e j) h) else 0 := by
    by_cases h : i = j
    · subst j
      simp
    · have h' : e i ≠ e j := fun eq => h (e.injective eq)
      simp only [dite_eq_left h,dite_eq_left h',Function.comp_apply,move,WithinMove.mapNamesV6,e]
  let R := withinMoveReadoutV6 F
  have pulled : withinMoveReadoutV6 (F ∘ M.move) = R.pullNamesV6 e f := by
    simp only [R,withinMoveReadoutV6,RankedSourceTests.pullNamesV6]
    rw [funext fun i => funext (pair i)]
    rfl
  have pairs : (∑ i, ∑ j, if i = j then 0 else R.oldPair (e i) (e j)) =
      ∑ i, ∑ j, if i = j then 0 else R.oldPair i j := by
    calc
      _ = ∑ i, ∑ j : Fin l, if e i = j then 0 else R.oldPair (e i) j := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [e.apply_eq_iff_eq] using
          (Equiv.sum_comp e (fun j => if e i = j then 0 else R.oldPair (e i) j))
      _ = _ := Equiv.sum_comp e (fun i => ∑ j, if i = j then 0 else R.oldPair i j)
  have freshNames := Equiv.sum_comp e (fun i => ∫ a, F (.oldFresh i a) ∂ν)
  change rankedSourceEvaluation D H.skeleton (withinMoveReadoutV6 (F ∘ M.move)) =
    rankedSourceEvaluation D J.skeleton R
  rw [pulled]
  simp only [rankedSourceEvaluation,RankedSourceTests.pullNamesV6,Function.comp_apply,pairs]
  change _ - 2 * (∑ i, ∫ a, F (.oldFresh (e i) (f a)) ∂μ) +
    (∫ a, (∫ b, F (.separate (f a) (f b)) ∂μ) ∂μ) +
    (∫ a, cdf D (choiceAddress D H.skeleton a).2 * F (.same (f a)) ∂μ) +
    (∫ a, (∫ w in {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w},
      F (.branch (f a) w) ∂τ) ∂μ) + _ =
    _ - 2 * (∑ i, ∫ a, F (.oldFresh i a) ∂ν) +
    (∫ a, (∫ b, F (.separate a b) ∂ν) ∂ν) +
    (∫ a, cdf D (choiceAddress D J.skeleton a).2 * F (.same a) ∂ν) +
    (∫ a, (∫ w in {w | (choiceAddress D J.skeleton a).2 < freeQuantile D w},
      F (.branch a w) ∂τ) ∂ν) + _
  simp only [fresh,separate,same,branch,freshNames]

theorem within_eq_of_inverse_congrV13 (M : ReservedMoveTransportV6 D H J)
    (inverse : M.HasRankInverseV13)
    {F : WithinMove H.vertices k → ℝ} {G : WithinMove J.vertices l → ℝ}
    (eq : ReservedWithinMoveAEV6 D H (fun u => F u = G (M.move u))) :
    withinMoveIntegral (D := D) H F = withinMoveIntegral (D := D) J G :=
  eq.integral_congr.trans (M.within_eq_of_inverseV13 inverse G)

end ReservedMoveTransportV6

theorem ReservedSkeletonRelabelV7.hasRankInverseV13 {D : Trial} {k l : ℕ}
    {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) :
    (R.moveTransport (D := D)).HasRankInverseV13 := by
  refine ⟨R.rankEquiv.symm,?_,.of_forall R.rankEquiv.symm_apply_apply⟩
  have hv : Measurable R.vertex.symm := measurable_of_finite _
  exact (measurable_inl.comp hv).sumElim
    (measurable_inr.comp ((hv.comp measurable_fst).prodMk measurable_snd))

end SKUpper
