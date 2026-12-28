module
public import SKUpper.Assemblies.VI.ReservedNativeScheduleV7

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper

structure ReservedReducedScheduleV7 (Y : Type) [MeasurableSpace Y] (v k : ℕ) where
  skeleton : Y → MarkedSkeleton v k
  parent : Fin (v+1) → Fin (v+1)
  terminal : Fin k → Fin (v+1)
  parent_eq : ∀ y, (skeleton y).parent = parent
  terminal_eq : ∀ y, (skeleton y).terminal = terminal
  measured : ∀ i, Measurable (fun y => (skeleton y).level i)

inductive ReservedRankedAddressV7 (Y : Type) [MeasurableSpace Y] (v : ℕ)
  | structural (i : Fin (v+1))
  | free (i : Fin (v+1)) (rank : Y → ℝ) (measured : Measurable rank)

namespace ReservedRankedAddressV7

variable {Y : Type} [MeasurableSpace Y] {v k : ℕ}

def eval (b : ReservedRankedAddressV7 Y v) (y : Y) : AddressChoice v :=
  match b with
  | .structural i => .inl i
  | .free i rank _ => .inr (i,rank y)

theorem measurable_time (D : Trial) (T : ReservedReducedScheduleV7 Y v k)
    (b : ReservedRankedAddressV7 Y v) :
    Measurable (fun y => (choiceAddress D (T.skeleton y) (b.eval y)).2) := by
  cases b with
  | structural i => exact T.measured i
  | free i rank h => exact (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp h

theorem measurableSet_legal (D : Trial) (T : ReservedReducedScheduleV7 Y v k)
    (b : ReservedRankedAddressV7 Y v) :
    MeasurableSet {y | legalChoice D (T.skeleton y) (b.eval y)} := by
  cases b with
  | structural i => exact MeasurableSet.univ
  | free i rank hr =>
    have hq : Measurable (fun y => (freeQuantile D (rank y) : ℝ)) :=
      measurable_subtype_coe.comp
        ((QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp hr)
    have hlo : Measurable (fun y => ((T.skeleton y).level (T.parent i) : ℝ)) :=
      measurable_subtype_coe.comp (T.measured (T.parent i))
    have hhi : Measurable (fun y => ((T.skeleton y).level i : ℝ)) :=
      measurable_subtype_coe.comp (T.measured i)
    convert (hr (measurableSet_Ioo : MeasurableSet (Ioo 0 (1-D.s)))).inter
      ((measurableSet_eq_fun hq hhi).union ((measurableSet_lt hlo hq).inter (measurableSet_lt hq hhi))) using 1
    ext y
    simp [eval,legalChoice,legalAddress,T.parent_eq y,Subtype.ext_iff]

theorem measurable_coefficient (D : Trial) (T : ReservedReducedScheduleV7 Y v k)
    (b : ReservedRankedAddressV7 Y v) :
    Measurable (fun y => addressCoefficient D (T.skeleton y) (b.eval y)) := by
  cases b with
  | structural i =>
    let d := (Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i)).card +
      (Finset.univ.filter (fun a => T.terminal a = i)).card
    have he (y : Y) : outgoingCount (T.skeleton y) i = d := by
      simp [outgoingCount,d,T.parent_eq y,T.terminal_eq y]
    have hcdf : Measurable (cdf D) := (Paper.parisiCDF_monotone D.profile.val).measurable
    simp only [eval,addressCoefficient,legalChoice,ite_true,he]
    exact (measurable_const (a := (d : ℝ)-1)).mul
      (hcdf.comp (measurable_subtype_coe.comp (T.measured i)))
  | free i rank hr =>
    simpa [eval,addressCoefficient] using
      Measurable.ite (measurableSet_legal D T (.free i rank hr))
        (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ)))

end ReservedRankedAddressV7

inductive ReservedRankedMoveV7 (Y : Type) [MeasurableSpace Y] (v k : ℕ)
  | oldPair (i j : Fin k) (ne : i ≠ j)
  | oldFresh (i : Fin k) (b : ReservedRankedAddressV7 Y v)
  | separate (b c : ReservedRankedAddressV7 Y v)
  | same (b : ReservedRankedAddressV7 Y v)
  | branch (b : ReservedRankedAddressV7 Y v) (rank : Y → ℝ) (measured : Measurable rank)

namespace ReservedRankedMoveV7

variable {Y : Type} [MeasurableSpace Y] {v k : ℕ}

def eval (m : ReservedRankedMoveV7 Y v k) (y : Y) : WithinMove v k :=
  match m with
  | .oldPair i j ne => .oldPair i j ne
  | .oldFresh i b => .oldFresh i (b.eval y)
  | .separate b c => .separate (b.eval y) (c.eval y)
  | .same b => .same (b.eval y)
  | .branch b rank _ => .branch (b.eval y) (rank y)

theorem measurable_coefficient (D : Trial) (T : ReservedReducedScheduleV7 Y v k)
    (m : ReservedRankedMoveV7 Y v k) :
    Measurable (fun y => (m.eval y).coefficient D (T.skeleton y)) := by
  cases m with
  | oldPair i j h => exact measurable_const
  | oldFresh i b =>
    exact measurable_const.mul (b.measurable_coefficient D T)
  | separate b c =>
    exact (b.measurable_coefficient D T).mul (c.measurable_coefficient D T)
  | same b =>
    have hcdf : Measurable (cdf D) := (Paper.parisiCDF_monotone D.profile.val).measurable
    exact (hcdf.comp (measurable_subtype_coe.comp (b.measurable_time D T))).mul
      (b.measurable_coefficient D T)
  | branch b rank hrank =>
    have htime := measurable_subtype_coe.comp (b.measurable_time D T)
    have hq := measurable_subtype_coe.comp
      ((QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp hrank)
    exact Measurable.ite ((hrank measurableSet_Ioo).inter (measurableSet_lt htime hq))
      (b.measurable_coefficient D T) measurable_const

end ReservedRankedMoveV7

structure ReservedSourceMoveStratumV7 {Y : Type} [MeasurableSpace Y] {D : Trial} {k : ℕ}
    (s : Y → Marked.SourceMoves D k) where
  baseVertices : ℕ
  firstVertices : ℕ
  firstArity : ℕ
  base : ReservedReducedScheduleV7 Y baseVertices k
  first : ReservedReducedScheduleV7 Y firstVertices firstArity
  firstMove : ReservedRankedMoveV7 Y baseVertices k
  secondMove : ReservedRankedMoveV7 Y firstVertices firstArity
  baseVertices_eq : ∀ y, (s y).base.vertices = baseVertices
  firstVertices_eq : ∀ y, (s y).first.after.vertices = firstVertices
  firstArity_eq : ∀ y, (s y).first.arity = firstArity
  base_eq : ∀ y, HEq (s y).base.skeleton (base.skeleton y)
  first_eq : ∀ y, HEq (s y).first.after.skeleton (first.skeleton y)
  firstMove_eq : ∀ y, HEq (s y).firstMove (firstMove.eval y)
  secondMove_eq : ∀ y, HEq (s y).secondMove (secondMove.eval y)

private theorem withinMove_coefficient_heq {v k w l : ℕ}
    (D : Trial) {T : MarkedSkeleton v k} {S : MarkedSkeleton w l}
    {m : WithinMove v k} {n : WithinMove w l}
    (hv : v = w) (hk : k = l) (hT : HEq T S) (hn : HEq m n) :
    m.coefficient D T = n.coefficient D S := by
  subst w
  subst l
  rw [eq_of_heq hT,eq_of_heq hn]

theorem ReservedSourceMoveStratumV7.measurable_coefficient {Y : Type} [MeasurableSpace Y]
    {D : Trial} {k : ℕ} {s : Y → Marked.SourceMoves D k} (S : ReservedSourceMoveStratumV7 s) :
    Measurable (fun y => (s y).coefficient) := by
  have eq (y : Y) : (s y).coefficient =
      (S.firstMove.eval y).coefficient D (S.base.skeleton y) *
        (S.secondMove.eval y).coefficient D (S.first.skeleton y) :=
    congrArg₂ (· * ·)
      (withinMove_coefficient_heq D (S.baseVertices_eq y) rfl (S.base_eq y) (S.firstMove_eq y))
      (withinMove_coefficient_heq D (S.firstVertices_eq y) (S.firstArity_eq y)
        (S.first_eq y) (S.secondMove_eq y))
  rw [funext eq]
  exact (S.firstMove.measurable_coefficient D S.base).mul
    (S.secondMove.measurable_coefficient D S.first)

end SKUpper
