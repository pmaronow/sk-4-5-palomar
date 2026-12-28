module
public import SKUpper.Assemblies.III.RouteSingleForkNativeChartTransport
public import SKUpper.Assemblies.III.RouteSingleForkNativeChartReadout

@[expose] public section
noncomputable section
open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy MeasureTheory ProbabilityTheory
open scoped Classical

namespace SKUpper.Route.NativeCut

structure ChildBlock {d : ℕ} (clock : ℕ → Level) (U : FiniteTerminalGenealogy d) where
  depth : ℕ
  tree : FiniteTerminalGenealogy depth
  child : ClockChild clock U tree

def childBlocks (clock : ℕ → Level) (hc : Antitone clock) :
    {d : ℕ} → (U : FiniteTerminalGenealogy d) → List (ChildBlock clock U)
  | _, .leaf => [⟨0, .leaf, .terminal⟩]
  | _, .fork U V =>
    ((childBlocks clock hc U).map fun C => ⟨C.depth,C.tree,.left C.child⟩) ++
      ((childBlocks clock hc V).map fun C => ⟨C.depth,C.tree,.right C.child⟩)
  | j+1, .advance U =>
    if h : clock (j+1) = clock j then
      (childBlocks clock hc U).map fun C => ⟨C.depth,C.tree,.plateau h C.child⟩
    else [⟨j+1, .advance U, .positive (lt_of_le_of_ne (hc (Nat.le_succ j)) h)⟩]

def leftMarks {A B : Type*} (marks : List (A ⊕ B)) : List A :=
  marks.filterMap fun a => match a with | .inl l => some l | .inr _ => none

def rightMarks {A B : Type*} (marks : List (A ⊕ B)) : List B :=
  marks.filterMap fun a => match a with | .inl _ => none | .inr r => some r

def ClockChild.blockMarks {clock : ℕ → Level} :
    {d : ℕ} → {U : FiniteTerminalGenealogy d} → {c : ℕ} →
    {V : FiniteTerminalGenealogy c} → ClockChild clock U V →
      List (SpinAddress U) → List (SpinAddress V)
  | _, _, _, _, .terminal, marks => marks
  | _, _, _, _, .positive _, marks => marks
  | _, _, _, _, .plateau _ C, marks => C.blockMarks marks
  | _, _, _, _, .left C, marks => C.blockMarks (leftMarks marks)
  | _, _, _, _, .right C, marks => C.blockMarks (rightMarks marks)

def labeledScalarProduct {I : Type*} (marks : List I) (spin : I → Configuration 1) : ℝ :=
  (marks.map fun i => Paper.spinSign (spin i 0)).prod

theorem labeledScalarProduct_abs_le {I : Type*} (marks : List I) (spin : I → Configuration 1) :
    |labeledScalarProduct marks spin| ≤ 1 := by
  induction marks with
  | nil => simp [labeledScalarProduct]
  | cons i marks ih =>
    change |Paper.spinSign (spin i 0) * labeledScalarProduct marks spin| ≤ 1
    rw [abs_mul]
    have z : |Paper.spinSign (spin i 0)| = 1 := by cases spin i 0 <;> norm_num [Paper.spinSign]
    simpa only [z,one_mul] using ih

theorem labeledScalarProduct_fork {A B : Type*} (marks : List (A ⊕ B))
    (l : A → Configuration 1) (r : B → Configuration 1) :
    labeledScalarProduct marks (Sum.elim l r) =
      labeledScalarProduct (leftMarks marks) l * labeledScalarProduct (rightMarks marks) r := by
  induction marks with
  | nil => simp [labeledScalarProduct,leftMarks,rightMarks]
  | cons a marks ih =>
    cases a with
    | inl a =>
      change Paper.spinSign (l a 0) * labeledScalarProduct marks (Sum.elim l r) =
        (Paper.spinSign (l a 0) * labeledScalarProduct (leftMarks marks) l) *
          labeledScalarProduct (rightMarks marks) r
      rw [ih]
      ring
    | inr b =>
      change Paper.spinSign (r b 0) * labeledScalarProduct marks (Sum.elim l r) =
        labeledScalarProduct (leftMarks marks) l *
          (Paper.spinSign (r b 0) * labeledScalarProduct (rightMarks marks) r)
      rw [ih]
      ring

def childScalarMean {d : ℕ} {U : FiniteTerminalGenealogy d} {anchor : ℕ → Level}
    (R : CascadeRow 1) (clock : ℕ → Level) (marks : List (SpinAddress U))
    (x : RowEntrance 1) (C : ChildBlock anchor U) : ℝ :=
  ∫ σ, labeledScalarProduct (C.child.blockMarks marks) (labelTerminalSamples C.tree σ)
    ∂rowSpinKernel R clock (rowScheduleKernel R clock) C.tree x

theorem labeledScalarProduct_integral_eq_factors {d : ℕ} (U : FiniteTerminalGenealogy d)
    (R : CascadeRow 1) (hR : AdmissibleRow R) (anchor clock : ℕ → Level)
    (ha : Antitone anchor) (hc : Antitone clock)
    (same : ∀ i, anchor (i+1) = anchor i ↔ clock (i+1) = clock i)
    (marks : List (SpinAddress U)) (x : RowEntrance 1) :
    (∫ z, labeledScalarProduct marks (labelTerminalSamples U z) ∂clockChildProduct R clock U x) =
      ((childBlocks anchor ha U).map (childScalarMean R clock marks x)).prod := by
  induction U with
  | leaf => simp [childBlocks,childScalarMean,clockChildProduct,ClockChild.blockMarks,rowSpinKernel_leaf]
  | @advance j U ih =>
    by_cases h : anchor (j+1) = anchor j
    · rw [childBlocks,dite_eq_left h,clockChildProduct,ite_eq_left ((same j).mp h),List.map_map]
      change (∫ z, labeledScalarProduct marks (labelTerminalSamples U z) ∂clockChildProduct R clock U x) =
        ((childBlocks anchor ha U).map (childScalarMean (U := U) R clock marks x)).prod
      exact ih marks
    · have h' : clock (j+1) ≠ clock j := fun e => h ((same j).mpr e)
      simp [childBlocks,h,clockChildProduct,h',childScalarMean,ClockChild.blockMarks]
  | fork U V ihU ihV =>
    let _ := clockChildProduct_markov R hR clock hc U
    let _ := clockChildProduct_markov R hR clock hc V
    rw [clockChildProduct,Kernel.prod_apply]
    have point (z : FiniteCascadeGenealogy.Samples (Configuration 1) (U.fork V).asGenealogy) :
        labeledScalarProduct marks (labelTerminalSamples (U.fork V) z) =
          labeledScalarProduct (leftMarks marks) (labelTerminalSamples U z.1) *
            labeledScalarProduct (rightMarks marks) (labelTerminalSamples V z.2) :=
      labeledScalarProduct_fork _ _ _
    simp_rw [point]
    let F := fun z => labeledScalarProduct (leftMarks marks) (labelTerminalSamples U z)
    let G := fun z => labeledScalarProduct (rightMarks marks) (labelTerminalSamples V z)
    change (∫ z, F z.1 * G z.2 ∂((clockChildProduct R clock U) x).prod
      ((clockChildProduct R clock V) x)) = _
    rw [integral_prod_mul, ihU (leftMarks marks), ihV (rightMarks marks)]
    simp only [childBlocks,List.map_append,List.prod_append,List.map_map]
    rfl

end SKUpper.Route.NativeCut
