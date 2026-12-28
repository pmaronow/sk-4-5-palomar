module
public import SKUpper.Marked.GenealogyRanks
public import Mathlib.Probability.Kernel.Integral

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators Classical
namespace SKUpper.Route

structure ScheduledSkeleton (Y : Type) [MeasurableSpace Y] (v k : ℕ) where
  skeleton : Y → MarkedSkeleton v k
  parent : Fin (v+1) → Fin (v+1)
  terminal : Fin k → Fin (v+1)
  parent_eq : ∀ y, (skeleton y).parent = parent
  terminal_eq : ∀ y, (skeleton y).terminal = terminal
  measured : ∀ i, Measurable (fun y => (skeleton y).level i)

theorem finiteRanks (D : Trial) : IsFiniteMeasure (freeRanks D.s) := by
  refine ⟨?_⟩
  rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

private theorem finiteAddressRanks {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) :
    IsFiniteMeasure (addressRankMeasure D T) := by
  let _ := finiteRanks D
  unfold addressRankMeasure
  let _ (i : Fin (v+1)) : IsFiniteMeasure
      (ENNReal.ofReal (((outgoingCount T i : ℝ)-1) * cdf D (T.level i)) • Measure.dirac (Sum.inl i : AddressChoice v)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

theorem measurableAddressLaw {Y : Type} [MeasurableSpace Y] {v k : ℕ}
    (D : Trial) (T : ScheduledSkeleton Y v k) :
    Measurable (fun y => addressRankMeasure D (T.skeleton y)) := by
  let _ : IsFiniteMeasure (freeRanks D.s) := finiteRanks D
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [addressRankMeasure, Measure.finsetSum_apply, Measure.add_apply,
    Measure.smul_apply, smul_eq_mul]
  apply Finset.measurable_fun_sum
  intro i _
  apply Measurable.add
  · let d := (Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i)).card +
        (Finset.univ.filter (fun a => T.terminal a = i)).card
    have he (y : Y) : outgoingCount (T.skeleton y) i = d := by
      simp [outgoingCount, d, T.parent_eq y, T.terminal_eq y]
    simp_rw [he]
    have hc : Measurable (cdf D) := (Paper.parisiCDF_monotone D.profile.val).measurable
    exact ((measurable_const.mul (hc.comp
      (measurable_subtype_coe.comp (T.measured i)))).ennreal_ofReal).mul measurable_const
  · let a : ℝ → AddressChoice v := fun w => .inr (i, w)
    have ha : Measurable a := measurable_inr.comp (measurable_const.prodMk measurable_id)
    let B : Set (Y × ℝ) := {z | a z.2 ∈ S ∧ legalAddress (T.skeleton z.1) (i, freeQuantile D z.2)}
    have hq : Measurable (fun z : Y × ℝ => (freeQuantile D z.2 : ℝ)) :=
      measurable_subtype_coe.comp
        ((QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp measurable_snd)
    have hlo : Measurable (fun z : Y × ℝ => ((T.skeleton z.1).level (T.parent i) : ℝ)) :=
      measurable_subtype_coe.comp ((T.measured (T.parent i)).comp measurable_fst)
    have hhi : Measurable (fun z : Y × ℝ => ((T.skeleton z.1).level i : ℝ)) :=
      measurable_subtype_coe.comp ((T.measured i).comp measurable_fst)
    have hB : MeasurableSet B := by
      convert ((ha.comp measurable_snd) hS).inter
        ((measurableSet_eq_fun hq hhi).union ((measurableSet_lt hlo hq).inter
          (measurableSet_lt hq hhi))) using 1
      ext z
      simp [B, legalAddress, T.parent_eq, Subtype.ext_iff]
    convert (measurable_measure_prodMk_left (ν := freeRanks D.s) hB) using 1
    funext y
    rw [Measure.map_apply ha hS, Measure.restrict_apply (ha hS)]
    rfl

def addressKernel {Y : Type} [MeasurableSpace Y] {v k : ℕ} (D : Trial)
    (T : ScheduledSkeleton Y v k) : Kernel Y (AddressChoice v) :=
  ⟨fun y => addressRankMeasure D (T.skeleton y), measurableAddressLaw D T⟩

theorem addressKernel_finite {Y : Type} [MeasurableSpace Y] {v k : ℕ}
    (D : Trial) (T : ScheduledSkeleton Y v k) (hk : 0 < k) :
    IsFiniteKernel (addressKernel D T) := by
  refine ⟨k, by simp, fun y => ?_⟩
  have hm := (addressMass D v k (T.skeleton y) hk).2
  rw [← addressRankMeasure_map D (T.skeleton y), measureReal_def,
    Measure.map_apply (measurable_choiceAddress D _) MeasurableSet.univ, preimage_univ] at hm
  let _ := finiteAddressRanks D (T.skeleton y)
  change addressRankMeasure D (T.skeleton y) univ ≤ (k : ℝ≥0∞)
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by simp)).mp (by
    simpa only [ENNReal.toReal_natCast] using (hm.le.trans (by linarith [D.floorRange.1]) : _ ≤ (k : ℝ)))

theorem jointAddressTime {Y : Type} [MeasurableSpace Y] {v k : ℕ}
    (D : Trial) (T : ScheduledSkeleton Y v k) :
    Measurable (fun z : Y × AddressChoice v => (choiceAddress D (T.skeleton z.1) z.2).2) := by
  have hs : Measurable (fun z : Y × Fin (v+1) => (T.skeleton z.1).level z.2) :=
    measurable_from_prod_countable_left T.measured
  have hf : Measurable (fun z : Y × (Fin (v+1) × ℝ) => freeQuantile D z.2.2) :=
    (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp
      (measurable_snd.comp measurable_snd)
  have h := (hs.sumElim hf).comp
    (MeasurableEquiv.prodSumDistrib Y (Fin (v+1)) (Fin (v+1) × ℝ)).measurable
  convert h using 1
  funext z
  rcases z with ⟨y, i | b⟩ <;> rfl

theorem jointRankedEvaluation {Y : Type} [MeasurableSpace Y] {v k : ℕ}
    (D : Trial) (T : ScheduledSkeleton Y v k) (hk : 0 < k)
    (F : Y → RankedSourceTests v k)
    (ho : ∀ i j, Measurable (fun y => (F y).oldPair i j))
    (hof : ∀ i, Measurable (fun z : Y × AddressChoice v => (F z.1).oldFresh i z.2))
    (hsep : Measurable (fun z : (Y × AddressChoice v) × AddressChoice v =>
      (F z.1.1).separate z.1.2 z.2))
    (hs : Measurable (fun z : Y × AddressChoice v => (F z.1).same z.2))
    (hb : Measurable (fun z : (Y × AddressChoice v) × ℝ => (F z.1.1).branch z.1.2 z.2))
    (hind : Measurable (fun z : Y × ℝ => (F z.1).independent z.2)) :
    Measurable (fun y => rankedSourceEvaluation D (T.skeleton y) (F y)) := by
  let κ := addressKernel D T
  let _ : IsFiniteKernel κ := addressKernel_finite D T hk
  let _ := finiteRanks D
  have htime := jointAddressTime D T
  have hc : Measurable (cdf D) := (Paper.parisiCDF_monotone D.profile.val).measurable
  have same := ((hc.comp (measurable_subtype_coe.comp htime)).mul hs).stronglyMeasurable
    |>.integral_kernel_prod_right' (κ := κ) |>.measurable
  have sep := hsep.stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ.comap Prod.fst measurable_fst)
  have separate := sep.integral_kernel_prod_right' (κ := κ) |>.measurable
  have hmask : MeasurableSet {z : (Y × AddressChoice v) × ℝ |
        (choiceAddress D (T.skeleton z.1.1) z.1.2).2 < freeQuantile D z.2} :=
    measurableSet_lt (htime.comp measurable_fst)
      ((QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp measurable_snd)
  have bw := (hb.indicator hmask).stronglyMeasurable.integral_prod_right' (ν := freeRanks D.s)
  have branch := bw.integral_kernel_prod_right' (κ := κ) |>.measurable
  have old : ∀ i j : Fin k, Measurable (fun y => if i = j then 0 else (F y).oldPair i j) := by
    intro i j
    split_ifs <;> first | exact measurable_const | exact ho _ _
  unfold rankedSourceEvaluation
  dsimp only
  have bsection (y : Y) (a : AddressChoice v) :
      MeasurableSet {w | (choiceAddress D (T.skeleton y) a).2 < freeQuantile D w} :=
    measurableSet_lt measurable_const
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
  simp_rw [← integral_indicator (bsection _ _)]
  exact (((((Finset.measurable_fun_sum _ (fun i _ => Finset.measurable_fun_sum _ (fun j _ =>
    old i j))).sub (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
      (hof i).stronglyMeasurable.integral_kernel_prod_right' (κ := κ) |>.measurable))).add
    separate).add same).add branch).add
    (measurable_const.mul (hind.stronglyMeasurable.integral_prod_right' |>.measurable))

inductive AddressSlot (v : ℕ) where
  | structural (branch : Fin (v+1))
  | free (branch : Fin (v+1))
deriving DecidableEq, Fintype

def AddressSlot.sample {v : ℕ} (slot : AddressSlot v) (w : ℝ) : AddressChoice v :=
  match slot with
  | .structural i => .inl i
  | .free i => .inr (i,w)

def AddressSlot.usesRank {v : ℕ} : AddressSlot v → Bool
  | .structural _ => false
  | .free _ => true

inductive MoveSlot (v k : ℕ) where
  | oldPair (ij : {ij : Fin k × Fin k // ij.1 ≠ ij.2})
  | oldFresh (i : Fin k) (a : AddressSlot v)
  | separate (a b : AddressSlot v)
  | same (a : AddressSlot v)
  | branch (a : AddressSlot v)
deriving DecidableEq, Fintype

def MoveSlot.sample {v k : ℕ} (s : MoveSlot v k) (w : ℝ × ℝ) : WithinMove v k :=
  match s with
  | .oldPair ij => .oldPair ij.val.1 ij.val.2 ij.property
  | .oldFresh i a => .oldFresh i (a.sample w.1)
  | .separate a b => .separate (a.sample w.1) (b.sample w.2)
  | .same a => .same (a.sample w.1)
  | .branch a => .branch (a.sample w.1) w.2

def MoveSlot.usage {v k : ℕ} : MoveSlot v k → Bool × Bool
  | .oldPair _ => (false,false)
  | .oldFresh _ a | .same a => (a.usesRank,false)
  | .separate a b => (a.usesRank,b.usesRank)
  | .branch a => (a.usesRank,true)

def rankSlotLaw (D : Trial) (used : Bool) : Measure ℝ :=
  if used then freeRanks D.s else Measure.dirac 0

def rankPairLaw (D : Trial) (used : Bool × Bool) : Measure (ℝ × ℝ) :=
  (rankSlotLaw D used.1).prod (rankSlotLaw D used.2)

instance (D : Trial) (used : Bool) : IsFiniteMeasure (rankSlotLaw D used) := by
  cases used <;> simp only [rankSlotLaw, Bool.false_eq_true, ite_false, ite_true]
  · infer_instance
  · exact finiteRanks D

instance (D : Trial) (used : Bool × Bool) : IsFiniteMeasure (rankPairLaw D used) := by
  unfold rankPairLaw
  infer_instance

structure ScheduledAppends (D : Trial) (I : Type) (k : ℕ) where
  base : I → HistoryTree k
  first : (x : I) → AddressedSource D (base x)
  firstGeometry : ∀ x, CanonicalAppendGeometry (first x)
  second : (x : I) → (u : WithinMove (base x).vertices k) →
    AddressedSource D (u.apply (first x)).after
  secondGeometry : ∀ x u, CanonicalAppendGeometry (second x u)

structure ScheduledRowCell {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    (F : ScheduledAppends D I k) where
  firstUsage : Bool × Bool
  secondUsage : Bool × Bool
  firstSlot : (x : I) → MoveSlot (F.base x).vertices k
  firstUsage_eq : ∀ x, (firstSlot x).usage = firstUsage
  secondSlot : (x : I) → (w : ℝ × ℝ) →
    let A := ((firstSlot x).sample w).apply (F.first x)
    MoveSlot A.after.vertices A.arity
  secondUsage_eq : ∀ x w, (secondSlot x w).usage = secondUsage
  occupied : Set ((I × (ℝ × ℝ)) × (ℝ × ℝ))
  measurableSet_occupied : MeasurableSet occupied

namespace ScheduledRowCell
variable {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ} {F : ScheduledAppends D I k}
variable (C : ScheduledRowCell F)

abbrev firstMove (x : I) (w : ℝ × ℝ) := (C.firstSlot x).sample w
abbrev firstAppend (x : I) (w : ℝ × ℝ) := (C.firstMove x w).apply (F.first x)
abbrev secondMove (x : I) (w v : ℝ × ℝ) := (C.secondSlot x w).sample v
abbrev secondAppend (x : I) (w v : ℝ × ℝ) :=
  (C.secondMove x w v).apply (F.second x (C.firstMove x w))

abbrev oldInFinal (x : I) (w v : ℝ × ℝ) :=
  (C.secondAppend x w v).keep.spin ∘ (C.firstAppend x w).keep.spin

abbrev firstInFinal (x : I) (w v : ℝ × ℝ) :=
  ((C.secondAppend x w v).keep.spin (C.firstAppend x w).first,
   (C.secondAppend x w v).keep.spin (C.firstAppend x w).second)

abbrev secondInFinal (x : I) (w v : ℝ × ℝ) :=
  ((C.secondAppend x w v).first,(C.secondAppend x w v).second)

def recordLaw {m : ℕ} (R : CascadeRow m) (x : I) (w v : ℝ × ℝ) :=
  let G := (C.secondAppend x w v).after.original
  rawLaw R G.level G.tree

def coefficient (z : (I × (ℝ × ℝ)) × (ℝ × ℝ)) : ℝ :=
  (C.firstMove z.1.1 z.1.2).coefficient D (F.base z.1.1).skeleton *
    (C.secondMove z.1.1 z.1.2 z.2).coefficient D (C.firstAppend z.1.1 z.1.2).after.skeleton

end ScheduledRowCell

structure ScheduledMoveRows (D : Trial) {I : Type} [MeasurableSpace I] {k : ℕ}
    (F : ScheduledAppends D I k) where
  rowCount : ℕ
  cell : Fin rowCount → ScheduledRowCell F
  measurableCoefficient : ∀ i, Measurable ((cell i).occupied.indicator (cell i).coefficient)

namespace ScheduledMoveRows
variable {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ} {F : ScheduledAppends D I k}

abbrev Readout (F : ScheduledAppends D I k) :=
  (x : I) → (u : WithinMove (F.base x).vertices k) →
    WithinMove (u.apply (F.first x)).after.vertices (u.apply (F.first x)).arity → ℝ

def density (A : ScheduledMoveRows D F) (f : Readout F) (i : Fin A.rowCount)
    (z : (I × (ℝ × ℝ)) × (ℝ × ℝ)) : ℝ :=
  let C := A.cell i
  C.occupied.indicator (fun t => C.coefficient t *
    f t.1.1 (C.firstMove t.1.1 t.1.2) (C.secondMove t.1.1 t.1.2 t.2)) z

def evaluate (A : ScheduledMoveRows D F) (f : Readout F) (x : I) : ℝ :=
  ∑ i, ∫ w, ∫ v, A.density f i ((x,w),v) ∂rankPairLaw D (A.cell i).secondUsage
    ∂rankPairLaw D (A.cell i).firstUsage

theorem measurable_evaluate (A : ScheduledMoveRows D F) (f : Readout F)
    (h : ∀ i, Measurable (A.density f i)) : Measurable (A.evaluate f) :=
  Finset.measurable_fun_sum _ (fun i _ =>
    ((h i).stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable)

def connectedValue {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (f : WithinMove v k → ℝ) : ℝ :=
  rankedSourceEvaluation D T {
    oldPair := fun i j => if h : i ≠ j then f (.oldPair i j h) else 0
    oldFresh := fun i a => f (.oldFresh i a)
    separate := fun a b => f (.separate a b)
    same := fun a => f (.same a)
    branch := fun a w => f (.branch a w)
    independent := fun _ => 0 }

def nativeValue (F : ScheduledAppends D I k) (f : Readout F) (x : I) : ℝ :=
  connectedValue D (F.base x).skeleton (fun u =>
    connectedValue D (u.apply (F.first x)).after.skeleton (f x u))

structure Supports (A : ScheduledMoveRows D F) (f : Readout F) : Prop where
  measurableMaskedTest : ∀ i, Measurable ((A.cell i).occupied.indicator (fun z =>
    f z.1.1 ((A.cell i).firstMove z.1.1 z.1.2) ((A.cell i).secondMove z.1.1 z.1.2 z.2)))
  bounded : ∀ i, ∃ M : ℝ, ∀ z, |A.density f i z| ≤ M
  expands : ∀ x, nativeValue F f x = A.evaluate f x

theorem Supports.measurableDensity {A : ScheduledMoveRows D F} {f : Readout F}
    (h : A.Supports f) (i : Fin A.rowCount) : Measurable (A.density f i) := by
  convert (A.measurableCoefficient i).mul (h.measurableMaskedTest i) using 1
  funext z
  by_cases hz : z ∈ (A.cell i).occupied <;> simp [density, hz]

theorem Supports.measurableNative {A : ScheduledMoveRows D F} {f : Readout F}
    (h : A.Supports f) : Measurable (nativeValue F f) := by
  rw [show nativeValue F f = A.evaluate f from funext h.expands]
  exact A.measurable_evaluate f h.measurableDensity

theorem Supports.integrableDensity {A : ScheduledMoveRows D F} {f : Readout F}
    (h : A.Supports f) (i : Fin A.rowCount)
    (μ : Measure ((I × (ℝ × ℝ)) × (ℝ × ℝ))) [IsFiniteMeasure μ] :
    Integrable (A.density f i) μ := by
  obtain ⟨M, bound⟩ := h.bounded i
  exact Integrable.of_bound (h.measurableDensity i).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun z => (Real.norm_eq_abs _).symm ▸ bound z)

theorem Supports.integrableSecond {A : ScheduledMoveRows D F} {f : Readout F}
    (h : A.Supports f) (i : Fin A.rowCount) (x : I) (w : ℝ × ℝ) :
    Integrable (fun v => A.density f i ((x,w),v)) (rankPairLaw D (A.cell i).secondUsage) := by
  obtain ⟨M, bound⟩ := h.bounded i
  exact Integrable.of_bound
    ((h.measurableDensity i).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun v => (Real.norm_eq_abs _).symm ▸ bound ((x,w),v))

theorem Supports.integral_native {A : ScheduledMoveRows D F} {f : Readout F}
    (h : A.Supports f) (π : Measure I) [IsFiniteMeasure π] :
    (∫ x, nativeValue F f x ∂π) =
      ∑ i, ∫ z, A.density f i z
        ∂((π.prod (rankPairLaw D (A.cell i).firstUsage)).prod
          (rankPairLaw D (A.cell i).secondUsage)) := by
  have jint (i : Fin A.rowCount) := h.integrableDensity i
    ((π.prod (rankPairLaw D (A.cell i).firstUsage)).prod (rankPairLaw D (A.cell i).secondUsage))
  simp_rw [h.expands]
  unfold evaluate
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_prod _ (jint i), integral_prod _ (jint i).integral_prod_left]
  · intro i _
    exact (jint i).integral_prod_left.integral_prod_left

theorem integral_native_of_majorants (A : ScheduledMoveRows D F) (f : Readout F)
    (π : Measure I) [IsFiniteMeasure π]
    (expand : ∀ᵐ x ∂π, nativeValue F f x = A.evaluate f x)
    (measured : ∀ i, Measurable (A.density f i))
    (majorants : ∀ i, ∃ g : ((I × (ℝ × ℝ)) × (ℝ × ℝ)) → ℝ,
      let μ := (π.prod (rankPairLaw D (A.cell i).firstUsage)).prod
        (rankPairLaw D (A.cell i).secondUsage)
      Integrable g μ ∧ ∀ᵐ z ∂μ, |A.density f i z| ≤ g z) :
    (∫ x, nativeValue F f x ∂π) =
      ∑ i, ∫ z, A.density f i z
        ∂((π.prod (rankPairLaw D (A.cell i).firstUsage)).prod
          (rankPairLaw D (A.cell i).secondUsage)) := by
  have jint (i : Fin A.rowCount) : Integrable (A.density f i)
      ((π.prod (rankPairLaw D (A.cell i).firstUsage)).prod (rankPairLaw D (A.cell i).secondUsage)) := by
    obtain ⟨g, hg, hle⟩ := majorants i
    apply hg.mono' (measured i).aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using hle
  rw [integral_congr_ae expand]
  unfold evaluate
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_prod _ (jint i), integral_prod _ (jint i).integral_prod_left]
  · intro i _
    exact (jint i).integral_prod_left.integral_prod_left

end ScheduledMoveRows

end SKUpper.Route
