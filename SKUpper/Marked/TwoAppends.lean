module
public import SKUpper.Marked.ContinuationGraft
public import SKUpper.Definitions.MarkedHistory

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical
namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

abbrev RawSample (m : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :=
  Couplings m × RowRecords m T

structure RecordAppend (m : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) (A : Type)
    [MeasurableSpace A] where
  vertex : FiniteCascadeRecordVertex T
  arm : (d : ℕ) → FiniteTerminalGenealogy d
  readArm : (d : ℕ) → RowRecords m (arm d) → A
  measurable_readArm : ∀ d, Measurable (readArm d)

namespace RecordAppend

variable {m j : ℕ} {T : FiniteTerminalGenealogy j} {A : Type} [MeasurableSpace A]
variable (a : RecordAppend m T A)

abbrev after := finiteCascadeContinuationGraft a.arm a.vertex

def read : RawSample m a.after → RawSample m T × A :=
  MeasurableEquiv.prodAssoc.symm ∘ Prod.map id (finiteCascadeContinuationExtract a.arm a.readArm a.vertex)

theorem measurable_read : Measurable a.read :=
  (MeasurableEquiv.measurable _).comp (measurable_id.prodMap
    (measurable_finiteCascadeContinuationExtract _ _ a.measurable_readArm _))

def kernel (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m)) :
    Kernel (RawSample m T) A :=
  (rowGraftKernel R q edge a.arm a.readArm a.vertex).comap
    (fun z : RawSample m T => ((z.1,0),z.2))
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

theorem law (R : CascadeRow m) (q : ℕ → Level) [SFinite (rowRoot R)]
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d))
    (ha : ∀ d (z : RowEntrance m), edge d z = freshEdge R z.1 (q (d+1)) (q d) z.2) :
    (rawLaw R q a.after).map a.read = rawLaw R q T ⊗ₘ a.kernel R q edge :=
  rawLaw_graft_eq_compProd R q edge he ha a.arm a.readArm a.measurable_readArm a.vertex

end RecordAppend

structure RecordAppends (m : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) (A B : Type)
    [MeasurableSpace A] [MeasurableSpace B] where
  first : RecordAppend m T A
  second : RecordAppend m first.after B

namespace RecordAppends
variable {m j : ℕ} {T : FiniteTerminalGenealogy j} {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
variable (s : RecordAppends m T A B)

def read := Prod.map s.first.read (id : B → B) ∘ s.second.read

theorem measurable_read : Measurable s.read :=
  (s.first.measurable_read.prodMap measurable_id).comp s.second.measurable_read

def staged (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m)) :=
  (rawLaw R q s.first.after ⊗ₘ s.second.kernel R q edge).map (Prod.map s.first.read id)

theorem law (R : CascadeRow m) (q : ℕ → Level) [SFinite (rowRoot R)]
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d))
    (ha : ∀ d (z : RowEntrance m), edge d z = freshEdge R z.1 (q (d+1)) (q d) z.2) :
    (rawLaw R q s.first.after).map s.first.read = rawLaw R q T ⊗ₘ s.first.kernel R q edge ∧
    (rawLaw R q s.second.after).map s.read = s.staged R q edge := by
  refine ⟨s.first.law R q edge he ha, ?_⟩
  unfold read staged
  rw [← Measure.map_map (s.first.measurable_read.prodMap measurable_id) s.second.measurable_read,
    s.second.law R q edge he ha]

end RecordAppends

theorem twoAppendComparison {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (D : Trial) (ζ : Fin 2 → Level) (π : Measure (Level × Level))
    (outside : Level × Level → ℝ)
    (s : (Level × Level) → Level → RecordAppends ((D.N-1)+2) protectedTree A B)
    (Z : (RawSample ((D.N-1)+2) protectedTree × A) × B → ℝ) (hZ : Measurable Z)
    (edge : (Level × Level) → Level → ℕ →
      Kernel (RowEntrance ((D.N-1)+2)) (VectorBrownianSample ((D.N-1)+2)))
    [SFinite (rowRoot (twoProbeRow D ζ))]
    (he : ∀ᵐ z ∂π, ∀ t ∈ ({z.1, z.2} : Set Level), ∀ d, IsMarkovKernel (edge z t d))
    (ha : ∀ᵐ z ∂π, ∀ t ∈ ({z.1, z.2} : Set Level), ∀ d (y : RowEntrance ((D.N-1)+2)),
      edge z t d y = freshEdge (twoProbeRow D ζ) y.1 (protectedSchedule t z.2 (d+1))
        (protectedSchedule t z.2 d) y.2) :
    let R := twoProbeRow D ζ
    let original := fun z t => ∫ x, Z ((s z t).read x)
      ∂rawLaw R (protectedSchedule t z.2) (s z t).second.after
    let staged := fun z t => ∫ x, Z x ∂(s z t).staged R (protectedSchedule t z.2) (edge z t)
    (∀ᵐ z ∂π, ∀ t ∈ ({z.1,z.2} : Set Level),
      (rawLaw R (protectedSchedule t z.2) (s z t).first.after).map (s z t).first.read =
        rawLaw R (protectedSchedule t z.2) protectedTree ⊗ₘ
          (s z t).first.kernel R (protectedSchedule t z.2) (edge z t) ∧
      original z t = staged z t) ∧
    (∫ z, outside z * (original z z.2 - original z z.1) ∂π) =
      ∫ z, outside z * (staged z z.2 - staged z z.1) ∂π ∧
    ∀ z : Level × Level, z.1 = z.2 → original z z.2 - original z z.1 = 0 := by
  intro R original staged
  have same : ∀ᵐ z ∂π, ∀ t ∈ ({z.1,z.2} : Set Level),
      (rawLaw R (protectedSchedule t z.2) (s z t).first.after).map (s z t).first.read =
        rawLaw R (protectedSchedule t z.2) protectedTree ⊗ₘ
          (s z t).first.kernel R (protectedSchedule t z.2) (edge z t) ∧
      original z t = staged z t := by
    filter_upwards [he, ha] with z hp hk
    intro t ht
    obtain ⟨h₁,h₂⟩ := (s z t).law R _ _ (hp t ht) (hk t ht)
    refine ⟨h₁, ?_⟩
    dsimp only [original, staged]
    rw [← h₂, integral_map (s z t).measurable_read.aemeasurable hZ.aestronglyMeasurable]
  refine ⟨same, integral_congr_ae ?_, fun z h => by rw [h, sub_self]⟩
  filter_upwards [same] with z hz
  rw [(hz _ (by simp)).2, (hz z.1 (by simp)).2]

end SKUpper.Marked
