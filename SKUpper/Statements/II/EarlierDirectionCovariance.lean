module
public import SKUpper.Definitions.Local.II.MomentData

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory QuantitativePaper
open scoped Classical
namespace SKUpper

abbrev MomentFuture (D : Trial) (a : Level) :=
  (Couplings D.N × ℝ) × ((Ici a → Field D.N) × Configuration D.N)

def momentFuture (D : Trial) (a : Level) (z : Sample D) : MomentFuture D a :=
  (z.1.1, (fun q => vectorMeasureState D.profile.val D.β (oldTime D)
    (oldTimeBound D) (q.val : ℝ).toNNReal z.1), z.2)

def MomentCompatibleExterior {Ω : Type} [m : MeasurableSpace Ω] (D : Trial) (a : Level)
    (P : Measure Ω) (path : Ω → Sample D) (F E : MeasurableSpace Ω) : Prop :=
  F = MeasurableSpace.comap path (augmentedPast (physicalLaw D) (observedPast D) a) ∧
  F ≤ E ∧ E ≤ m ∧
  ∀ S : Set (MomentFuture D a), MeasurableSet S →
    let X := fun x : Ω => S.indicator (fun _ => (1 : ℝ)) (momentFuture D a (path x))
    P[X | E] =ᵐ[P] P[X | F]

def EarlierDirectionCovarianceStatement : Prop :=
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ → ∀ a b : Level, a < b →
    0 < elapsedClock D a b ∧
    ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (path : Ω → Sample D) (F E : MeasurableSpace Ω),
      @MeasurePreserving Ω (Sample D) m
        (NullMeasurableSpace.instMeasurableSpace (μ := physicalLaw D))
        path P (@Measure.completion (Sample D) inferInstance (physicalLaw D)) →
      @MomentCompatibleExterior Ω m D a P path F E →
      let C := fun x => spinCovariance D b (path x).1
      let P_C : Ω → Matrix (Fin D.N) (Fin D.N) ℝ :=
        fun x i j => @MeasureTheory.condExp Ω ℝ E m _ _ P (fun y => C y i j) x
      (∀ᵐ x ∂P, (P_C x).PosSemidef ∧
        (((D.N : ℝ) / elapsedClock D a b) • (1 : Matrix (Fin D.N) (Fin D.N) ℝ) -
          P_C x).PosSemidef) ∧
      ∀ V : Ω → Field D.N, Measurable[E] V → MemLp V 2 P →
        (∫ x, (∑ i : Fin D.N, ∑ j : Fin D.N, C x i j * V x i * V x j) ∂P) ≤
          (D.N : ℝ) * (∫ x, ‖V x‖^2 ∂P) / elapsedClock D a b ∧
        (∫ x, (∑ i : Fin D.N, ∑ j : Fin D.N, C x i j * V x i * V x j) / (D.N : ℝ) ∂P) ≤
          (∫ x, ‖V x‖^2 ∂P) / elapsedClock D a b

end SKUpper
