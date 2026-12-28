module
public import SKUpper.Definitions.Local.II.MomentFork

@[expose] public section
noncomputable section
open MeasureTheory QuantitativePaper
namespace SKUpper

inductive MomentTest | overlap | self | thermal

def momentTail (D : Trial) (q : Level) (test : MomentTest) (y : ℝ) : ℝ :=
  match test with
  | .overlap => (replicaLaw D q).real
      {z | y < |QuantitativePaper.overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q|}
  | .self => (physicalLaw D).real {z | y < |centeredSelf D q z|}
  | .thermal => (replicaLaw D q).real
      {z | y < |QuantitativePaper.overlap D.N z.2.1 z.2.2 - selfOverlap D q z.1|}

def momentPower (D : Trial) (q : Level) (test : MomentTest) (k : ℕ) : ℝ :=
  match test with
  | .overlap => ∫ z, |QuantitativePaper.overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q|^k
      ∂replicaLaw D q
  | .self => ∫ z, |centeredSelf D q z|^k ∂physicalLaw D
  | .thermal => ∫ z, |QuantitativePaper.overlap D.N z.2.1 z.2.2 - selfOverlap D q z.1|^k
      ∂replicaLaw D q

end SKUpper
