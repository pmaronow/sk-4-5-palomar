module
public import SX.Long.Statements.ExteriorMotion
public import SX.Long.Statements.ExteriorTwig

@[expose] public section
open MeasureTheory Set Filter SKUpper
open scoped Classical

namespace SKSharp.Long
noncomputable section
namespace Exterior
open Heat Heat.Sites Heat.Placement Cavity UpperFlank LongTwig

abbrev Selected := {I : Labels // I ∈ pool.powersetCard 2}
def LabelsMatch (book : Selected → Panel) :=
  ∀ I, I.val = {(book I).i,(book I).j}

def Extends (d : Row) (f : Panel) (G : LongList → ℝ) : Prop :=
  ContinuousOn G {z | 0 < z.2 ∧ z.2 ≤ z.1 ∧ z.1 < 1} ∧
    ∀ z, strict z → G z = regular d f z

def weighted (d : Row) (book : Selected → Panel) (G : Selected → LongList → ℝ)
    (z : LongList) : ℝ :=
  d.Q.alpha^2/8 * ((pool.card.choose 2 : ℝ)⁻¹ * ∑ I, (G I z + block d (book I) z))

def LocateTwigStatement : Prop := LongTwig.TwigLocalizationStatement
def PanelsStatement : Prop := ∃ book : Selected → Panel, LabelsMatch book

def StampsStatement : Prop :=
  ∀ (d : Row) (f : Panel) z, strict z → response d f z = regular d f z +
    ∑ u : Choice, LongTwig.literal d.D d.ht.1 d.Q d.H f.i f.j u z.1 z.2

def PartitionStatement : Prop :=
  ∀ (d : Row) (f : Panel) z, strict z → response d f z = regular d f z + block d f z

def ExtendStatement : Prop := ∀ d f, ∃ G, Extends d f G

def LimitStatement : Prop :=
  ∀ d t, Data d t → ∀ f G, Extends d f G →
    (∀ l, Lower l → ∀ r ∈ f.rest, Paid d.π (rise l (route d f r)) (t^5*cost d)) →
    Paid d.π (diff G) (t^6*cost d)

def ChartStatement : Prop :=
  ExpandStatement → TraceTwigStatement → PartitionStatement →
  ∀ d : Row, Support d → ∀ book, LabelsMatch book → ∀ G,
    (∀ I, Extends d (book I) (G I)) →
    ∀ᵐ z ∂d.π, d.quadratic z = diff (weighted d book G) z

def PoolEstimateStatement : Prop :=
  ∀ d t, Data d t → ∀ book, LabelsMatch book → ∀ G : Selected → LongList → ℝ,
    (∀ I, Paid d.π (diff (G I)) (t^6*cost d)) →
    (∀ I u, Paid d.π (diff (groupedAt d (book I) u)) (t^5*cost d)) →
    Paid d.π (diff (weighted d book G)) (t^8*cost d)

def TracePartsStatement : Prop :=
  LocateTwigStatement ∧ PanelsStatement ∧ StampsStatement ∧ ExtendStatement ∧
  LimitStatement ∧ ChartStatement ∧ PoolEstimateStatement

def PriceStatement : Prop :=
  ∀ d t, Data d t → Paid d.π d.quadratic (t^8*cost d)
end Exterior

def ExteriorPartsStatement : Prop :=
  Exterior.DataPartsStatement ∧ Exterior.MotionPartsStatement ∧
    Exterior.TwigPartsStatement ∧ Exterior.TracePartsStatement

end
end SKSharp.Long
