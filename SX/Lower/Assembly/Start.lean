module
public import SX.Lower.Statements.Start

@[expose] public section
open MeasureTheory Filter Set SKUpper
open scoped Classical
namespace SKSharp.Low
noncomputable section

variable {P : Parameters} {p q : Sample P → Prop}

theorem Along.mono (h : Along P p) (f : ∀ X, p X → q X) : Along P q :=
  Filter.Eventually.mono h fun _ hb => Filter.Eventually.mono hb fun _ hn X b n => f X (hn X b n)

theorem Along.and (h : Along P p) (g : Along P q) : Along P (fun X => p X ∧ q X) :=
  (Filter.Eventually.and h g).mono fun _ hb => (hb.1.and hb.2).mono fun _ hn X b n =>
    ⟨hn.1 X b n, hn.2 X b n⟩

theorem geometry_of_start (d : DesignStatement) (s : SupportStatement)
    (l : LocalStatement) (r : StabilityStatement) : GeometryStatement := by
  intro P
  obtain ⟨A,hA⟩ := l d P
  obtain ⟨B,hB⟩ := r P
  let C := max A B
  refine ⟨C, Along.mono (Along.and (d P) (Along.and (s d P)
    (Along.and (hA C (le_max_left ..)) (hB C (le_max_right ..))))) ?_⟩
  rintro X ⟨⟨t,f,m,a,b,e⟩,u,w,v,z⟩
  exact ⟨t,f,m,a,b,e,u,w,v,z⟩

theorem charts_of_start (h : Shared) (g : GeometryStatement) (o : OrderStatement)
    (c : CastStatement) (y : CenteringStatement) (r : ContinuityStatement) :
    ChartsStatement := by
  intro P
  refine Along.mono (Along.and (o g P) (Along.and (y h g o c P) (r h g o c P))) ?_
  rintro X ⟨⟨a,b,t⟩,m,e,f⟩
  obtain ⟨i,k,l⟩ := c P X
  exact ⟨a,b,t,i,m,l,e,k,f⟩

theorem moments_of_start (h : Shared) (g : GeometryStatement) (c : ChartsStatement)
    (r : RestrictStatement) (f : HolderStatement) (e : EnvelopeStatement) :
    MomentsStatement := by
  intro P
  obtain ⟨A,hA⟩ := f h g c r P
  obtain ⟨B,hB⟩ := e h g c r f P
  let C := max A B
  refine ⟨C, Along.mono (Along.and (hA C (le_max_left ..)) (hB C (le_max_right ..))) ?_⟩
  exact fun _ v => ⟨v.2,v.1⟩

theorem inputs_of_parts (d : DesignStatement) (s : SupportStatement) (l : LocalStatement)
    (u : StabilityStatement) (o : OrderStatement) (c : CastStatement)
    (y : CenteringStatement) (t : ContinuityStatement) (r : RestrictStatement)
    (f : HolderStatement) (e : EnvelopeStatement) (b : PairThermalStatement)
    (z : TraceProjectionStatement) (m : CombineThermalStatement) : InputsStatement := by
  intro h
  have g := geometry_of_start d s l u
  have a := charts_of_start h g o c y t
  have w := moments_of_start h g a r f e
  exact ⟨h,g,a,w,m h g a w b z⟩

end
end SKSharp.Low
