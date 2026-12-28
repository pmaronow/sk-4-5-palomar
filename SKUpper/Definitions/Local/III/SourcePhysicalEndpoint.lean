module
public import SKUpper.Definitions.Local.III.Source
public import SKUpper.Native.RowDictionary

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper
open FourPapersCommon QuantitativePaper

def sourcePhysicalSpin (D : Trial) (color : Fin 2) (σ : SourceSpin D) : Configuration D.N :=
  fun i => if h : i.val < D.N-1 then σ ⟨i.val, by omega⟩ else σ (probeSite D color)

def sourcePhysicalSpinsLaw (D : Trial) {l : ℕ} (G : OriginalTree l) (color : Fin 2) :
    Measure (Fin l → Configuration D.N) :=
  let ζ := sourceAxis (fun _ => 0) color 1
  (rawLaw (twoProbeRow D ζ) G.level G.tree).map (fun y i =>
    sourcePhysicalSpin D color (spinAt (E := VectorBrownianSample ((D.N-1)+2)) (G.labels i) y.2))

def physicalSpinsLaw (D : Trial) {l : ℕ} (G : OriginalTree l) : Measure (Fin l → Configuration D.N) :=
  (rawLaw (physicalRow D) G.level G.tree).map (fun y i =>
    spinAt (E := VectorBrownianSample D.N) (G.labels i) y.2)

end SKUpper
