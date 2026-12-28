module
public import SX.Short.Statements.ShellBounds

open MeasureTheory Set Filter SKUpper
open scoped Classical

namespace SKSharp.Short.Proofs

private theorem cdfBand_ordConnected (D : Trial) (i : ℕ) : (cdfBand D i).OrdConnected :=
  ⟨SKUpper.Geometry.cdfBand_interval D i⟩

private theorem ae_mem_of_map_le {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {ζ : Measure Y} {χ : Measure Z} {f : Z → Y} {A : Set Y}
    (hf : Measurable f) (hle : χ.map f ≤ ζ) (hA : ∀ᵐ q ∂ζ, q ∈ A) :
    ∀ᵐ z ∂χ, f z ∈ A :=
  ae_of_ae_map hf.aemeasurable (hA.filter_mono (ae_mono hle))

private theorem ae_mem_of_le_restrict {D : Trial} {i : ℕ} {ζ : Measure Level}
    (h : ζ ≤ (freeMeasure D).restrict (cdfBand D i)) :
    ∀ᵐ q ∂ζ, q ∈ cdfBand D i := by
  have hs : MeasurableSet (cdfBand D i) := (cdfBand_ordConnected D i).measurableSet
  have hr : ∀ᵐ q ∂((freeMeasure D).restrict (cdfBand D i)), q ∈ cdfBand D i :=
    ae_restrict_mem hs
  exact hr.filter_mono (ae_mono h)

public theorem ShellWindow : SKSharp.Shell.ShellWindowStatement := by
  unfold SKSharp.Shell.ShellWindowStatement
  intro s n x Z inst u hV w hS hB
  have hBand : (cdfBand x.D x.i).OrdConnected := cdfBand_ordConnected x.D x.i
  have hζ : u.ζ ≤ (freeMeasure x.D).restrict (cdfBand x.D x.i) := by
    obtain ⟨b, hC⟩ := hV.caps
    exact hC.sub.trans hB.cover
  have hζAe : ∀ᵐ q ∂u.ζ, q ∈ cdfBand x.D x.i := ae_mem_of_le_restrict hζ
  simp only [SKSharp.ShortRun.Stage] at hS
  obtain ⟨hpb, -⟩ := hS
  have hEnd : ∀ᵐ z ∂u.χ, u.p w.length false z ∈ cdfBand x.D x.i ∧
      u.p w.length true z ∈ cdfBand x.D x.i :=
    (ae_mem_of_map_le (hpb false).1 (hpb false).2 hζAe).and
      (ae_mem_of_map_le (hpb true).1 (hpb true).2 hζAe)
  refine ⟨hBand.measurableSet, ?_⟩
  filter_upwards [hEnd] with z hz
  exact hBand.out hz.1 hz.2

end SKSharp.Short.Proofs
