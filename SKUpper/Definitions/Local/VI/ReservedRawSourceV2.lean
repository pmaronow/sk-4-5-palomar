module
public import SKUpper.Definitions.Local.VI.ReservedSourcesV2
public import SKUpper.Marked.RawSourceBinding

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

theorem reservedAugmentedRawPrefix_reads {Ω W X B : Type} [MeasurableSpace Ω]
    [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace B]
    (Q : Measure Ω) (g : Ω → W) (path : Level → Ω → X)
    (n : ℕ) (time : Fin n → Level) (reveal : Fin n → Ω → B) (q : Level) :
    let past := revealedRawPrefix g path n time reveal
    let entry := augmentedPast Q past q
    Measurable[entry] g ∧
    (∀ r ≤ q, Measurable[entry] (path r)) ∧
    (∀ i, time i ≤ q → Measurable[entry] (reveal i)) := by
  let past := revealedRawPrefix g path n time reveal
  have hmono : Monotone past := by
    intro a b hab
    unfold past revealedRawPrefix
    apply sup_le_sup
    · apply sup_le_sup le_rfl
      exact iSup_le fun r => le_iSup_of_le
        (⟨r.1, r.2.trans hab⟩ : {r : Level // r ≤ b}) le_rfl
    · exact iSup_le fun i => le_iSup_of_le
        (⟨i.1, i.2.trans hab⟩ : {i : Fin n // time i ≤ b}) le_rfl
  have hle : past q ≤ augmentedPast Q past q := by
    unfold augmentedPast
    split
    · exact le_sup_left
    · exact le_iInf fun r => le_sup_of_le_left (hmono r.2.le)
  have hg : Measurable[past q] g :=
    Measurable.of_comap_le (le_sup_of_le_left le_sup_left)
  have hp (r : Level) (hr : r ≤ q) : Measurable[past q] (path r) :=
    Measurable.of_comap_le (le_sup_of_le_left (le_sup_of_le_right
      (le_iSup (fun x : {r : Level // r ≤ q} =>
        MeasurableSpace.comap (path x.1) inferInstance) ⟨r,hr⟩)))
  have hs (i : Fin n) (hi : time i ≤ q) : Measurable[past q] (reveal i) :=
    Measurable.of_comap_le (le_sup_of_le_right
      (le_iSup (fun x : {i : Fin n // time i ≤ q} =>
        MeasurableSpace.comap (reveal x.1) inferInstance) ⟨i,hi⟩))
  exact ⟨hg.mono hle le_rfl, fun r hr => (hp r hr).mono hle le_rfl,
    fun i hi => (hs i hi).mono hle le_rfl⟩

structure ReservedRawSourceV2 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} {key : ReservedSourceKeyV2}
    (P : ReservedNativePieceV2 D π a rawError key PUnit) (B : Type) [MeasurableSpace B] where
  observe : (y : key.Labels) → RepresentativeNativeSample D.N (P.native.rawTree y) → B
  observeMeasurable : ∀ y ∈ P.native.occupied, Measurable (observe y)
  measurableLaw : Measurable (Marked.rawSourceObservationLaw P.native observe)

namespace ReservedRawSourceV2

variable {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
  {rawError : Bool} {key : ReservedSourceKeyV2}
  {P : ReservedNativePieceV2 D π a rawError key PUnit} {B : Type} [MeasurableSpace B]
  (S : ReservedRawSourceV2 P B)

def native : Marked.RawNativeSourcePiece D (Level × Level) B 4 D.N key.rankCount P.arity 3
    (physicalRow D) :=
  ⟨P.native, S.observe, S.observeMeasurable, S.measurableLaw⟩

theorem testProduct_integral {y : key.Labels} (hy : y ∈ P.native.occupied) :
    (∫ x, x.2.1 * x.2.2 ∂S.native.paying.testLaw y) =
      ∫ x, x.2.1 * x.2.2 ∂P.native.paying.testLaw y := by
  change _ = ∫ x, x.2.1 * x.2.2 ∂S.native.finite.paying.testLaw y
  rw [← S.native.finite_test_projection hy]
  have hproj : Measurable (fun x : B × ℝ × ℝ => (PUnit.unit, x.2)) :=
    measurable_const.prodMk measurable_snd
  have htest : Measurable (fun x : PUnit × ℝ × ℝ => x.2.1 * x.2.2) :=
    measurable_snd.fst.mul measurable_snd.snd
  exact (integral_map hproj.aemeasurable htest.aestronglyMeasurable).symm

theorem price_eq :
    (∫ y, S.native.paying.coefficient y *
      (∫ x, x.2.1 * x.2.2 ∂S.native.paying.testLaw y) ∂S.native.paying.law) = P.price := by
  change (∫ y, P.native.paying.coefficient y *
      (∫ x, x.2.1 * x.2.2 ∂S.native.paying.testLaw y) ∂P.native.paying.law) = _
  unfold ReservedNativePieceV2.price
  apply integral_congr_ae
  have hocc : ∀ᵐ y ∂P.native.paying.law, y ∈ P.native.occupied :=
    ae_restrict_mem P.native.occupiedMeasurable
  filter_upwards [hocc] with y hy
  rw [S.testProduct_integral hy]

end ReservedRawSourceV2

end SKUpper
