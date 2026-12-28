module

public import SKPortable.SignedRectangles

@[expose] public section

open MeasureTheory

theorem SKPortable.W.K_III_signed_diagonal_marginals_61c1495adcd0.main :
    SKPortable.DiagonalVariationMarginalsStatement := by
  intro α _ n ν π hν
  let d : α × α → α × α := SKPortable.earlierDiagonal
  have hd : Measurable d := measurable_snd.prodMk measurable_snd
  have hfst (i : Fin n) :
      ((ν i).map d).variation.map Prod.fst ≤ (ν i).variation.map Prod.snd := by
    calc
      ((ν i).map d).variation.map Prod.fst ≤
          ((ν i).variation.map d).map Prod.fst :=
        Measure.map_mono VectorMeasure.variation_map_le measurable_fst
      _ = (ν i).variation.map Prod.snd := by
        rw [Measure.map_map measurable_fst hd]
        rfl
  have hsnd (i : Fin n) :
      ((ν i).map d).variation.map Prod.snd ≤ (ν i).variation.map Prod.snd := by
    calc
      ((ν i).map d).variation.map Prod.snd ≤
          ((ν i).variation.map d).map Prod.snd :=
        Measure.map_mono VectorMeasure.variation_map_le measurable_snd
      _ = (ν i).variation.map Prod.snd := by
        rw [Measure.map_map measurable_snd hd]
        rfl
  have hmap : (∑ i, (ν i).variation.map Prod.snd) =
      (∑ i, (ν i).variation).map Prod.snd := by
    symm
    exact Measure.map_finset_sum' measurable_snd.aemeasurable
  constructor
  · calc
      (∑ i, ((ν i).map d).variation.map Prod.fst) ≤
          ∑ i, (ν i).variation.map Prod.snd := by
            exact Finset.sum_le_sum fun i _ => hfst i
      _ = (∑ i, (ν i).variation).map Prod.snd := hmap
      _ ≤ π.map Prod.snd := Measure.map_mono hν measurable_snd
  · calc
      (∑ i, ((ν i).map d).variation.map Prod.snd) ≤
          ∑ i, (ν i).variation.map Prod.snd := by
            exact Finset.sum_le_sum fun i _ => hsnd i
      _ = (∑ i, (ν i).variation).map Prod.snd := hmap
      _ ≤ π.map Prod.snd := Measure.map_mono hν measurable_snd
