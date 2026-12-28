module
public import SKUpper.MarkedAdapters.RoundedRankGeometryV4
public import SKUpper.Marked.GenealogyCharges

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace SKUpper.Route

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def taggedChildEndpointReadout {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (child : Fin (v+1)) (spin : Fin k → ℝ) (read : TreeAddress v → ℝ) : ℝ :=
  (∑ j, if onAncestry T child (T.terminal j) then spin j else 0) -
    ∫ b, if onAncestry T child (choiceAddress D T b).1 then read (choiceAddress D T b) else 0
      ∂addressRankMeasure D T

def taggedChildRecordScore {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (child : Fin (v+1)) (spin : Fin k → ℝ) (read : TreeAddress v → ℝ) : ℝ :=
  (∑ j, if onAncestry T child (T.terminal j) then spin j else 0) -
    (∑ i, if onAncestry T child i then
      ((outgoingCount T i : ℝ) - 1) * cdf D (T.level i) * read (i,T.level i) else 0) -
    ∑ i, if onAncestry T child i then
      ∫ t in Ioo (T.level (T.parent i)) (T.level i), read (i,t) ∂freeMeasure D else 0

theorem taggedChildEndpointReadout_eq_score {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (child : Fin (v+1)) (spin : Fin k → ℝ) (read : TreeAddress v → ℝ)
    (hatom : ∀ i, onAncestry T child i → freeMeasure D {T.level i} = 0)
    (hint : Integrable (fun a : TreeAddress v => if onAncestry T child a.1 then read a else 0)
      (addressMeasure D T)) :
    taggedChildEndpointReadout D T child spin read = taggedChildRecordScore D T child spin read := by
  let F : TreeAddress v → ℝ := fun a => if onAncestry T child a.1 then read a else 0
  let V (i : Fin (v+1)) : Measure (TreeAddress v) :=
    ENNReal.ofReal (vertexCharge D T i) • Measure.dirac (i,T.level i)
  let E (i : Fin (v+1)) : Measure (TreeAddress v) :=
    ((freeMeasure D).restrict (Ioo (T.level (T.parent i)) (T.level i))).map (fun t => (i,t))
  have hmaps : Integrable F ((addressRankMeasure D T).map (choiceAddress D T)) := by
    rw [addressRankMeasure_map]
    exact hint
  have hpart (i : Fin (v+1)) : Integrable F (V i) ∧ Integrable F (E i) := by
    have hsum : Integrable F (∑ i, (V i + E i)) := by
      simpa only [F,V,E,addressMeasure] using hint
    exact integrable_add_measure.mp (integrable_finsetSum_measure.mp hsum i (Finset.mem_univ i))
  have hvertex (i : Fin (v+1)) :
      (∫ a, F a ∂V i) = if onAncestry T child i then
        ((outgoingCount T i : ℝ) - 1) * cdf D (T.level i) * read (i,T.level i) else 0 := by
    dsimp only [V]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (vertexCharge_nonneg D T i),
      integral_dirac, smul_eq_mul]
    by_cases hi : onAncestry T child i
    · have hzero : (freeMeasure D).real {T.level i} = 0 := by
        rw [Measure.real, hatom i hi, ENNReal.toReal_zero]
      simp only [F, hi, ite_true, vertexCharge, hzero, zero_add]
    · simp [F, hi]
  have hedge (i : Fin (v+1)) :
      (∫ a, F a ∂E i) = if onAncestry T child i then
        ∫ t in Ioo (T.level (T.parent i)) (T.level i), read (i,t) ∂freeMeasure D else 0 := by
    have hm : Measurable (fun t : Level => (i,t)) := measurable_const.prodMk measurable_id
    calc
      _ = ∫ t in Ioo (T.level (T.parent i)) (T.level i), F (i,t) ∂freeMeasure D :=
        integral_map hm.aemeasurable (hpart i).2.aestronglyMeasurable
      _ = _ := by
        by_cases hi : onAncestry T child i <;> simp [F, hi]
  have hsplit : (∫ a, F a ∂addressMeasure D T) =
      ∑ i, ((∫ a, F a ∂V i) + ∫ a, F a ∂E i) := by
    change (∫ a, F a ∂(∑ i, (V i + E i))) = _
    rw [integral_finsetSum_measure (fun i _ => (hpart i).1.add_measure (hpart i).2)]
    exact Finset.sum_congr rfl fun i _ => integral_add_measure (hpart i).1 (hpart i).2
  change _ - (∫ b, F (choiceAddress D T b) ∂addressRankMeasure D T) = _
  rw [← integral_map (measurable_choiceAddress D T).aemeasurable hmaps.aestronglyMeasurable,
    addressRankMeasure_map, hsplit]
  simp only [hvertex, hedge, Finset.sum_add_distrib, taggedChildRecordScore]
  ring

def taggedChildCenteredScore {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (child : Fin (v+1)) (spin : Fin k → ℝ) (read : TreeAddress v → ℝ) : ℝ :=
  taggedChildRecordScore D T child spin read -
    cdf D (T.level (T.parent child)) * read (T.parent child,T.level (T.parent child))

theorem taggedChildEndpointReadout_sub_parent_eq_score {v k : ℕ} (D : Trial)
    (T : MarkedSkeleton v k) (child : Fin (v+1)) (spin : Fin k → ℝ) (read : TreeAddress v → ℝ)
    (hatom : ∀ i, onAncestry T child i → freeMeasure D {T.level i} = 0)
    (hint : Integrable (fun a : TreeAddress v => if onAncestry T child a.1 then read a else 0)
      (addressMeasure D T)) :
    taggedChildEndpointReadout D T child spin read -
      cdf D (T.level (T.parent child)) * read (T.parent child,T.level (T.parent child)) =
      taggedChildCenteredScore D T child spin read := by
  unfold taggedChildCenteredScore
  rw [taggedChildEndpointReadout_eq_score D T child spin read hatom hint]

end SKUpper.Route
