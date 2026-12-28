module
public import UShortActualTriangle
public import UShortSquarePartition

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

theorem parity_mass_le {X I : Type*} [MeasurableSpace X] [Fintype I]
    (η : Measure X) [IsFiniteMeasure η] {S : I → Set X} (hS : ∀ i, MeasurableSet (S i))
    (b : I → ℕ) (hDisj : ∀ {i j}, b i%2=b j%2 → i≠j → Disjoint (S i) (S j)) :
    (∑ i,η.real (S i)) ≤ 2*η.real univ := by
  classical
  let p (i : I) := b i%2=0
  let A := Finset.univ.filter p
  let B := Finset.univ.filter (fun i => ¬p i)
  have hA : (↑A : Set I).PairwiseDisjoint S := by
    intro i hi j hj hij
    have h₁ : b i%2=0 := (Finset.mem_filter.mp (show i∈A from hi)).2
    have h₂ : b j%2=0 := (Finset.mem_filter.mp (show j∈A from hj)).2
    exact hDisj (h₁.trans h₂.symm) hij
  have hB : (↑B : Set I).PairwiseDisjoint S := by
    intro i hi j hj hij
    have h₁ : b i%2≠0 := (Finset.mem_filter.mp (show i∈B from hi)).2
    have h₂ : b j%2≠0 := (Finset.mem_filter.mp (show j∈B from hj)).2
    exact hDisj (by omega) hij
  have ha := measureReal_biUnion_finset (μ:=η) hA (fun i _ => hS i)
  have hb := measureReal_biUnion_finset (μ:=η) hB (fun i _ => hS i)
  calc
    _ = (∑ i ∈ A,η.real (S i))+(∑ i ∈ B,η.real (S i)) :=
      (Finset.sum_filter_add_sum_filter_not _ p _).symm
    _ ≤ η.real univ+η.real univ := add_le_add (ha.symm.trans_le (measureReal_mono (subset_univ _)))
      (hb.symm.trans_le (measureReal_mono (subset_univ _)))
    _ = _ := by ring

theorem cutListRect_restriction_sum {T : Type*} [MeasurableSpace T]
    (χ : Measure T) {R : ℝ} {t x : T → ℝ} (ht : Measurable t) (hx : Measurable x) (N n : ℕ) :
    (∑ a : Fin N×Fin (2^n),χ.restrict (cutListRect R t x n a.1 a.2)) ≤ χ := by
  apply sum_restrictions_le_of_disjoint χ (fun _ => cutListRect_measurable R ht hx _ _ _)
  intro i j hij
  have h : (i.1.val,i.2.val) ≠ (j.1.val,j.2.val) := fun he =>
    hij (Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he)))
  exact cutListRect_disjoint R t x n h

set_option maxHeartbeats 1250000 in
theorem physical_column_square_ledger (D : Trial) (hD : MomentTrial D)
    {R v B : ℝ} (hR : 0 < R) (hv : 0 < v) (hB : 0 ≤ B) (N n : ℕ)
    (η : Measure Level) [IsFiniteMeasure η] (hη : η ≤ freeMeasure D)
    (hCar : ∀ᵐ q ∂η, q ∈ pinCarrier D v) (hMass : η.real univ ≤ 2*v)
    {w : Level → ℝ} (hw : Measurable w) (hW : ∀ q, |w q| ≤ B) :
    (∑ a : Fin N×Fin (2^n),∫ z,
      (∫ q in (fullFreeRank D) ⁻¹' cutLevelRect R n a.1 a.2,w q*rawPlanted D q z ∂η)^2 ∂physicalLaw D) ≤
      64*B^2/clockMass D.N D.β D.ρ := by
  let S (a : Fin N×Fin (2^n)) := (fullFreeRank D) ⁻¹' cutLevelRect R n a.1 a.2
  let ηa (a : Fin N×Fin (2^n)) := η.restrict (S a)
  have hS (a : Fin N×Fin (2^n)) : MeasurableSet (S a) := (fullFreeRank_measurable D) measurableSet_Ico
  have hPar {i j : Fin N×Fin (2^n)} (hp : i.1.val%2=j.1.val%2) (hNe : i≠j) : Disjoint (S i) (S j) := by
    have hNe' : (i.1.val,i.2.val) ≠ (j.1.val,j.2.val) := fun h =>
      hNe (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
    have h := cutLevelRect_disjoint_same_parity hR i.2.isLt j.2.isLt hp hNe'
    exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp h hx hy
  have hMass' : (∑ a,(ηa a).real univ) ≤ 4*v := by
    simp only [ηa,measureReal_restrict_apply_univ]
    exact (parity_mass_le η hS (fun a => a.1.val) hPar).trans (by linarith only [hMass])
  have hM := Energy.clockMass_pos D hD.2.2.1
  have h := planted_partition_square D hD (Finset.univ : Finset (Fin N×Fin (2^n))) hv hB ηa
    (fun _ _ => Measure.restrict_le_self.trans hη)
    (fun _ _ => hCar.filter_mono (ae_mono Measure.restrict_le_self))
    hMass' (fun _ => w) (fun _ _ => hw) (fun _ _ => hW)
  refine h.trans_eq ?_
  field_simp [hM.ne',hv.ne']
  ring

end
end SKSharp.UpperFlank
