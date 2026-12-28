module
public import SX.Short.Statements.Readout

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper UpperFlank BudgetScale
open scoped Classical

private theorem gain_lt {h F p q : ℝ} (hh : 0 < h) (hF : 0 < F)
    (H : h ≤ F*(p-q)) : q < p := by
  by_contra hc
  have hc' : p ≤ q := not_lt.mp hc
  nlinarith

private theorem level_lt {p q : Level} (h : (q:ℝ) < (p:ℝ)) : q < p :=
  Subtype.coe_lt_coe.mp h

private theorem support_ae {D : Trial} {η₀ η : Measure Level} {S : Set Level}
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (hres : η₀ ≤ (freeMeasure D).restrict S) (hη : η ≤ η₀) :
    ∀ᵐ q ∂η, q ∈ Ioo (0:Level) 1 ∩ freeSupport D := by
  have hle : η ≤ freeMeasure D := hη.trans (hres.trans Measure.restrict_le_self)
  have hsupp : ∀ᵐ q ∂(freeMeasure D), q ∈ freeSupport D :=
    ae_iff.mpr Measure.measure_compl_support
  have hend : freeMeasure D {q : Level | q = 0 ∨ q = 1} = 0 := by
    refine measure_mono_null ?_
      (measure_union_null (actualFree_atomless clock mass 0) (actualFree_atomless clock mass 1))
    rintro q (rfl | rfl) <;> simp
  have hint : ∀ᵐ q ∂(freeMeasure D), q ∉ {q : Level | q = 0 ∨ q = 1} := by
    rw [ae_iff]
    have hset : {a : Level | ¬ (a ∉ {q : Level | q = 0 ∨ q = 1})} =
        {q : Level | q = 0 ∨ q = 1} := by
      ext a
      simp only [Set.mem_ofPred_eq, not_not]
    rw [hset]
    exact hend
  have hA := hsupp.filter_mono (ae_mono hle)
  have hB := hint.filter_mono (ae_mono hle)
  filter_upwards [hA, hB] with q hq1 hq2
  have hne0 : (q:ℝ) ≠ 0 := fun h => hq2 (Or.inl (Subtype.ext h))
  have hne1 : (q:ℝ) ≠ 1 := fun h => hq2 (Or.inr (Subtype.ext h))
  have hq0 : (0:ℝ) ≤ (q:ℝ) := q.2.1
  have hq1' : (q:ℝ) ≤ 1 := q.2.2
  refine ⟨⟨?_, ?_⟩, hq1⟩
  · apply Subtype.coe_lt_coe.mp
    exact lt_of_le_of_ne hq0 (Ne.symm hne0)
  · apply Subtype.coe_lt_coe.mp
    exact lt_of_le_of_ne hq1' hne1

public theorem ShortPairUse : SKSharp.ShortPairUseStatement := by
  intro inputs tie s n x f π hπ
  obtain ⟨h16, clock, mass, -, -, hres, -, rank⟩ := x.geometry
  have hN : 2 ≤ x.D.N := x.time.1.symm ▸ x.size
  have hNpos : 0 < x.D.N := by omega
  have hr : 0 < x.r := radius_pos hNpos
  have hA0 : 0 < x.A := by linarith
  have hell : 1 ≤ ell x.D.N := ell_ge_one hNpos
  have hd : 1 ≤ x.d := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)
  have hv : 0 < bandValue x.D.s x.i := lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 _) x.high
  have hF : 0 < fineDensity x.A (bandValue x.D.s x.i) := by
    unfold fineDensity
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hA0 _)) (Real.sqrt_pos.2 hv)
  have h0 : ((0:ℕ):ℝ) ≤ (2*(s.Cv+1))*ell x.D.N := by
    rw [Nat.cast_zero]
    exact mul_nonneg (by linarith [s.cv]) (by linarith)
  have R := rank 0 h0
  have hηle : x.η ≤ earlyLongOriginal x.O x.D s.top x.i s.K.far x.U :=
    Measure.restrict_le_self
  have hS0 : ∀ m : ℕ, (0:ℝ) ∈ Icc 0 (upperRankShift x.r x.A m / 2) := fun m =>
    ⟨le_rfl, div_nonneg (upperRankShift_pos hr hA0 m).le (by norm_num)⟩

  have E : ∀ m ≤ x.d, ∀ᵐ z ∂(x.χ π),
      upperShift x.r x.A m ≤
        (varianceMap x.D (rankMark x.η (2*upperRankShift x.r x.A m) (pairRank x.η z)) : ℝ) -
        (varianceMap x.D (rankMark x.η (upperRankShift x.r x.A m) (pairRank x.η z)) : ℝ) ∧
      ∀ σ ∈ Icc 0 (upperRankShift x.r x.A m / 2),
        upperShift x.r x.A m ≤ fineDensity x.A (bandValue x.D.s x.i) *
          ((rankMark x.η (upperRankShift x.r x.A m) (pairRank x.η z) : ℝ) -
            (rankMark x.η σ (pairRank x.η z) : ℝ)) := by
    intro m hm
    have hR := ((R.2 m hm).2 x.η hηle)
    have hAe := ae_of_ae_map hπ.history.rankMeas.aemeasurable
      (hR.filter_mono (ae_mono hπ.history.rankMarginal))
    filter_upwards [hAe] with z hz
    exact ⟨(hz 0 (hS0 m)).2.1, fun σ hσ => (hz σ hσ).1⟩
  have c00f : upperChoiceShift x.r x.A 0 false = upperRankShift x.r x.A 0 := by
    simp [upperChoiceShift]
  have c00t : upperChoiceShift x.r x.A 0 true = 2*upperRankShift x.r x.A 0 := by
    simp [upperChoiceShift]
  have c11f : upperChoiceShift x.r x.A 1 false = upperRankShift x.r x.A 1 := by
    simp [upperChoiceShift]
  have marks : ∀ᵐ z ∂(x.χ π),
      z.1 < shortTieMark x.η x.r x.A z 0 false ∧
        shortTieMark x.η x.r x.A z 0 true < shortTieMark x.η x.r x.A z 1 false := by
    filter_upwards [E 0 (Nat.zero_le _), E 1 hd, hπ.history.latest] with z e0 e1 hz
    unfold shortTieMark
    rw [c00f, c00t, c11f]
    have g0 := e0.2 0 (hS0 0)
    have lt0 := gain_lt (upperShift_pos hr hA0 0) hF g0
    rw [hz] at lt0
    have s2 : 2*upperRankShift x.r x.A 0 ∈ Icc 0 (upperRankShift x.r x.A 1 / 2) :=
      ⟨by linarith [upperRankShift_pos hr hA0 0],
        upperRankShift_next hr.le hA0.le (by norm_num)⟩
    have g1 := e1.2 _ s2
    have lt1 := gain_lt (upperShift_pos hr hA0 1) hF g1
    exact ⟨level_lt lt0, level_lt lt1⟩
  have gaps : ∀ i ≤ 1, ∀ᵐ z ∂(x.χ π),
      upperShift x.r x.A i ≤ shortClockGap x.D x.η (pairRank x.η) x.r x.A i z := by
    intro i hi
    filter_upwards [E i (by omega)] with z hz
    exact hz.1
  have support := support_ae clock mass hres hηle
  have tie' := tie inputs.norm inputs.exp inputs.move x.D f.m f.hm f.size f.ht f.hc mass
    f.T f.ready x.η π x.S (nativeNearHeight x.D) x.r x.A x.d hr h16 hd support
    hπ.actual hπ.history marks gaps
  unfold SKSharp.ShortCase.signedRead
  exact ⟨tie'.2.1, tie'.2.2.1, tie'.2.2.2.1, tie'.2.2.2.2⟩

end SKSharp.Short.Proofs
