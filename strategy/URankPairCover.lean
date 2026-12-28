module
public import UTrimmedCells
public import URankTranslate

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

structure TrimCell (D : Trial) (ν : Measure Level) (W m top A v : ℝ) where
  index : ℕ
  a : Level
  b : Level
  support : ∀ᵐ z ∂cellLaw ν W index, z ∈ Icc a b
  length : (b:ℝ)-a ≤ W
  band : BandCell D top A v a b
  mass : 2*m < (cellLaw ν W index).real univ

theorem trimCell_of_kept {D : Trial} {ν : Measure Level} [IsFiniteMeasure ν]
    {W m top A v : ℝ} (hW : 0 < W) (hm : 0 < m)
    (hCDF : Continuous (fun q : Level => cdf D q))
    (hν : ∀ᵐ q ∂ν, q ∈ closedBand D top A v)
    {q : Level} (hq : q ∈ trimmedCarrier ν W m) :
    ∃ s : TrimCell D ν W m top A v, s.index = cellIndex W q ∧
      q ∈ trimmedCore (cellLaw ν W s.index) m := by
  obtain ⟨hM,hQ⟩ := (mem_trimmedCarrier_iff hW).mp hq
  obtain ⟨a,b,hs,hL,hB⟩ := cellLaw_admissible hW hm hCDF hν (cellIndex W q) hM
  exact ⟨⟨cellIndex W q,a,b,hs,hL,hB,hM⟩,rfl,hQ⟩

set_option maxHeartbeats 1600000 in
theorem rank_pair_cover {T : Type*} [MeasurableSpace T]
    {D : Trial} {ν ζ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure ζ]
    {χ : Measure T} {x : T → ℝ} {u w W m top C A v Δ : ℝ}
    (hx : Measurable x) (hχ : χ.map x ≤ volume)
    (hu : ∀ᵐ z ∂χ, x z+u ∈ Ioo 0 (ζ.real univ))
    (hw : ∀ᵐ z ∂χ, x z+w ∈ Ioo 0 (ζ.real univ))
    (hW : 0 < W) (hm : 0 < m) (hv : 0 < v) (hΔ : Δ ≤ v)
    (F : CDFControls D top C Δ) (hCDF : Continuous (fun q : Level => cdf D q))
    (hν : ∀ᵐ q ∂ν, q ∈ closedBand D top A v)
    (hζ : ζ ≤ trimmedMeasure ν W m) :
    ∃ (M : ℕ) (E : Fin M → Set T), (M:ℝ) ≤ (1+6*C)*(1+v/W) ∧
      (∀ i, MeasurableSet (E i)) ∧ (∀ᵐ z ∂χ, ∃ i, z ∈ E i) ∧
      ∀ i, ∃ s t : TrimCell D ν W m top A v, ∀ z ∈ E i,
        rankMark ζ u (x z) ∈ trimmedCore (cellLaw ν W s.index) m ∧
          rankMark ζ w (x z) ∈ trimmedCore (cellLaw ν W t.index) m := by
  let f := rankMark ζ u ∘ x
  let g := rankMark ζ w ∘ x
  let can := trimmedCarrier ν W m ∩ closedBand D top A v
  let R (d : ℝ) := (fun z => x z+d) ⁻¹' Ioo 0 (ζ.real univ)
  let S := (R u ∩ R w) ∩ (f ⁻¹' can ∩ g ⁻¹' can)
  have hf : Measurable f := (rankMark_measurable ζ u).comp hx
  have hg : Measurable g := (rankMark_measurable ζ w).comp hx
  have hcan : MeasurableSet can := (trimmedCarrier_measurable _ _ _).inter (closedBand_closed hCDF).measurableSet
  have hR (d : ℝ) : MeasurableSet (R d) := (hx.add_const _) measurableSet_Ioo
  have hS : MeasurableSet S := ((hR u).inter (hR w)).inter ((hf hcan).inter (hg hcan))
  have hν' : ζ ≤ ν := hζ.trans Measure.restrict_le_self
  have hFill : ∀ᵐ q ∂ζ, q ∈ can :=
    ((trimmedMeasure_kept ν W m).filter_mono (ae_mono hζ)).and (hν.filter_mono (ae_mono hν'))
  have hFull : ∀ᵐ z ∂χ, z ∈ S :=
    (hu.and hw).and ((rankMark_list_ae hx hχ hu hFill).and
      (rankMark_list_ae hx hχ hw hFill))
  have hBound (q : Level) (hq : q ∈ can) : (q:ℝ) ≤ 3*C*v := by
    have hq' := hq.2.1.2
    have hSum : cdf D q+Δ ≤ 3*v := by linarith only [hq',hΔ]
    exact ((F.growth q q.prop).trans (mul_le_mul_of_nonneg_left hSum
      (zero_le_one.trans F.constant))).trans_eq (by ring)
  have hMo (y : T) (hy : y ∈ S) (z : T) (hz : z ∈ S) (hyz : x y ≤ x z) :
      f y ≤ f z ∧ g y ≤ g z :=
    ⟨rankMark_mono (ζ:=ζ) u (le_sub_iff_add_le.mpr hy.1.1.2.le)
      (le_sub_iff_add_le.mpr hz.1.1.2.le) hyz,
    rankMark_mono (ζ:=ζ) w (le_sub_iff_add_le.mpr hy.1.2.2.le)
      (le_sub_iff_add_le.mpr hz.1.2.2.le) hyz⟩
  by_cases hNZ : χ = 0
  · have hg₀ : 0 ≤ (1+6*C)*(1+v/W) := by positivity [F.constant]
    exact ⟨0,Fin.elim0,by simpa only [Nat.cast_zero] using hg₀,fun i => i.elim0,
      by simp [hNZ],fun i => i.elim0⟩
  obtain ⟨M,hM,E,hMeas,hIn,hCover,hPairs⟩ := monotone_pair_cover (x:=x) hW
    (by positivity [F.constant]) hS hf hg
    (fun z hz => ⟨hBound _ hz.2.1,hBound _ hz.2.2⟩) hMo
  have hM' : (M:ℝ) ≤ (1+6*C)*(1+v/W) := by
    refine hM.trans ?_
    have hA : 0 ≤ 6*C := mul_nonneg (by norm_num) (zero_le_one.trans F.constant)
    have hV : 0 ≤ v/W := div_nonneg hv.le hW.le
    calc
      _ = 1+6*C*(v/W) := by ring
      _ ≤ _ := by linarith only [hA,hV]
  refine ⟨M,E,hM',hMeas,hFull.mono (fun _ hz => hCover _ hz),?_⟩
  intro i
  by_cases hi : (E i).Nonempty
  · obtain ⟨y,hy⟩ := hi
    have hy' := hIn i hy
    obtain ⟨s,hs,hs'⟩ := trimCell_of_kept hW hm hCDF hν hy'.2.1.1
    obtain ⟨t,ht,ht'⟩ := trimCell_of_kept hW hm hCDF hν hy'.2.2.1
    refine ⟨s,t,?_⟩
    intro z hz
    have hz' := hIn i hz
    obtain ⟨he,he'⟩ := hPairs i y hy z hz
    rw [hs,ht,he,he']
    exact ⟨((mem_trimmedCarrier_iff hW).mp hz'.2.1.1).2,
      ((mem_trimmedCarrier_iff hW).mp hz'.2.2.1).2⟩
  · have : (ae χ).NeBot := ae_neBot.mpr hNZ
    obtain ⟨y,hy⟩ := hFull.exists
    obtain ⟨s,_,_⟩ := trimCell_of_kept hW hm hCDF hν hy.2.1.1
    exact ⟨s,s,fun z hz => (hi ⟨z,hz⟩).elim⟩

end
end SKSharp.UpperFlank
