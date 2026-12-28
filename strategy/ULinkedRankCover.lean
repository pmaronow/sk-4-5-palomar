module
public import URankTwoBands

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 1400000 in
theorem linked_rank_cover {T : Type*} [MeasurableSpace T]
    {D : Trial} {ν ζ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure ζ]
    {χ : Measure T} {x : T → ℝ} {q : T → Level} {w W m top C A v Δ : ℝ}
    (hx : Measurable x) (hq : Measurable q) (hχ : χ.map x ≤ volume)
    (h₀ : ∀ᵐ z ∂χ, x z ∈ Ioo 0 (ζ.real univ))
    (hw : ∀ᵐ z ∂χ, x z+w ∈ Ioo 0 (ζ.real univ))
    (hLinked : ∀ᵐ z ∂χ, cellIndex W (q z) = cellIndex W (rankMark ζ 0 (x z)))
    (hW : 0 < W) (hm : 0 < m) (hv : 0 < v) (hΔ : Δ ≤ v)
    (F : CDFControls D top C Δ) (hCDF : Continuous (fun u : Level => cdf D u))
    (hν : ∀ᵐ u ∂ν, u ∈ closedBand D top A v)
    (hζ : ζ ≤ trimmedMeasure ν W m) (hqζ : χ.map q ≤ ζ) :
    ∃ (M : ℕ) (E : Fin M → Set T), (M:ℝ) ≤ (1+6*C)*(1+v/W) ∧
      (∀ i, MeasurableSet (E i)) ∧ (∀ᵐ z ∂χ, ∃ i, z ∈ E i) ∧
      ∀ i, ∃ s t : TrimCell D ν W m top A v, ∀ z ∈ E i,
        q z ∈ trimmedCore (cellLaw ν W s.index) m ∧
          rankMark ζ w (x z) ∈ trimmedCore (cellLaw ν W t.index) m := by
  let f := rankMark ζ 0 ∘ x
  let g := rankMark ζ w ∘ x
  let can := trimmedCarrier ν W m ∩ closedBand D top A v
  let R (u : ℝ) := (fun z => x z+u) ⁻¹' Ioo 0 (ζ.real univ)
  let key (p : T → Level) := fun z => cellIndex W (p z)
  let S := (R 0 ∩ R w) ∩ ((f ⁻¹' can ∩ g ⁻¹' can) ∩ (q ⁻¹' can ∩ {z | key q z = key f z}))
  have hf : Measurable f := (rankMark_measurable ζ 0).comp hx
  have hg : Measurable g := (rankMark_measurable ζ w).comp hx
  have hkey {p : T → Level} (hp : Measurable p) : Measurable (key p) :=
    (cellIndex_measurable W).comp (measurable_subtype_coe.comp hp)
  have hcan : MeasurableSet can := (trimmedCarrier_measurable _ _ _).inter (closedBand_closed hCDF).measurableSet
  have hR (u : ℝ) : MeasurableSet (R u) := (hx.add_const _) measurableSet_Ioo
  have hS : MeasurableSet S := ((hR 0).inter (hR w)).inter (((hf hcan).inter (hg hcan)).inter
    ((hq hcan).inter (measurableSet_eq_fun (hkey hq) (hkey hf))))
  have hFill : ∀ᵐ u ∂ζ, u ∈ can := ((trimmedMeasure_kept ν W m).filter_mono (ae_mono hζ)).and
    (hν.filter_mono (ae_mono (hζ.trans Measure.restrict_le_self)))
  have hRank₀ : ∀ᵐ z ∂χ, x z+0 ∈ Ioo 0 (ζ.real univ) := by simpa only [add_zero] using h₀
  have hqCan : ∀ᵐ z ∂χ, q z ∈ can := ae_of_ae_map hq.aemeasurable (hFill.filter_mono (ae_mono hqζ))
  have hFull : ∀ᵐ z ∂χ, z ∈ S := (hRank₀.and hw).and
    (((rankMark_list_ae hx hχ hRank₀ hFill).and (rankMark_list_ae hx hχ hw hFill)).and (hqCan.and hLinked))
  have hBound (u : Level) (hu : u ∈ can) : (u:ℝ) ≤ 3*C*v := by
    have hu' := hu.2.1.2
    have hSum : cdf D u+Δ ≤ 3*v := by linarith only [hu',hΔ]
    exact ((F.growth u u.prop).trans (mul_le_mul_of_nonneg_left hSum
      (zero_le_one.trans F.constant))).trans_eq (by ring)
  have hMo (y : T) (hy : y ∈ S) (z : T) (hz : z ∈ S) (hyz : x y ≤ x z) : f y ≤ f z ∧ g y ≤ g z :=
    ⟨rankMark_mono (ζ:=ζ) 0 (le_sub_iff_add_le.mpr hy.1.1.2.le)
      (le_sub_iff_add_le.mpr hz.1.1.2.le) hyz,
    rankMark_mono (ζ:=ζ) w (le_sub_iff_add_le.mpr hy.1.2.2.le)
      (le_sub_iff_add_le.mpr hz.1.2.2.le) hyz⟩
  by_cases hNZ : χ = 0
  · have hPos : 0 ≤ (1+6*C)*(1+v/W) := by positivity [F.constant]
    exact ⟨0,Fin.elim0,by simpa only [Nat.cast_zero] using hPos,fun i => i.elim0,
      by simp [hNZ],fun i => i.elim0⟩
  obtain ⟨M,hM,E,hMeas,hIn,hCover,hPairs⟩ := monotone_pair_cover (x:=x) hW
    (by positivity [F.constant]) hS hf hg
    (fun z hz => ⟨hBound _ hz.2.1.1,hBound _ hz.2.1.2⟩) hMo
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
    obtain ⟨s,hs,_⟩ := trimCell_of_kept hW hm hCDF hν hy'.2.2.1.1
    obtain ⟨t,ht,_⟩ := trimCell_of_kept hW hm hCDF hν hy'.2.1.2.1
    refine ⟨s,t,?_⟩
    intro z hz
    have hz' := hIn i hz
    obtain ⟨he,he'⟩ := hPairs i y hy z hz
    have hLink : cellIndex W (q y) = cellIndex W (q z) := hy'.2.2.2.trans (he.trans hz'.2.2.2.symm)
    rw [hs,ht,hLink,he']
    exact ⟨((mem_trimmedCarrier_iff hW).mp hz'.2.2.1.1).2,
      ((mem_trimmedCarrier_iff hW).mp hz'.2.1.2.1).2⟩
  · have : (ae χ).NeBot := ae_neBot.mpr hNZ
    obtain ⟨y,hy⟩ := hFull.exists
    obtain ⟨s,_,_⟩ := trimCell_of_kept hW hm hCDF hν hy.2.2.1.1
    exact ⟨s,s,fun z hz => (hi ⟨z,hz⟩).elim⟩

end
end SKSharp.UpperFlank
