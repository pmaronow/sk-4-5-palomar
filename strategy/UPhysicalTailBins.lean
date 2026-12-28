module
public import UPhysicalShellTails
public import UClippedFamily

@[expose] public section

open Set Filter MeasureTheory QuantitativeFollowup SKUpper
open scoped BigOperators ENNReal Function

namespace SKSharp
noncomputable section

set_option maxHeartbeats 950000

theorem physicalSquareShell_on_range (D : Trial) (hTrial : MomentTrial D) (j : ℕ)
    (η : Measure Level) (hη : η ≤ (freeMeasure D).restrict (cdfBand D j))
    {u G : ℝ} (hu : 0 < u) (hG : 0 ≤ G)
    (hRange : ∀ᵐ q ∂η, expectedSelfOverlap D q ≤ G) :
    let v := bandValue D.s j
    let M := clockMass D.N D.β D.ρ*v
    let m := η.real univ
    let count := 1+2*G/u
    (∫ q, physicalSquareShellAt D u q ∂η) ≤
      256*count/M*Real.log (1+m*u^2*M/(16*count)) := by
  let g := expectedSelfOverlap D
  let M := clockMass D.N D.β D.ρ*bandValue D.s j
  let C := 1+2*G/u
  let m := η.real univ
  let δ := u/2
  have hδ : 0 < δ := half_pos hu
  have hM : 0 < M := by
    have h := D.positiveSize
    have hβ := D.positiveBeta
    have hρ := hTrial.2.2.1
    have hv := Geometry.bandValue_pos D j
    dsimp [M,clockMass,fieldSpeed]
    positivity
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (by positivity)
  let n := ⌊G/δ⌋₊+1
  let Finite := Finset.range n
  let bin (i : ℕ) := g ⁻¹' Ico (i*δ) ((i+1)*δ)
  let mBin (i : ℕ) := (η.restrict (bin i)).real univ
  have hFin : (Finite.card : ℝ) ≤ C := by
    simp only [Finite, Finset.card_range,n,Nat.cast_add,Nat.cast_one]
    have ha := Nat.floor_le (div_nonneg hG hδ.le)
    have hd : G/δ = 2*G/u := by dsimp [δ]; ring
    linarith only [ha,hd]
  have hg : Measurable g :=
    (continuous_vectorMeanOverlap (n := D.N) D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)).measurable
  have hg₀ (q : Level) : 0 ≤ g q :=
    (vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q).1
  have hg₁ (q : Level) : g q ≤ 1 :=
    (vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q).2
  have hBorel (i : ℕ) : MeasurableSet (bin i) := hg measurableSet_Ico
  have hDisjAux (i k : ℕ) (h : i < k) : Disjoint (bin i) (bin k) := by
    apply Set.disjoint_left.2
    intro q hq hq'
    have hi : g q < ((i:ℝ)+1)*δ := hq.2
    have hk : (k:ℝ)*δ ≤ g q := hq'.1
    have hik : (i:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
    exact not_lt_of_ge ((mul_le_mul_of_nonneg_right hik hδ.le).trans hk) hi
  have hDisj : Set.PairwiseDisjoint (↑Finite) bin := by
    intro i _ k _ hik
    exact (lt_or_gt_of_ne hik).elim (hDisjAux i k) (fun h => (hDisjAux k i h).symm)
  have hCover : ∀ᵐ q ∂η, q ∈ ⋃ i ∈ Finite, bin i := by
    filter_upwards [hRange] with q hq
    let i := ⌊g q/δ⌋₊
    have hi : i < n := Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hq hδ.le))
    have hlo := Nat.floor_le (show 0 ≤ g q/δ from div_nonneg (hg₀ q) hδ.le)
    have hhi := Nat.lt_floor_add_one (g q/δ)
    exact mem_iUnion₂.2 ⟨i,Finset.mem_range.2 hi,
      ⟨(le_div_iff₀ hδ).1 hlo, (div_lt_iff₀ hδ).1 hhi⟩⟩
  have hRestrict := Measure.restrict_eq_self_of_ae_mem hCover
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure η := isFiniteMeasure_of_le (freeMeasure D) (hη.trans Measure.restrict_le_self)
  have hIn : Integrable (physicalSquareShellAt D u) η := by
    apply Integrable.of_bound (physicalSquareShellAt_measurable D u).aestronglyMeasurable (8*u^2)
    exact .of_forall fun q => by
      rw [Real.norm_of_nonneg ((physicalSquareShellAt_bounds D u hu.le q).1)]
      exact (physicalSquareShellAt_bounds D u hu.le q).2
  have hEq : (∫ q, physicalSquareShellAt D u q ∂η) =
      ∑ i ∈ Finite, ∫ q, physicalSquareShellAt D u q ∂η.restrict (bin i) := by
    conv_lhs => rw [← hRestrict]
    exact integral_biUnion_finset Finite (fun i _ => hBorel i) hDisj (fun _ _ => hIn.restrict)
  have hMass : ∑ i ∈ Finite, mBin i = m := by
    dsimp [mBin,m]
    simp only [measureReal_def,Measure.restrict_apply_univ]
    rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top η (bin i)),
      ← measure_biUnion_finset hDisj (fun i _ => hBorel i)]
    rw [← Measure.restrict_apply_univ, hRestrict]
  have hPrice (i : ℕ) (hi : i ∈ Finite) :
      (∫ q, physicalSquareShellAt D u q ∂η.restrict (bin i)) ≤
        256/M*Real.log (1+mBin i*u^2*M/16) := by
    by_cases he : η.restrict (bin i) = 0
    · have hZero : mBin i = 0 := by
        change (η.restrict (bin i)).real univ = 0
        rw [he]
        exact measureReal_zero_apply _
      rw [hZero,he]
      simp
    let hν := η.restrict (bin i)
    let _ : NeBot (ae hν) := ae_neBot.2 he
    have hm (a : Level) (ha : a ∈ bin i) : i*δ ≤ g a ∧ g a ≤ ((i:ℝ)+1)*δ :=
      ⟨ha.1,ha.2.le⟩
    have hLo : i*δ ≤ essInf g hν :=
      le_essInf_of_ae_le _ ((ae_restrict_mem (hBorel i)).mono fun q hq => (hm q hq).1)
        (isCoboundedUnder_ge_of_le (ae hν) (fun q => hg₁ q))
    have hHi : essSup g hν ≤ ((i:ℝ)+1)*δ :=
      essSup_le_of_ae_le _ ((ae_restrict_mem (hBorel i)).mono fun q hq => (hm q hq).2)
        (isCoboundedUnder_le_of_le (ae hν) (fun q => hg₀ q))
    have hD : restrictedMeanDiameter D hν ≤ u/2 := by
      unfold restrictedMeanDiameter
      change essSup g hν - essInf g hν ≤ δ
      linarith only [hLo,hHi]
    exact physicalSquareShell_price D hTrial j hν (Measure.restrict_le_self.trans hη) hu hD
  let b := u^2*M/16
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hLog := sum_log_mass_le Finite mBin hb hC hFin (fun _ _ => measureReal_nonneg)
  rw [hMass] at hLog
  dsimp only
  calc
    _ = _ := hEq
    _ ≤ ∑ i ∈ Finite, 256/M*Real.log (1+mBin i*u^2*M/16) :=
      Finset.sum_le_sum hPrice
    _ = 256/M*(∑ i ∈ Finite, Real.log (1+b*mBin i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [b]
      congr 2
      ring
    _ ≤ 256/M*(C*Real.log (1+b*m/C)) :=
      mul_le_mul_of_nonneg_left hLog (by positivity)
    _ = _ := by
      change 256/M*(C*Real.log (1+b*m/C)) = 256*C/M*Real.log (1+m*u^2*M/(16*C))
      have hArg : 1+b*m/C = 1+m*u^2*M/(16*C) := by dsimp [b]; ring
      rw [hArg]
      ring

end
end SKSharp
