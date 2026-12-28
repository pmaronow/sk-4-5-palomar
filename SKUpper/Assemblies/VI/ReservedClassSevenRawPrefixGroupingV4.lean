module
public import SKUpper.Statements.VI.ReservedClassSevenRawPrefixGroupingV4
public import SKUpper.Assemblies.VI.ReservedClassSevenUniformUnaryV5
public import SKUpper.Assemblies.VI.ReservedClassSevenFreeThermalV4
public import SKUpper.Assemblies.VI.ReservedPairedPieceIntegrableV4
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import all SKUpper.Assemblies.VI.ReservedClassSevenRawPrefixNormV4

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Classical
namespace SKUpper

attribute [local irreducible] reservedThermalShapeSlotCountV4

private theorem rawPrefixRouteFiber_integralV4 (rows : RowKernelStatement)
    {D : Trial} {π : Measure (Level × Level)} [IsFiniteMeasure π]
    {i : ℕ} {C V a : ℝ} (ha : 0 ≤ a) (cover : ReservedReceiverCoverV2 D π i C V a)
    (J : ℕ) (route : ReservedMeetV2) :
    Integrable (reservedRawPrefixRouteFiberV4 cover J route) π ∧
      (∫ z, reservedRawPrefixRouteFiberV4 cover J route z ∂π) =
        reservedRawPrefixRoutePriceV4 cover J route := by
  let F := fun (j : Fin (cover.count true J)) (z : Level × Level) =>
    let P := cover.pieces true J j
    if P.route = route ∧ P.key.freshPart = .prefix then
      ∫ w, reservedPairedPieceIntegrandV3 P.toReservedPairedNativeCoverPieceV3 (z,w)
        ∂Measure.pi (fun _ : Fin P.toReservedPairedNativeCoverPieceV3.key.rankCount => freeRanks D.s)
    else 0
  let _ : IsFiniteMeasure (freeRanks D.s) :=
    ⟨by simp [freeRanks, Real.volume_Ioo]⟩
  have hF (j) : Integrable (F j) π := by
    let P := cover.pieces true J j
    have hInt := reservedPairedPieceIntegrand_integrableV4 rows ha P.toReservedPairedNativeCoverPieceV3
    by_cases hj : P.route = route ∧ P.key.freshPart = .prefix
    · simpa only [F, P, ite_eq_left hj] using hInt.integral_prod_left
    · simp only [F, P, ite_eq_right hj]
      exact integrable_zero _ _ _
  refine ⟨integrable_finsetSum Finset.univ (fun j _ => hF j), ?_⟩
  change (∫ z, ∑ j, F j z ∂π) = _
  rw [integral_finsetSum _ (fun j _ => hF j)]
  apply Finset.sum_congr rfl
  intro j _
  let P := cover.pieces true J j
  change (∫ z, F j z ∂π) = if P.route = route ∧ P.key.freshPart = .prefix then P.term.price else 0
  by_cases hP : P.route = route ∧ P.key.freshPart = .prefix
  · simp only [F, P, ite_eq_left hP]
    rw [← integral_prod _ (reservedPairedPieceIntegrand_integrableV4 rows ha P.toReservedPairedNativeCoverPieceV3)]
    rw [reservedPairedPieceIntegrandV3,
      integral_indicator P.toReservedPairedNativeCoverPieceV3.term.native.occupiedMeasurable]
    unfold ReservedPairedNativePieceV3.price
    change _ = ∫ y, _ ∂(Marked.creationMeasure P.term.native.base D.s P.key.rankCount P.term.native.occupied)
    rw [Marked.creationMeasure, P.term.base_eq]
    rfl
  · simp only [F, P, ite_eq_right hP, integral_zero]

private theorem rawPrefixCell_abs_leV4 (rows : RowKernelStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {A k a : ℝ}
    (operator : ReservedRawPrefixRankOperatorOnV4 D A k) (ha : signedMesh D ≤ a)
    {π : Measure (Level × Level)} {i J : ℕ} {C V : ℝ}
    {cover : ReservedReceiverCoverV2 D π i C V (min a 1)}
    {route : ReservedMeetV2} {z : Level × Level} (cell : ReservedRawPrefixRankCellOnV4 cover J route z) :
    |cell.value| ≤ (Real.sqrt 2 * A * logSize D.N ^ k / Real.sqrt (signedMass D)) *
      reservedRawThermalExteriorEnvelopeV4 D a z * cell.bound := by
  let μ := cell.law.toMeasure
  let N := reservedRawThermalExteriorEnvelopeV4 D a z
  let Z := cell.terminal
  have hNorm : reservedObservationL2V4 μ Z ≤ N := by
    have hp := reservedRawPrefixAnchor_norm_leV4 rows domain ha
      (cover.pieces true J cell.anchorPiece).term cell.anchorOccupied
    rw [cell.anchorExterior] at hp
    exact (Real.sqrt_le_sqrt cell.terminalSquare).trans hp
  let W := cell.projectedTerminal
  have hW : MemLp W 2 μ := by
    unfold W ReservedRawPrefixRankCellOnV4.projectedTerminal
    split
    · exact cell.terminalMemLp
    · exact cell.terminalMemLp.condExp (by norm_num)
  have hMeas : Measurable W := by
    unfold W ReservedRawPrefixRankCellOnV4.projectedTerminal
    split
    · exact cell.terminalMeasurable
    · rename_i d hd
      exact ((stronglyMeasurable_condExp (μ := μ) (f := Z) (m := (d.1 d.2).val)).mono
        (d.1 d.2).property).measurable
  have hContract : reservedObservationL2V4 μ W ≤ reservedObservationL2V4 μ Z := by
    rw [observationL2_eq_lpNormV4 hW.aestronglyMeasurable,
      observationL2_eq_lpNormV4 cell.terminalMemLp.aestronglyMeasurable]
    unfold W ReservedRawPrefixRankCellOnV4.projectedTerminal
    split
    · exact le_rfl
    · exact cell.terminalMemLp.lpNorm_condExp_le_lpNorm (by norm_num)
  have hp := operator cell.model.carrier cell.law cell.sample cell.sampleMeasurable cell.sampleLaw
    cell.band W cell.weight cell.bound hW hMeas cell.weightMeasurable cell.boundNonneg cell.weightBound N
    (hContract.trans hNorm)
  unfold ReservedRawPrefixRankCellOnV4.value
  change |∫ w, cell.weight w *
      (∫ x, W x * centeredSelf D (freeQuantile D w) (cell.sample x) ∂μ)
      ∂(freeRanks D.s).restrict (freeQuantile D ⁻¹' cdfBand D cell.band)| ≤ _
  apply hp.trans_eq
  dsimp only [N]
  ring

private theorem rawPrefixGroupedRoute_abs_leV4 (rows : RowKernelStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {A k a : ℝ} (hA : 0 ≤ A)
    (operator : ReservedRawPrefixRankOperatorOnV4 D A k) (ha : signedMesh D ≤ a)
    {π : Measure (Level × Level)} [IsFiniteMeasure π] {i J : ℕ} {C V : ℝ}
    {cover : ReservedReceiverCoverV2 D π i C V (min a 1)}
    {route : ReservedMeetV2} {B E : ℝ}
    (group : ReservedRawPrefixRouteGroupingOnV4 cover J route B E)
    (hEnvelope : Integrable (reservedRawThermalExteriorEnvelopeV4 D a) π) :
    |reservedRawPrefixRoutePriceV4 cover J route| ≤
      (Real.sqrt 2 * A * logSize D.N ^ k * B / Real.sqrt (signedMass D)) *
        (∫ z, reservedRawThermalExteriorEnvelopeV4 D a z ∂π) + E := by
  let N := reservedRawThermalExteriorEnvelopeV4 D a
  let F := reservedRawPrefixRouteFiberV4 cover J route
  let L := Real.sqrt 2 * A * logSize D.N ^ k / Real.sqrt (signedMass D)
  have hT : 0 ≤ signedMesh D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hL : 0 ≤ L := by
    have hlog : 0 ≤ logSize D.N := by
      unfold logSize
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + D.N by
        exact_mod_cast (show 1 ≤ 2 + D.N by omega))]
    dsimp only [L]
    positivity
  obtain ⟨hFi,hF⟩ := rawPrefixRouteFiber_integralV4 rows (le_min (hT.trans ha) zero_le_one) cover J route
  obtain ⟨err,herr,hErr,hCells⟩ := group
  have hCover : ∀ᵐ z ∂π, |F z| ≤ (L*B)*N z + err z := by
    filter_upwards [hCells] with z hz
    obtain ⟨Ω,ν,cells,hVal,hWeight,weight,exactFiber⟩ := hz
    have hN : 0 ≤ N z := reservedRawThermalExteriorEnvelope_nonnegV4 ha z
    have hconst : 0 ≤ L*N z := mul_nonneg hL hN
    have hpoint (u : Ω.carrier) : |(cells u).value| ≤ (L*N z)*(cells u).bound :=
      rawPrefixCell_abs_leV4 rows domain operator ha (cells u)
    calc
      _ = |(F z - ∫ u, (cells u).value ∂ν) + (∫ u, (cells u).value ∂ν)| := by ring_nf
      _ ≤ |F z - ∫ u, (cells u).value ∂ν| + |∫ u, (cells u).value ∂ν| := abs_add_le _ _
      _ ≤ err z + ∫ u, |(cells u).value| ∂ν :=
        add_le_add exactFiber abs_integral_le_integral_abs
      _ ≤ err z + ∫ u, (L*N z)*(cells u).bound ∂ν :=
        add_le_add le_rfl (integral_mono hVal.abs (hWeight.const_mul _) hpoint)
      _ ≤ _ := by
        rw [integral_const_mul]
        calc
          _ ≤ err z + (L*N z)*B := add_le_add le_rfl (mul_le_mul_of_nonneg_left weight hconst)
          _ = _ := by ring
  rw [← hF]
  change |∫ z, F z ∂π| ≤ _
  calc
    _ ≤ ∫ z, |F z| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ z, (L*B)*N z + err z ∂π :=
      integral_mono_ae hFi.abs ((hEnvelope.const_mul _).add herr) hCover
    _ = (L*B)*(∫ z, N z ∂π) + ∫ z, err z ∂π := by
      rw [integral_add (hEnvelope.const_mul _) herr, integral_const_mul]
    _ ≤ _ := by
      calc
        _ ≤ (L*B)*(∫ z, N z ∂π) + E := add_le_add le_rfl hErr
        _ = _ := by dsimp only [L, N]; ring

private theorem rawPrefix_routes_exhaustV4 {D : Trial} {π : Measure (Level × Level)}
    {a C V : ℝ} {i J : ℕ} (cover : ReservedReceiverCoverV2 D π i C V a) :
    reservedClassSevenLanePriceV3 cover true J .prefix =
      reservedRawPrefixRoutePriceV4 cover J .fixed +
        reservedRawPrefixRoutePriceV4 cover J .fixedJoint +
        reservedRawPrefixRoutePriceV4 cover J .tiny := by
  unfold reservedClassSevenLanePriceV3 reservedRawPrefixRoutePriceV4
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let P := cover.pieces true J j
  change (if P.key.freshPart = .prefix then P.term.price else 0) =
    (if P.route = .fixed ∧ P.key.freshPart = .prefix then P.term.price else 0) +
    (if P.route = .fixedJoint ∧ P.key.freshPart = .prefix then P.term.price else 0) +
    (if P.route = .tiny ∧ P.key.freshPart = .prefix then P.term.price else 0)
  by_cases hp : P.key.freshPart = .prefix
  · by_cases hz : P.term.native.paying.law = 0
    · have hzero : P.term.price = 0 := by unfold ReservedPairedNativePieceV3.price; rw [hz, integral_zero_measure]
      simp [hzero]
    · rcases reservedRawNativeRouteV2 P hz with hf | hf | hf | hf
      · simp [hp,hf]
      · simp [hp,hf]
      · have hTherm : P.key.freshPart = .thermal := by
          rcases P with ⟨key, term, bands, freeOccurrence, route, tiny, selected, parent, receives⟩
          dsimp only at hz hf ⊢
          subst route
          dsimp only at receives
          rw [ite_eq_right hz] at receives
          exact receives.2.1
        exact False.elim ((by decide : OverlapPart.prefix ≠ OverlapPart.thermal) (hp.symm.trans hTherm))
      · simp [hp,hf]
  · simp [hp]

private theorem rawPrefixEnvelopeScaleV4 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    {i : ℕ} {π : Measure (Level × Level)} {a A C G : ℝ}
    (dom : ReservedExteriorDomainV2 D K tag i π C G) (ha : signedMesh D ≤ a)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (trace : ∀ q ∈ freeSupport D, longitudinal D q + physicalThermalSquare D q ≤
      A * logSize D.N^2 / (signedMass D * cdf D q^2)) [IsFiniteMeasure π] :
    Integrable (reservedRawThermalExteriorEnvelopeV4 D a) π ∧
    (∫ z, reservedRawThermalExteriorEnvelopeV4 D a z ∂π) / Real.sqrt (signedMass D) ≤
      (7*C*Real.sqrt A + Real.sqrt C) * logSize D.N * reservedCone D i π a := by
  let M := signedMass D
  let T := signedMesh D
  let v := signedBand D i
  let J := orderedOverflow D π a
  let L := logSize D.N
  let X := a / M
  let Y := T * Real.sqrt (v*J/M)
  have hM : 0 < M := by
    have hρ := dom.2.1
    have hβ := D.positiveBeta
    have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
    unfold M signedMass clockMass fieldSpeed
    positivity
  have hL : 1 ≤ L := by
    unfold L logSize
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + D.N by
      exact_mod_cast (show 1 ≤ 2 + D.N by omega))]
  have hT : 0 ≤ T := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hJ : 0 ≤ J := integral_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _))
  have hv := dom.2.2.1.le
  have hX : 0 ≤ X := div_nonneg (hT.trans ha) hM.le
  have hY : 0 ≤ Y := mul_nonneg hT (Real.sqrt_nonneg _)
  obtain ⟨int, bound⟩ := reservedRawThermalExteriorEnvelope_integral_leV4 dom ha hA hC trace
    (reservedPhysicalThermalSquare_measurableV4 D dom.2.1)
  refine ⟨int, ?_⟩
  calc
    _ ≤ (7*C*Real.sqrt A*L * (a/Real.sqrt M) + T*Real.sqrt (C*v*J)) / Real.sqrt M :=
      div_le_div_of_nonneg_right bound (Real.sqrt_nonneg _)
    _ = 7*C*Real.sqrt A*L*X + Real.sqrt C*Y := by
      have hm : a / Real.sqrt M / Real.sqrt M = X := by
        rw [div_div, ← pow_two, Real.sq_sqrt hM.le]
      have hj : Real.sqrt (C*v*J) / Real.sqrt M = Real.sqrt C * Real.sqrt (v*J/M) := by
        rw [mul_assoc, Real.sqrt_mul hC, Real.sqrt_div (mul_nonneg hv hJ), mul_div_assoc]
      rw [add_div, mul_div_assoc, hm, mul_div_assoc, hj]
      dsimp only [Y]
      ring
    _ ≤ (7*C*Real.sqrt A + Real.sqrt C)*L*(X+Y) := by
      have hcross₁ : 0 ≤ 7*C*Real.sqrt A*L*Y := by positivity
      have hcross₂ : 0 ≤ Real.sqrt C*L*X := by positivity
      have hlast : Real.sqrt C*Y ≤ Real.sqrt C*L*Y := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (Real.sqrt_nonneg C)) hY
        simpa only [mul_one] using h
      nlinarith only [hcross₁, hcross₂, hlast]

theorem reservedClassSevenRawPrefixV3_of_groupingsV4 (thermal : BandThermalTraceLogSquaredStatement)
    (pin : UnaryPinStatement) (fixed : ReservedRawPrefixFixedGroupingV4Statement)
    (joint : ReservedRawPrefixJointGroupingV4Statement) :
    ReservedClassSevenRawPrefixV3Statement := by
  intro β C G V P hβ hC hG hV hP
  obtain ⟨A, hA, trace⟩ := thermal.2 β (zero_lt_one.trans hβ)
  obtain ⟨U, kU, hU, hku, pay⟩ := reservedRawPrefixUniformRankOperatorV4_of_pin pin β hβ
  obtain ⟨F, kF, jF, hF, hkf, hFix⟩ := fixed β C G V P hβ hC hG hV hP
  obtain ⟨Jt, kJ, jJ, hJ, hkj, hJoint⟩ := joint β C G V P hβ hC hG hV hP
  let L₀ := F + Jt
  let K₀ := kF + kJ
  let k := kU + K₀ + 1
  let A₀ := Real.sqrt 2 * U * L₀ * (7*C*Real.sqrt A + Real.sqrt C)
  let tiny := 16 * ((reservedThermalShapeSlotCountV4 : ℝ) * (C * (432 * β^4))) * C * β^2
  let B := 2*A₀ + tiny + 2*L₀ + 1
  have hL₀ : 0 < L₀ := add_pos hF hJ
  have hK₀ : 0 ≤ K₀ := add_nonneg hkf hkj
  have hk : 0 ≤ k := by dsimp only [k]; linarith
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have hTiny : 0 ≤ tiny := by dsimp only [tiny]; positivity
  have hB : 0 < B := by dsimp only [B]; linarith
  refine ⟨B,k,max jF jJ,hB,hk,?_⟩
  intro D K tag i π a C₀ hβD dom ha hC₀ hco cover phase occ unused J hJ₀
  let _ : IsFiniteMeasure π := (phase true J).finite
  let rows := Marked.normalizedRowLawsV3.1
  let domain : sourceTestDomain D K tag := ⟨dom.1.1,dom.1.2.1,dom.1⟩
  let M := signedMass D
  let E := reservedRawThermalExteriorEnvelopeV4 D a
  let l := logSize D.N
  let cone := reservedCone D i π a
  let err := signedPrecisionError D P
  have hρ := dom.2.1
  have hT : 0 ≤ signedMesh D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hM : 0 < M := by
    have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
    have hβ' := D.positiveBeta
    unfold M signedMass clockMass fieldSpeed
    positivity
  have hcone : 0 ≤ cone :=
    add_nonneg (div_nonneg (hT.trans ha) hM.le) (mul_nonneg hT (Real.sqrt_nonneg _))
  have herr : 0 ≤ err := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hl : 1 ≤ l := by
    unfold l logSize
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + D.N by
      exact_mod_cast (show 1 ≤ 2 + D.N by omega))]
  obtain ⟨hInt, hEnv⟩ := rawPrefixEnvelopeScaleV4 dom ha hA.le hC.le (trace D hβD cover.moment).1
  have hPhysical : 0 ≤ ∫ z, E z ∂π := integral_nonneg (reservedRawThermalExteriorEnvelope_nonnegV4 ha)
  have hGrouping {route : ReservedMeetV2} {Af kf : ℝ} (hAf : 0 ≤ Af)
      (hAfl : Af ≤ L₀) (hkfl : kf ≤ K₀)
      (group : ReservedRawPrefixRouteGroupingOnV4 cover J route (Af*l^kf) (Af*err)) :
      |reservedRawPrefixRoutePriceV4 cover J route| ≤ A₀*l^k*cone + L₀*err := by
    have hG := rawPrefixGroupedRoute_abs_leV4 rows domain hU.le (pay D K tag hβD dom.1)
      ha group hInt
    have hScale := Real.rpow_le_rpow_of_exponent_le hl hkfl
    have hB' : Af*l^kf ≤ L₀*l^K₀ := mul_le_mul hAfl hScale (by positivity) hL₀.le
    have hPos : 0 ≤ Real.sqrt 2 * U * l^kU * (L₀*l^K₀) := by positivity
    calc
      _ ≤ Real.sqrt 2 * U * l^kU * (Af*l^kf) / Real.sqrt M * (∫ z, E z ∂π) + Af*err := hG
      _ ≤ Real.sqrt 2 * U * l^kU * (L₀*l^K₀) / Real.sqrt M * (∫ z, E z ∂π) + L₀*err := by
        apply add_le_add _ (mul_le_mul_of_nonneg_right hAfl herr)
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB' (by positivity)) (Real.sqrt_nonneg _))
          hPhysical
      _ = Real.sqrt 2 * U * l^kU * (L₀*l^K₀) * ((∫ z, E z ∂π) / Real.sqrt M) + L₀*err := by ring
      _ ≤ Real.sqrt 2 * U * l^kU * (L₀*l^K₀) * ((7*C*Real.sqrt A + Real.sqrt C)*l*cone) + L₀*err :=
        add_le_add (mul_le_mul_of_nonneg_left hEnv hPos) le_rfl
      _ = _ := by
        have hpow : l^k = l^kU*l^K₀*l := by
          change l^(kU+K₀+1) = _
          rw [Real.rpow_add (zero_lt_one.trans_le hl) (kU+K₀) 1,
            Real.rpow_add (zero_lt_one.trans_le hl) kU K₀, Real.rpow_one]
        rw [hpow]
        dsimp only [A₀]
        ring
  have hfix := hGrouping hF.le (le_add_of_nonneg_right hJ.le) (le_add_of_nonneg_right hkj)
    (hFix D K tag i π a C₀ hβD dom ha hC₀ hco cover phase occ unused J ((le_max_left _ _).trans hJ₀))
  have hjoint := hGrouping hJ.le (le_add_of_nonneg_left hF.le) (le_add_of_nonneg_left hkf)
    (hJoint D K tag i π a C₀ hβD dom ha hC₀ hco cover phase occ unused J ((le_max_right _ _).trans hJ₀))
  have hTinyRoute : |reservedRawPrefixRoutePriceV4 cover J .tiny| ≤ tiny*l^k*cone := by
    unfold reservedRawPrefixRoutePriceV4
    have habs : |∑ j, if (cover.pieces true J j).route = .tiny ∧
        (cover.pieces true J j).key.freshPart = .prefix then (cover.pieces true J j).term.price else 0| ≤
      ∑ j, if (cover.pieces true J j).route = .tiny ∧
        (cover.pieces true J j).key.freshPart = .prefix then |(cover.pieces true J j).term.price| else 0 := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp
    have ht := reservedTinyLane_absCost_leV4 rows Marked.trialVarianceTransportV4 hC.le dom ha cover true .prefix J
    have hc : a/M ≤ cone := le_add_of_nonneg_right (mul_nonneg hT (Real.sqrt_nonneg _))
    have hlk : 1 ≤ l^k := Real.one_le_rpow hl hk
    calc
      _ ≤ _ := habs
      _ ≤ tiny*(a/M) := by simpa only [hβD, tiny, M] using ht
      _ ≤ tiny*cone := mul_le_mul_of_nonneg_left hc hTiny
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hTiny hlk) hcone
  rw [rawPrefix_routes_exhaustV4 cover]
  change |reservedRawPrefixRoutePriceV4 cover J .fixed +
    reservedRawPrefixRoutePriceV4 cover J .fixedJoint + reservedRawPrefixRoutePriceV4 cover J .tiny| ≤
      B*l^k*cone + B*err
  calc
    _ ≤ |reservedRawPrefixRoutePriceV4 cover J .fixed| +
        |reservedRawPrefixRoutePriceV4 cover J .fixedJoint| + |reservedRawPrefixRoutePriceV4 cover J .tiny| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (A₀*l^k*cone + L₀*err) + (A₀*l^k*cone + L₀*err) + tiny*l^k*cone :=
      add_le_add (add_le_add hfix hjoint) hTinyRoute
    _ = (2*A₀+tiny)*l^k*cone + (2*L₀)*err := by ring
    _ ≤ _ := by
      apply add_le_add _ (mul_le_mul_of_nonneg_right (show 2*L₀ ≤ B by dsimp only [B]; linarith) herr)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show 2*A₀+tiny ≤ B by dsimp only [B]; linarith) (by positivity)) hcone

end SKUpper
