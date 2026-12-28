module
public import EnergyThermalWeightedRank

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Path
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 830000
set_option backward.isDefEq.respectTransparency false

def weightedRankErrorConstant (H F T J U R Z Y P A α : ℝ) : ℝ :=
  H*√(F*(2*(T+J)+2*U+Z*(1+R)))*√Y +
    P*(1+R) + 2*α*(2*(864*A))

def weightedRankSlopeConstant (H F Y S α : ℝ) : ℝ :=
  H*√(2*F)*√Y + 2*α*(2*(16*S))

theorem rankPairCost_rates (D : Trial) (n : ℕ) (b : Budget) (hw : 0 < b.w)
    {M L m T₀ J₀ T₁ R Y A S H F T J U Z Y₀ P A₀ S₀ α : ℝ}
    (hM : 0 < M) (hL : 0 ≤ L) (hm : m ∈ Icc (0:ℝ) 1) (hR : 0 ≤ R) (hY : 0 ≤ Y)
    (hT₀ : 0 ≤ T₀) (hJ₀ : 0 ≤ J₀) (hT₁ : 0 ≤ T₁) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hH : jointRemainderFactor (scalarSpeed D) 1 6*√(rankMassBudget L) ≤ H)
    (hF : firstFactor n b.w (b.j+1) ≤ F)
    (hT : T₀ ≤ T/M) (hJ : J₀ ≤ J/M) (hU : T₁ ≤ U/M)
    (hZ : squareOffset n ≤ Z/M) (hY₀ : Y ≤ Y₀/M) (hA₀ : A ≤ A₀/M) (hS₀ : S ≤ S₀/√M)
    (hα : incidentVariance D ∈ Icc 0 α)
    (hP : restorationFactor D.β*SKSharp.Heat.Sites.weightPrice n D.β b.w (b.j+1) ≤ P/M) :
    rankPairError D n b L m T₀ J₀ T₁ R Y A ≤ weightedRankErrorConstant H F T J U R Z Y₀ P A₀ α/M ∧
    rankPairSlope D n b L m Y S ≤ weightedRankSlopeConstant H F Y₀ S₀ α/√M := by
  let c := firstFactor n b.w (b.j+1)
  have hc : 0 ≤ c := firstFactor_nonneg hw _
  have hF₀ : 0 ≤ F := hc.trans hF
  have hY' : 0 ≤ Y₀ := by simpa only [zero_mul] using (le_div_iff₀ hM).mp (hY.trans hY₀)
  have hZ' : 0 ≤ Z/M := (by unfold squareOffset; positivity : 0 ≤ squareOffset n).trans hZ
  have hα' : 0 ≤ α := hα.1.trans hα.2
  have hG₀ : 0 ≤ jointRemainderFactor (scalarSpeed D) 1 6 := by
    unfold jointRemainderFactor SKRow.Schedule.partitionLoss
    positivity
  have hB : 0 ≤ rankMassBudget L := by unfold rankMassBudget; positivity
  have hH₀ : 0 ≤ H := (mul_nonneg hG₀ (Real.sqrt_nonneg _)).trans hH
  have hRoot (x X : ℝ) (hx : x ≤ X) :
      rankRoot D 6 L x Y ≤ H*√X*√(Y₀/M) := by
    unfold rankRoot
    rw [Real.sqrt_mul hB]
    calc
      _ = (jointRemainderFactor (scalarSpeed D) 1 6*√(rankMassBudget L))*√x*√Y := by ring
      _ ≤ _ := by gcongr
  have hm₀ := hm.1
  have hData : c*(2*(T₀+J₀)+2*(T₁+0)+squareOffset n*(m+R)) ≤
      F*(2*(T+J)+2*U+Z*(1+R))/M := by
    have hs : squareOffset n*(m+R) ≤ (Z/M)*(1+R) :=
      mul_le_mul hZ (add_le_add hm.2 le_rfl) (add_nonneg hm.1 hR) hZ'
    have hSum := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hT hJ) (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (by simpa only [add_zero] using hU) (by norm_num : (0:ℝ) ≤ 2))) hs
    have h₀ : 0 ≤ 2*(T₀+J₀)+2*T₁+squareOffset n*(m+R) := by unfold squareOffset; positivity
    simpa only [add_zero] using (mul_le_mul hF hSum h₀ hF₀).trans_eq
      (show F*(2*(T/M+J/M)+2*(U/M)+Z/M*(1+R))=F*(2*(T+J)+2*U+Z*(1+R))/M by ring)
  have hD : 0 ≤ F*(2*(T+J)+2*U+Z*(1+R)) := by
    have h₀ : 0 ≤ c*(2*(T₀+J₀)+2*(T₁+0)+squareOffset n*(m+R)) := by unfold squareOffset; positivity
    exact by simpa only [zero_mul] using (le_div_iff₀ hM).mp (h₀.trans hData)
  have hRestore : restorationFactor D.β*(SKSharp.Heat.Sites.weightPrice n D.β b.w (b.j+1)*(m+R)) ≤ (P*(1+R))/M := by
    have hP₀ : 0 ≤ P/M := (by
      unfold restorationFactor SKSharp.Heat.Sites.weightPrice powerLoss siteStep spinPrice
      positivity : 0 ≤ restorationFactor D.β*SKSharp.Heat.Sites.weightPrice n D.β b.w (b.j+1)).trans hP
    calc
      _ = (restorationFactor D.β*SKSharp.Heat.Sites.weightPrice n D.β b.w (b.j+1))*(m+R) := by ring
      _ ≤ (P/M)*(1+R) := mul_le_mul hP (add_le_add hm.2 le_rfl) (add_nonneg hm.1 hR) hP₀
      _ = _ := by ring
  have hDet : 2*incidentVariance D*(2*(864*A+16*0)) ≤ 2*α*(2*(864*A₀))/M := by
    calc
      _ = 3456*(incidentVariance D*A) := by ring
      _ ≤ 3456*(α*(A₀/M)) := mul_le_mul_of_nonneg_left (mul_le_mul hα.2 hA₀ hA hα') (by norm_num)
      _ = _ := by ring
  have hStem : 2*incidentVariance D*(2*(16*S*√m)) ≤ 2*α*(2*(16*S₀))/√M := by
    have hSm : S*√m ≤ S₀/√M :=
      (mul_le_of_le_one_right hS ((Real.sqrt_le_sqrt hm.2).trans_eq Real.sqrt_one)).trans hS₀
    calc
      _ = 64*(incidentVariance D*(S*√m)) := by ring
      _ ≤ 64*(α*(S₀/√M)) := mul_le_mul_of_nonneg_left (mul_le_mul hα.2 hSm (by positivity) hα') (by norm_num)
      _ = _ := by ring
  constructor
  · unfold rankPairError rankSixError
    have hB := hRoot _ _ hData
    rw [Real.sqrt_div hD,Real.sqrt_div hY'] at hB
    refine (add_le_add (add_le_add hB hRestore) hDet).trans_eq ?_
    unfold weightedRankErrorConstant
    let D₀ := √(F*(2*(T+J)+2*U+Z*(1+R)))
    change H*(D₀/√M)*(√Y₀/√M)+P*(1+R)/M+2*α*(2*(864*A₀))/M = _
    rw [show H*(D₀/√M)*(√Y₀/√M) = H*D₀*√Y₀/(√M)^2 by ring,Real.sq_sqrt hM.le]
    unfold D₀
    ring
  · unfold rankPairSlope
    have hb : 2*c ≤ 2*F := by linarith only [hF]
    have hB := hRoot _ _ hb
    rw [Real.sqrt_div hY'] at hB
    exact (add_le_add hB hStem).trans_eq (by unfold weightedRankSlopeConstant; ring)

end
end SKSharp.Energy
