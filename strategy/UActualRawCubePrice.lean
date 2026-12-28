module
public import URawSourceTerminalCube
public import URawSourcePairRanks
public import URawCubeEnvelope
public import UActualPairCube

@[expose] public section

open Set MeasureTheory Filter SKUpper SKUpper.Route QuantitativeFollowup
open scoped BigOperators Classical ENNReal

namespace SKSharp.RawTape
noncomputable section

open MarkedHeat.ThirdNative

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem actualRawTerminalCube_price {D : Trial} (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) (heat : ActualSourceAxisDerivativeOn D)
    (A : SourceChoices D) (ζ : SourceParameters) {p q : Level}
    (hp : p ∈ freeSupport D) (hq : q ∈ freeSupport D)
    {n : ℕ} (r : Fin n → ℝ) (hg : GoodTape D r) (es : List (DecoratedTest D))
    (ht : totalPairs es = 3) (hArs : ∀ X ∈ es, X.raw.arity ≤ 16)
    (hOrigin : ∀ (X : DecoratedTest D), X ∈ es → ∀ ab ∈ X.pairs,
      let z := pairMeet X.raw.history.original ab
      z=p ∨ z=q ∨ TapeDrawAt D r Finset.univ z) :
    |sourceJet A ζ [] (es.map DecoratedTest.raw)| ≤ totalCoefficient es *
      (4*Real.exp (2114*D.β^2)) * cubeTapeEnvelope D (pairCubePrice D) p q r := by
  let V := pairCubePrice D
  let C := 4*Real.exp (2114*D.β^2)
  let E : (Fin n → ℝ) → ℝ := cubeTapeEnvelope D V p q
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hV (z : Level) : 0 ≤ V z := (pairCubePrice_bounds D hN z).1
  have hPaid (w : ℝ) : 0 ≤ paidRead D V w := indicator_nonneg (fun _ _ => hV _) _
  have hf (X : DecoratedTest D) (hX : X ∈ es) (ab : Fin X.raw.arity × Fin X.raw.arity)
      (hab : ab ∈ X.pairs) :
      originalTestValue D ζ X.raw.history.original (fun σ => |pairDefect X.raw ab σ|^3) ≤ C*E r := by
    let z := pairMeet X.raw.history.original ab
    have hinj := X.distinct ab hab
    have origin := hOrigin X hX ab hab
    change z=p ∨ z=q ∨ TapeDrawAt D r Finset.univ z at origin
    have hO : z ∈ freeSupport D ∧ V z ≤ E r := by
      rcases origin with rfl | rfl | ⟨i,_,hi,hz⟩
      · have hSum : 0 ≤ ∑ j, paidRead D V (r j) := Finset.sum_nonneg fun j _ => hPaid (r j)
        exact ⟨hp,by unfold E cubeTapeEnvelope; linarith only [hV q,hSum]⟩
      · have hSum : 0 ≤ ∑ j, paidRead D V (r j) := Finset.sum_nonneg fun j _ => hPaid (r j)
        exact ⟨hq,by unfold E cubeTapeEnvelope; linarith only [hV p,hSum]⟩
      · have he : V z = paidRead D V (r i) := by
          have hI : r i ∈ paidRanks D := hi
          rw [paidRead,indicator_of_mem hI,hz]
        have hs := Finset.single_le_sum (fun j _ => hPaid (r j)) (Finset.mem_univ i)
        refine ⟨hz ▸ (hg i hi).1,?_⟩
        unfold E cubeTapeEnvelope
        linarith only [he,hs,hV p,hV q]
    have hp' := actualRawPairCube D hN clock heat X.arity_pos X.raw.history ζ ab.1 ab.2 hinj hO.1
    have hk : (X.raw.arity:ℝ) ≤ 16 := by exact_mod_cast hArs X hX
    have hk₀ : 0 ≤ (X.raw.arity:ℝ) := Nat.cast_nonneg _
    have hk₂ := pow_le_pow_left₀ hk₀ hk 2
    have hCoe : 2*(D.β^2*(4*(X.raw.arity:ℝ)^2+2*X.raw.arity+1)) ≤ 2114*D.β^2 := by
      have h := mul_le_mul_of_nonneg_left (show 4*(X.raw.arity:ℝ)^2+2*X.raw.arity+1 ≤ 1057 by
        nlinarith only [hk,hk₂]) (sq_nonneg D.β)
      linarith only [h]
    exact hp'.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hCoe) (by norm_num)) hO.2 (hV z) hC)
  exact (terminalCube_bound clock A ζ es ht hf).trans_eq (by dsimp [E,C,V]; ring)

theorem actualRawCubeJet_price {D : Trial} (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D)
    (heat : ActualSourceAxisDerivativeOn D) (A : SourceChoices D) (geo : RealizedSourceChoices D A)
    (htop : freeMeasure D {1} = 0) (ζ : SourceParameters) {p q : Level}
    (hp : p ∈ freeSupport D) (hq : q ∈ freeSupport D)
    (cs : List (Fin 2)) (ds : List (DecoratedTest D))
    (hcount : ds.length+cs.length ≤ 5) (hTotal : totalPairs ds+cs.length = 3)
    (hArity : ∀ X ∈ ds, X.raw.arity+2*cs.length ≤ 16)
    (hStart : ∀ (r : Fin (rankSlots cs) → ℝ) Y, Y ∈ ds.map DecoratedTest.raw →
      PairRankState D p q r ∅ Y.history) :
    let V := pairCubePrice D
    let C := 4*Real.exp (2114*D.β^2)
    |sourceJet A ζ cs (ds.map DecoratedTest.raw)| ≤
      rawStepConstant D.β ^ cs.length * (totalCoefficient ds*C) * (2:ℝ)^(rankSlots cs) *
        (V p + V q + (rankSlots cs:ℝ) * ∫ z, V z ∂freeMeasure D) := by
  let V := pairCubePrice D
  let n := rankSlots cs
  let B := totalCoefficient ds
  let C := 4*Real.exp (2114*D.β^2)
  let E : (Fin n → ℝ) → ℝ := cubeTapeEnvelope D V p q
  let G (r : Fin n → ℝ) := if GoodTape D r then B*C*E r else B*8
  have hB : 0 ≤ B := totalCoefficient_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hV (z : Level) : 0 ≤ V z := (pairCubePrice_bounds D hN z).1
  have hPaid (w : ℝ) : 0 ≤ paidRead D V w := indicator_nonneg (fun _ _ => hV _) _
  have hPaid' (w : ℝ) : paidRead D V w ≤ 9 := by
    classical
    by_cases hw : w ∈ paidRanks D
    · simpa only [paidRead,indicator_of_mem hw] using (pairCubePrice_bounds D hN (freeQuantile D w)).2
    · simp [paidRead,indicator_of_notMem hw]
  have hE (r : Fin n → ℝ) : 0 ≤ E r := add_nonneg (add_nonneg (hV p) (hV q))
    (Finset.sum_nonneg fun i _ => hPaid (r i))
  have hE' (r : Fin n → ℝ) : E r ≤ 18+n*9 := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hPaid' (r i)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    unfold E cubeTapeEnvelope
    linarith only [h,(pairCubePrice_bounds D hN p).2,(pairCubePrice_bounds D hN q).2]
  have hM : Measurable G := by
    change Measurable ({r : Fin n → ℝ | GoodTape D r}.piecewise (fun r => B*C*E r) (fun _ => B*8))
    exact (measurable_const.mul (cubeTapeEnvelope_measurable D (pairCubePrice_measurable D) p q n)).piecewise
      (measurableSet_goodTape D n) measurable_const
  have hG (r : Fin n → ℝ) : 0 ≤ G r := by
    unfold G
    split_ifs
    · exact mul_nonneg (mul_nonneg hB hC) (hE r)
    · positivity
  have hG' (r : Fin n → ℝ) : G r ≤ max (B*C*(18+n*9)) (B*8) := by
    unfold G
    split_ifs
    · exact (mul_le_mul_of_nonneg_left (hE' r) (mul_nonneg hB hC)).trans (le_max_left _ _)
    · exact le_max_right _ _
  have hEnd (r : Fin n → ℝ) (a : ℝ) (ys : List (RawTreeTest D))
      (path : RawTerminalPath A cs (ds.map DecoratedTest.raw) r a ys) :
      |(1*a)*sourceJet A ζ [] ys| ≤ G r := by
    obtain ⟨es,hys,hcount',hRate⟩ := decorate_path path ds rfl
    have ht : totalPairs es = 3 := hcount'.trans hTotal
    rw [one_mul,abs_mul,abs_of_nonneg path.unit.1,← hys]
    apply (mul_le_of_le_one_left (abs_nonneg _) path.unit.2).trans
    by_cases hg : GoodTape D r
    · rw [show G r = B*C*E r from ite_eq_left hg]
      have hState := path.rankState geo (fun i hi => (hg i hi).2) (hStart r)
      have hArs := path.arity_bound (by
        intro X hx
        obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hx
        exact hArity Y hY)
      have price := actualRawTerminalCube_price hN clock heat A ζ hp hq r hg es ht
        (fun X hX => hArs _ (hys ▸ List.mem_map.mpr ⟨X,hX,rfl⟩))
        (fun X hX ab hab => (hState _ (hys ▸ List.mem_map.mpr ⟨X,hX,rfl⟩)).pair (X.distinct ab hab))
      rw [hRate] at price
      exact price
    · rw [show G r = B*8 from ite_eq_right hg]
      have price := terminalCube_bound clock A ζ es ht (fun X _ ab _ =>
        actualRawPairCube_uniform D hN clock X.raw.history ζ ab.1 ab.2)
      simpa only [hRate] using price
  have hPay := rawJet_tape_bound A ζ cs (ds.map DecoratedTest.raw) 1 G hM hG hG'
    (by simpa only [List.length_map] using hcount)
    (by intro X hx; obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hx; exact hArity Y hY) hEnd
  have hEq : G =ᵐ[tapeLaw D n] fun r => B*C*E r :=
    (ae_goodTape D htop n).mono fun r hr => ite_eq_left hr
  simp only [one_mul] at hPay
  rw [integral_congr_ae hEq,integral_const_mul] at hPay
  have hI : Integrable V (freeMeasure D) := by
    let _ := freeMeasure_finite_reserve D
    exact bounded_integrable _ (pairCubePrice_measurable D) hV (fun q => (pairCubePrice_bounds D hN q).2)
  refine hPay.trans ?_
  have hr := cubeTapeEnvelope_integral_le D V hV hI p q n
  have hMul := mul_le_mul_of_nonneg_left hr (show 0 ≤ (rawStepConstant D.β)^cs.length*(B*C) by
    have hS : 0 ≤ rawStepConstant D.β := by unfold rawStepConstant; positivity
    positivity)
  exact le_trans (le_of_eq (by ring)) (hMul.trans_eq (by ring))

end
end SKSharp.RawTape
