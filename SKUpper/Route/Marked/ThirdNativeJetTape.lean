module
public import SKUpper.Route.Marked.ThirdNativeTerminalPath
public import SKUpper.Route.Marked.ThirdNativeSplitOverlay
public import SKUpper.Marked.ComparisonJetMass
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativePaper
open scoped BigOperators Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative
open private SKUpper.incidentHalf_bound from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main

def thirdStepConstant (β : ℝ) := (β^2+1) * (5*2049)

theorem splitJet_tape_bound {D : Trial} (A : SourceChoices D) (cs : List (Fin 2))
    (xs : List (SplitRawTreeTest D)) (W : ℝ) (g : (Fin (rankSlots cs) → ℝ) → ℝ)
    (gm : Measurable g) (gn : ∀ r, 0 ≤ g r) {M : ℝ} (bound : ∀ r, g r ≤ M)
    (count : xs.length + cs.length ≤ 5) (arity : ∀ X ∈ xs, X.arity + 2*cs.length ≤ 16)
    (hEnd : ∀ r a ys, TerminalPath A cs xs r a ys → |(W*a) * endpointFactors ys| ≤ g r) :
    |W * splitSourceJet A 1 true cs xs| ≤ (thirdStepConstant D.β)^cs.length * ∫ r, g r ∂tapeLaw D (rankSlots cs) := by
  induction cs generalizing xs W M with
  | nil =>
    change |W * endpointFactors xs| ≤ (thirdStepConstant D.β)^0 * ∫ r, g r ∂tapeLaw D 0
    rw [pow_zero,one_mul]
    exact (show |W * endpointFactors xs| ≤ g Fin.elim0 by
      simpa only [mul_one] using hEnd Fin.elim0 1 xs (.nil xs)).trans_eq (tape_integral_nil D g).symm
  | cons c cs ih =>
    let n := rankSlots cs
    let μ := tapeLaw D n
    let σ := (overlayRanks D).prod (overlayRanks D)
    let B := thirdStepConstant D.β
    have hB : 0 ≤ B := by dsimp only [B,thirdStepConstant]; positivity
    let read := fun t : (ℝ × ℝ) × (Fin n → ℝ) => g (prependPair t.1 t.2)
    let J (r : ℝ × ℝ) := ∫ s, read (r,s) ∂μ
    have qm : Measurable read := gm.comp (prependPair_measurable n)
    have jm : Measurable J := (qm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
    have jn (r) : 0 ≤ J r := integral_nonneg fun s => gn _
    have jb (r) : J r ≤ μ.real univ * M := (integral_mono
      (bounded_integrable μ (qm.comp measurable_prodMk_left) (fun s => gn _) (fun s => bound _))
      (integrable_const M) (fun s => bound _)).trans_eq (by rw [integral_const,smul_eq_mul])
    let K (r : ℝ × ℝ) := B^cs.length * J r
    have km : Measurable K := measurable_const.mul jm
    have kn (r) : 0 ≤ K r := mul_nonneg (pow_nonneg hB _) (jn r)
    have kb (r) : K r ≤ B^cs.length * (μ.real univ * M) :=
      mul_le_mul_of_nonneg_left (jb r) (pow_nonneg hB _)
    have child (ys) (r : ℝ × ℝ) (a : ℝ) (hu : TerminalStep A c xs r a ys)
        (hl : ys.length + cs.length ≤ 5) (ha : ∀ X ∈ ys, X.arity + 2*cs.length ≤ 16) :
        |(W*a) * splitSourceJet A 1 true cs ys| ≤ K r := by
      apply ih ys (W*a) (fun s => read (r,s)) (qm.comp measurable_prodMk_left)
        (fun s => gn _) (fun s => bound _) hl ha
      intro t b zs hs
      simpa only [mul_assoc] using hEnd (prependPair r t) (a*b) zs (.cons hu hs)
    have hx (X) (hX : X ∈ xs) : X.arity ≤ 16 := by have := arity X hX; omega
    have hWithin (pre : List (SplitRawTreeTest D)) (X) (post : List (SplitRawTreeTest D))
        (hx' : xs = pre++X::post) (u : WithinMove X.history.vertices X.arity)
        (hu : occupiedMove D X.history.skeleton u) :
        |(W*moveCDF D X.history.skeleton u) * splitSourceJet A 1 true cs
          (pre++X.insert (u.apply (A X.arity X.history)) c true ::post)| ≤ K (moveRankPair u) := by
      by_cases hp : moveCDF D X.history.skeleton u = 0
      · simpa only [hp,mul_zero,zero_mul,abs_zero] using kn (moveRankPair u)
      subst xs
      apply child _ _ _ (.within pre X post u hu hp)
      · simpa only [List.length_cons,List.length_append] using (show (pre++X::post).length + cs.length ≤ 5 by
          simp only [List.length_cons] at count; omega)
      · intro Y hY
        have hOld : ∀ T ∈ pre++X::post, T.arity + 2*cs.length ≤ 16 := by
          intro T ht
          have := arity T ht
          simp only [List.length_cons] at this
          omega
        simp only [List.mem_append,List.mem_cons] at hY
        rcases hY with h|rfl|h
        · exact hOld _ (List.mem_append_left _ h)
        · have hcap := arity X (List.mem_append_right _ List.mem_cons_self)
          have ha := (Marked.addressedAppend_arity_bounds (u.apply (A X.arity X.history))).2
          change (u.apply (A X.arity X.history)).arity + 2*cs.length ≤ 16
          simp only [List.length_cons] at hcap
          omega
        · exact hOld _ (List.mem_append_right _ (List.mem_cons_of_mem _ h))
    have hInd (pre : List (SplitRawTreeTest D)) (X) (post : List (SplitRawTreeTest D))
        (hx' : xs = pre++X::post) (w : ℝ) (hw : w ∈ Ioo 0 (1-D.s)) :
        |W * splitSourceJet A 1 true cs (pre++X::splitIndependentRawTest D
          ((A X.arity X.history).independent w) c true ::post)| ≤ K (w,0) := by
      subst xs
      simpa only [mul_one] using child _ _ _ (.independent pre X post w hw)
        (by simp only [List.length_cons,List.length_append] at count ⊢; omega)
        (by
          intro Y hY
          simp only [List.mem_append,List.mem_cons] at hY
          have hcap := arity X (List.mem_append_right _ List.mem_cons_self)
          have cap (T) (ht : T ∈ pre++X::post) := arity T ht
          simp only [List.length_cons] at hcap cap
          rcases hY with h|rfl|rfl|h
          · have := cap _ (List.mem_append_left _ h); omega
          · omega
          · change 2 + 2*cs.length ≤ 16
            omega
          · have := cap _ (List.mem_append_right _ (List.mem_cons_of_mem _ h)); omega)
    have hSum := splitProduct_overlay A c true [] xs (splitSourceJet A 1 true cs) W hx K km kn kb
      (by simpa only [List.nil_append] using hWithin) (by simpa only [List.nil_append] using hInd)
    simp only [List.nil_append] at hSum
    have hN : xs.length ≤ 5 := by omega
    have hi := bounded_integrable (tapeLaw D (n+2)) gm gn bound
    have hprice : (∫ r, K r ∂σ) = B^cs.length * ∫ t, g t ∂tapeLaw D (n+2) := by
      rw [integrate_tape_pair g hi]
      exact integral_const_mul _ _
    rw [hprice] at hSum
    change |W * (incidentVariance D / 2 * splitSourceProduct A c true (splitSourceJet A 1 true cs) xs)| ≤ _
    rw [mul_left_comm,abs_mul]
    refine (mul_le_mul (incidentHalf_bound D D.β rfl) hSum (abs_nonneg _) (by positivity)).trans ?_
    have J0 : 0 ≤ ∫ r, g r ∂tapeLaw D (n+2) := integral_nonneg gn
    have hrest : 0 ≤ 2049 * (B^cs.length * ∫ t, g t ∂tapeLaw D (n+2)) := by positivity
    have hlen : (xs.length:ℝ) ≤ 5 := by exact_mod_cast hN
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen hrest) (by positivity)).trans_eq ?_
    let S := ∫ t, g t ∂tapeLaw D (n+2)
    change (D.β^2+1) * (5 * (2049 * (B^cs.length * S))) = B^(cs.length+1) * S
    rw [pow_succ]
    change _ = (B^cs.length * ((D.β^2+1) * (5*2049))) * S
    ring

end SKUpper.Route.MarkedHeat.ThirdNative
