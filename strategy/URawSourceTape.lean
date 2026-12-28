module
public import SKUpper.Route.Marked.ThirdNativeRankTape
public import SKUpper.Route.Marked.ThirdNativeMoveOverlay
public import SKUpper.Assemblies.VI.ReservedPairedRankPayoffV4
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory Filter FourPapersCommon QuantitativePaper SKUpper SKUpper.Route
open scoped BigOperators Classical

namespace SKSharp.RawTape
noncomputable section

open MarkedHeat.ThirdNative
open private SKUpper.incidentHalf_bound from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

inductive RawTerminalStep {D : Trial} (A : SourceChoices D) (c : Fin 2) :
    List (RawTreeTest D) → ℝ × ℝ → ℝ → List (RawTreeTest D) → Prop
  | within (pre : List (RawTreeTest D)) (X : RawTreeTest D) (post : List (RawTreeTest D))
      (u : WithinMove X.history.vertices X.arity) (occupied : occupiedMove D X.history.skeleton u)
      (charged : moveCDF D X.history.skeleton u ≠ 0) :
      RawTerminalStep A c (pre ++ X::post) (moveRankPair u) (moveCDF D X.history.skeleton u)
        (pre ++ X.insert (u.apply (A X.arity X.history)) (sourcePairTest D c (sourceDefect D)) ::post)
  | independent (pre : List (RawTreeTest D)) (X : RawTreeTest D) (post : List (RawTreeTest D))
      (w : ℝ) (active : w ∈ Ioo 0 (1-D.s)) :
      RawTerminalStep A c (pre ++ X::post) (w,0) 1
        (pre ++ X::rawIndependentTest D ((A X.arity X.history).independent w) (sourcePairTest D c (sourceDefect D)) ::post)

inductive RawTerminalPath {D : Trial} (A : SourceChoices D) :
    (cs : List (Fin 2)) → List (RawTreeTest D) → (Fin (rankSlots cs) → ℝ) →
      ℝ → List (RawTreeTest D) → Prop
  | nil (xs : List (RawTreeTest D)) : RawTerminalPath A [] xs Fin.elim0 1 xs
  | cons {c : Fin 2} {cs : List (Fin 2)} {xs ys zs : List (RawTreeTest D)}
      {r : ℝ × ℝ} {s : Fin (rankSlots cs) → ℝ} {u v : ℝ}
      (first : RawTerminalStep A c xs r u ys) (next : RawTerminalPath A cs ys s v zs) :
      RawTerminalPath A (c::cs) xs (prependPair r s) (u*v) zs

private theorem rawEvaluation_eq_connected_add_independent {D : Trial} (X : RawTreeTest D)
    (C : AddressedSource D X.history) (c : Fin 2)
    (receive : List (RawTreeTest D) → ℝ) :
    sourceEvaluationFor X C (sourcePairTest D c (sourceDefect D)) receive =
      withinMoveIntegral (D := D) X.history (fun v =>
        receive [X.insert (v.apply C) (sourcePairTest D c (sourceDefect D))]) +
      D.s * ∫ w, receive [X,rawIndependentTest D (C.independent w)
        (sourcePairTest D c (sourceDefect D))] ∂freeRanks D.s := by
  simp only [sourceEvaluationFor, withinMoveIntegral, WithinMove.apply,
    rankedSourceEvaluation, integral_zero, mul_zero, add_zero]

theorem bounded_integrable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {g : Ω → ℝ} (gm : Measurable g) (gn : ∀ w, 0 ≤ g w) {M : ℝ} (bound : ∀ w, g w ≤ M) :
    Integrable g μ := Integrable.of_bound gm.aestronglyMeasurable M
      (.of_forall fun x => by rw [Real.norm_of_nonneg (gn _)]; exact bound _)

theorem independent_integral_overlay (D : Trial) (F : ℝ → ℝ) (g : ℝ × ℝ → ℝ)
    (gm : Measurable g) (gn : ∀ w, 0 ≤ g w) {M : ℝ} (bound : ∀ w, g w ≤ M)
    (bd : ∀ w ∈ Ioo 0 (1-D.s), |F w| ≤ g (w,0)) :
    |∫ w, F w ∂freeRanks D.s| ≤ ∫ w, g w ∂(overlayRanks D).prod (overlayRanks D) := by
  let μ := overlayRanks D
  let ν := freeRanks D.s
  let _ := Marked.freeRanks_finite D
  have hi := bounded_integrable (μ.prod μ) gm gn bound
  rw [integral_prod _ hi]
  have sectionI (r : ℝ) : Integrable (fun s => g (r,s)) ν := bounded_integrable ν (gm.comp measurable_prodMk_left)
    (fun s => gn (r,s)) (fun s => bound (r,s))
  have h0 (r : ℝ) : g (r,0) ≤ ∫ s, g (r,s) ∂μ := by
    rw [show μ = overlayRanks D from rfl,integral_overlayRanks (sectionI r)]
    exact le_add_of_nonneg_right (integral_nonneg fun s => gn _)
  have hi0 (m : Measure ℝ) [IsFiniteMeasure m] : Integrable (fun r => g (r,0)) m := bounded_integrable m
    (gm.comp (measurable_id.prodMk (measurable_const (a := (0:ℝ))))) (fun r => gn (r,0)) (fun r => bound (r,0))
  calc
    _ ≤ ∫ r, g (r,0) ∂ν := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (hi0 ν) (by
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 (1-D.s)) measurableSet_Ioo] with w hw
        exact (Real.norm_eq_abs _).le.trans (bd w hw))
    _ ≤ ∫ r, g (r,0) ∂μ := by
      rw [show μ = overlayRanks D from rfl,integral_overlayRanks (hi0 ν)]
      exact le_add_of_nonneg_left (gn _)
    _ ≤ _ := integral_mono (hi0 μ) hi.integral_prod_left h0

theorem rawEvaluation_overlay {D : Trial} (X : RawTreeTest D) (A : AddressedSource D X.history)
    (c : Fin 2) (receive : List (RawTreeTest D) → ℝ) (W : ℝ)
    (hk : X.arity ≤ 16) (g : ℝ × ℝ → ℝ) (gm : Measurable g) (gn : ∀ w, 0 ≤ g w)
    {M : ℝ} (bound : ∀ w, g w ≤ M)
    (within : ∀ u, occupiedMove D X.history.skeleton u →
      |(W * moveCDF D X.history.skeleton u) * receive [X.insert (u.apply A) (sourcePairTest D c (sourceDefect D))]| ≤ g (moveRankPair u))
    (separate : ∀ w ∈ Ioo 0 (1-D.s), |W * receive [X,rawIndependentTest D (A.independent w) (sourcePairTest D c (sourceDefect D))]| ≤ g (w,0)) :
    |W * sourceEvaluationFor X A (sourcePairTest D c (sourceDefect D)) receive| ≤ 2049 * ∫ w, g w ∂(overlayRanks D).prod (overlayRanks D) := by
  let J := ∫ w, g w ∂(overlayRanks D).prod (overlayRanks D)
  have hw := within_integral_overlay X.history hk (fun u => W * receive [X.insert (u.apply A) (sourcePairTest D c (sourceDefect D))]) g
    gm gn bound (fun u hu => by simpa only [mul_left_comm,mul_assoc] using within u hu)
  have hs := independent_integral_overlay D _ g gm gn bound separate
  rw [rawEvaluation_eq_connected_add_independent,mul_add,mul_left_comm W D.s,
    ← withinMoveIntegral_const_mulV4,← integral_const_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg D.floorRange.1.le]
  have hd : D.s ≤ 1 := D.floorRange.2.trans (by norm_num)
  have hh := (mul_le_of_le_one_left (abs_nonneg _) hd).trans hs
  change _ ≤ 2048*J at hw
  change _ ≤ J at hh
  change _ ≤ 2049*J
  linarith only [hw,hh]

theorem rawProduct_overlay {D : Trial} (A : SourceChoices D) (c : Fin 2)
    (pre xs : List (RawTreeTest D)) (receive : List (RawTreeTest D) → ℝ) (W : ℝ)
    (hk : ∀ X ∈ xs, X.arity ≤ 16) (g : ℝ × ℝ → ℝ) (gm : Measurable g) (gn : ∀ w, 0 ≤ g w)
    {M : ℝ} (bound : ∀ w, g w ≤ M)
    (within : ∀ ps X qs, xs = ps ++ X::qs → ∀ u, occupiedMove D X.history.skeleton u →
      |(W * moveCDF D X.history.skeleton u) * receive ((pre++ps) ++ X.insert (u.apply (A X.arity X.history)) (sourcePairTest D c (sourceDefect D)) ::qs)| ≤ g (moveRankPair u))
    (separate : ∀ ps X qs, xs = ps ++ X::qs → ∀ w ∈ Ioo 0 (1-D.s),
      |W * receive ((pre++ps) ++ X::rawIndependentTest D ((A X.arity X.history).independent w) (sourcePairTest D c (sourceDefect D)) ::qs)| ≤ g (w,0)) :
    |W * differentiateSourceProduct A c (fun ys => receive (pre++ys)) xs| ≤
      xs.length * (2049 * ∫ w, g w ∂(overlayRanks D).prod (overlayRanks D)) := by
  induction xs generalizing pre with
  | nil => simp [differentiateSourceProduct]
  | cons X xs ih =>
    rw [differentiateSourceProduct,mul_add]
    apply (abs_add_le _ _).trans
    have h := rawEvaluation_overlay X (A X.arity X.history) c (fun ys => receive (pre ++ (ys++xs)))
      W (hk X List.mem_cons_self) g gm gn bound
      (by simpa only [List.nil_append,List.append_nil,List.cons_append] using within [] X xs rfl)
      (by simpa only [List.nil_append,List.append_nil,List.cons_append] using separate [] X xs rfl)
    have tail := ih (pre++[X]) (fun Y hy => hk Y (List.mem_cons_of_mem X hy))
      (fun ps Y qs e => by simpa only [List.append_assoc,List.cons_append,List.nil_append] using within (X::ps) Y qs (congrArg (X::·) e))
      (fun ps Y qs e => by simpa only [List.append_assoc,List.cons_append,List.nil_append] using separate (X::ps) Y qs (congrArg (X::·) e))
    simp only [List.append_assoc,List.cons_append,List.nil_append] at tail
    exact (add_le_add h tail).trans_eq (by simp [add_mul,add_comm])

def rawStepConstant (β : ℝ) := (β^2+1) * (5*2049)

theorem rawJet_tape_bound {D : Trial} (A : SourceChoices D) (ζ : SourceParameters) (cs : List (Fin 2))
    (xs : List (RawTreeTest D)) (W : ℝ) (g : (Fin (rankSlots cs) → ℝ) → ℝ)
    (gm : Measurable g) (gn : ∀ r, 0 ≤ g r) {M : ℝ} (bound : ∀ r, g r ≤ M)
    (count : xs.length + cs.length ≤ 5) (arity : ∀ X ∈ xs, X.arity + 2*cs.length ≤ 16)
    (hEnd : ∀ r a ys, RawTerminalPath A cs xs r a ys → |(W*a) * (sourceJet A ζ [] ys)| ≤ g r) :
    |W * sourceJet A ζ cs xs| ≤ (rawStepConstant D.β)^cs.length * ∫ r, g r ∂tapeLaw D (rankSlots cs) := by
  induction cs generalizing xs W M with
  | nil =>
    change |W * sourceJet A ζ [] xs| ≤ (rawStepConstant D.β)^0 * ∫ r, g r ∂tapeLaw D 0
    rw [pow_zero,one_mul]
    exact (show |W * sourceJet A ζ [] xs| ≤ g Fin.elim0 by
      simpa only [mul_one] using hEnd Fin.elim0 1 xs (.nil xs)).trans_eq (tape_integral_nil D g).symm
  | cons c cs ih =>
    let n := rankSlots cs
    let μ := tapeLaw D n
    let σ := (overlayRanks D).prod (overlayRanks D)
    let B := rawStepConstant D.β
    have hB : 0 ≤ B := by dsimp only [B,rawStepConstant]; positivity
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
    have child (ys) (r : ℝ × ℝ) (a : ℝ) (hu : RawTerminalStep A c xs r a ys)
        (hl : ys.length + cs.length ≤ 5) (ha : ∀ X ∈ ys, X.arity + 2*cs.length ≤ 16) :
        |(W*a) * sourceJet A ζ cs ys| ≤ K r := by
      apply ih ys (W*a) (fun s => read (r,s)) (qm.comp measurable_prodMk_left)
        (fun s => gn _) (fun s => bound _) hl ha
      intro t b zs hs
      simpa only [mul_assoc] using hEnd (prependPair r t) (a*b) zs (.cons hu hs)
    have hx (X) (hX : X ∈ xs) : X.arity ≤ 16 := by have := arity X hX; omega
    have hWithin (pre : List (RawTreeTest D)) (X) (post : List (RawTreeTest D))
        (hx' : xs = pre++X::post) (u : WithinMove X.history.vertices X.arity)
        (hu : occupiedMove D X.history.skeleton u) :
        |(W*moveCDF D X.history.skeleton u) * sourceJet A ζ cs
          (pre++X.insert (u.apply (A X.arity X.history)) (sourcePairTest D c (sourceDefect D)) ::post)| ≤ K (moveRankPair u) := by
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
    have hInd (pre : List (RawTreeTest D)) (X) (post : List (RawTreeTest D))
        (hx' : xs = pre++X::post) (w : ℝ) (hw : w ∈ Ioo 0 (1-D.s)) :
        |W * sourceJet A ζ cs (pre++X::rawIndependentTest D
          ((A X.arity X.history).independent w) (sourcePairTest D c (sourceDefect D)) ::post)| ≤ K (w,0) := by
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
    have hSum := rawProduct_overlay A c [] xs (sourceJet A ζ cs) W hx K km kn kb
      (by simpa only [List.nil_append] using hWithin) (by simpa only [List.nil_append] using hInd)
    simp only [List.nil_append] at hSum
    have hN : xs.length ≤ 5 := by omega
    have hi := bounded_integrable (tapeLaw D (n+2)) gm gn bound
    have hprice : (∫ r, K r ∂σ) = B^cs.length * ∫ t, g t ∂tapeLaw D (n+2) := by
      rw [integrate_tape_pair g hi]
      exact integral_const_mul _ _
    rw [hprice] at hSum
    change |W * (incidentVariance D / 2 * differentiateSourceProduct A c (sourceJet A ζ cs) xs)| ≤ _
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

end
end SKSharp.RawTape
