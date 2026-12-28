module
public import SX.Lower.Statements.Growth

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped Classical Topology
open SKSharp.Low
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.MarkedNames SKSharp.LowerFork Thermal

private theorem g08_real_chain {a b c eF B S sB Ser P0 : ℝ} (h : a = b + c)
    (hS : 0 ≤ S) (hSer : 0 ≤ Ser) (hexp : eF ≤ B) (hB : sB ≤ B * Ser) (hP : B ≤ P0)
    (hE : |c| ≤ eF * S + sB) : |a - b| ≤ P0 * (S + Ser) := by
  have h1 : a - b = c := by rw [h]; ring
  rw [h1]
  have h2 : eF * S ≤ B * S := mul_le_mul_of_nonneg_right hexp hS
  have h3 : B * (S + Ser) ≤ P0 * (S + Ser) :=
    mul_le_mul_of_nonneg_right hP (add_nonneg hS hSer)
  have h4 : B * (S + Ser) = B * S + B * Ser := by ring
  calc |c| ≤ eF * S + sB := hE
    _ ≤ B * (S + Ser) := by rw [h4]; linarith
    _ ≤ P0 * (S + Ser) := h3

private theorem g08_sq_depth_le (CJ j : ℕ) :
    CJ * (j + 1) ^ 2 ≤ (4 * CJ) * (j - 1 + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    simp only [zero_add, Nat.zero_sub, one_pow, mul_one]
    omega
  · have hj : j - 1 + 1 = j := by omega
    rw [hj]
    have h4 : (j + 1) ^ 2 ≤ 4 * j ^ 2 := by nlinarith
    calc CJ * (j + 1) ^ 2 ≤ CJ * (4 * j ^ 2) := Nat.mul_le_mul_left _ h4
      _ = (4 * CJ) * j ^ 2 := by ring

private theorem g08_jointDomain_lt_le {D : SKUpper.Trial} {j : ℕ} {x : JointTimes j}
    (h : x ∈ jointDomain D j (· < ·)) : x ∈ jointDomain D j (· ≤ ·) := by
  have h' : (List.ofFn x.1 ++ [x.2]).Pairwise (· < ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Set.Ioo (0 : Level) 1 ∩ freeSupport D := h
  show (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Set.Ioo (0 : Level) 1 ∩ freeSupport D
  exact ⟨h'.1.imp fun hab => le_of_lt hab, h'.2⟩

private theorem g08_abs_timesOverlap_le {N : ℕ} (hN : 0 < N) {O : Type}
    (G : (O → Configuration N) → ℝ) (a b : O) (M : ℝ) (hG : ∀ w, |G w| ≤ M)
    (w : O → Configuration N) : |timesOverlap G a b w| ≤ M := by
  show |G w * _| ≤ M
  rw [abs_mul]
  have h1 : |overlap N (w a) (w b)| ≤ 1 := SpinGlass.Targets.abs_overlap_le_one hN (w a) (w b)
  nlinarith [abs_nonneg (G w), h1, hG w]

private theorem g08_jointExpect_abs_le (D : SKUpper.Trial) (ht : 0 < D.ρ) {O : Type}
    (T : CompactTree (Name O)) (G : (O → Configuration D.N) → ℝ) (M : ℝ)
    (hG : ∀ w, |G w| ≤ M) : |jointExpect D ht T G| ≤ M := by
  simp only [jointExpect, CompactTree.namedEval]
  have : ∀ (t : CompactShape (Name O)) (q : CompactShape.clocks t),
      IsProbabilityMeasure (CompactShape.spinLaw (trialCompleted D ht) D.profile.val D.s t q) :=
    fun t q => CompactShape.spinLaw_probability _ _ _ t q
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := M)
    (Filter.Eventually.of_forall fun σ => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact hG _
  · simp

private theorem g08_times_continuousOn {P : SKSharp.Low.Parameters}
    (X : SKSharp.Low.Sample P) (s : History.Word) (e : Bool) :
    ContinuousOn (fun x => X.times s e x) X.region := by
  have hmark : ∀ u : ℝ, Continuous (fun x : ℝ => translatedMark u x) := fun u => by
    show Continuous (fun x : ℝ => projIcc (0 : ℝ) 1 zero_le_one (x + u))
    exact continuous_projIcc.comp (continuous_id.add continuous_const)
  show ContinuousOn (fun x => (X.past s x, X.mark s e x)) X.region
  refine ContinuousOn.prodMk (continuousOn_pi.2 fun i => (hmark (X.offsets s i)).continuousOn) ?_
  exact (hmark (X.offset s e)).continuousOn

set_option maxHeartbeats 400000 in

private theorem g08_obs_continuousOn {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (hX : X.Charts) (hOT : SKSharp.OrderedTraceStatement) (s : History.Word)
    (hs : s.length ≤ X.d) (e : Bool) : ContinuousOn (fun x => X.obs s e x) X.region := by
  have hdep : SKSharp.Low.depth s ≤ X.d := by unfold SKSharp.Low.depth; omega
  have hN : X.D.N = X.n - 1 + 1 := by have := X.hn; rw [X.hN]; omega
  have hm : 0 < X.n - 1 := by have := X.hn; omega
  obtain ⟨-, hcont, -⟩ := hOT X.D (X.n - 1) hm hN X.ht X.hc X.mass s.length 3
    (Finset.range 4) (le_refl 3) (by simp)
  have hf : ContinuousOn (fun x => (X.times s e x,
      timesOverlap (X.test s x) (none, false) (none, true))) X.region :=
    (g08_times_continuousOn X s e).prodMk
      (continuousOn_pi.2 fun w => (hX.continuous s hdep w).mul continuousOn_const)
  have hmaps : Set.MapsTo (fun x => (X.times s e x,
      timesOverlap (X.test s x) (none, false) (none, true))) X.region
      (jointDomain X.D s.length (· ≤ ·) ×ˢ univ) := by
    intro x hx
    exact ⟨g08_jointDomain_lt_le (hX.strict s hdep e x hx), mem_univ _⟩
  have hcomp := hcont.comp hf hmaps
  unfold SKSharp.Low.Sample.obs
  exact hcomp

private theorem g08_obs_integrable {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (hX : X.Charts) (hOT : SKSharp.OrderedTraceStatement) (hfin : IsFiniteMeasure X.χ)
    (s : History.Word) (hs : s.length ≤ X.d) (e : Bool) :
    Integrable (fun x => X.obs s e x) X.χ := by
  obtain ⟨M, hM⟩ := hX.bounded s
  have hcont := g08_obs_continuousOn X hX hOT s hs e
  have hmeas : MeasurableSet X.region := SKSharp.LowerFork.retainedRegion_measurable _ _ _ _ _ _
  refine Integrable.mono' (integrable_const M) (hcont.aestronglyMeasurable hmeas) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  show ‖X.obs s e x‖ ≤ M
  rw [Real.norm_eq_abs]
  exact g08_jointExpect_abs_le X.D X.ht.1 _ _ M
    (fun w => g08_abs_timesOverlap_le X.D.positiveSize (X.test s x) (none, false) (none, true) M
      (hM x) w)

private theorem g08_rest_integrable {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (hX : X.Charts) (hOT : SKSharp.OrderedTraceStatement) (hfin : IsFiniteMeasure X.χ)
    (s : History.Word) (hs : s.length ≤ X.d) (e : Bool) :
    Integrable (X.rest s e) X.χ := by
  have hdep : SKSharp.Low.depth s ≤ X.d := by unfold SKSharp.Low.depth; omega
  have hterms : Integrable (fun x => ∑ i : Fin 8, X.terms s e x i) X.χ :=
    integrable_finsetSum Finset.univ (fun i _ => hX.regular s hdep i e)
  exact (g08_obs_integrable X hX hOT hfin s hs e).sub hterms

private theorem g08_singlePrice_nonneg (D : SKUpper.Trial) {m : ℕ} (hm : 0 < m)
    (ht : D.ρ ∈ Set.Ioo (0:ℝ) 1) (hc : WeakClock D)
    (hν : ∀ p, SKUpper.freeMeasure D {p} = 0) {O : Type} [Fintype O]
    (F : (O → Configuration m) → ℝ) (T : CompactTree (Name O))
    (hT : T.labels = (emptyNames O).val) (ho : T.orderedForks) (hL : T.occupied) (i k : ℕ) :
    0 ≤ singlePrice D (CompactRow.ofTrial D hm ht hc) F T i k := by
  obtain ⟨C, hC0, hC⟩ := SKSharp.Heat.Sites.finite_bound F
  unfold singlePrice
  exact (CompactRow.ofTrial D hm ht hc).jointWeight_nonneg D.profile.val D.profile.property hν
    (fun w => |F w|) (fun w => abs_nonneg _) hC0
    (fun w => by simpa only [abs_abs] using hC w) ({i} : Finset ℕ) _ T hT ho hL

public theorem GrowthReadout : SKSharp.Low.GrowthReadoutStatement := by
  intro hNorm hSE hOT hJG P
  obtain ⟨CJ, hCJ⟩ := hJG P.β P.hβ 3 (le_refl 3)
  refine ⟨4 * CJ, fun g X hGeo hCh => ?_⟩
  have hfin : IsFiniteMeasure X.χ := hGeo.finite
  intro s hs e
  refine ⟨g08_rest_integrable X hCh hOT hfin s hs e, ?_⟩
  have hdep : SKSharp.Low.depth s ≤ X.d := by unfold SKSharp.Low.depth; omega
  have hm : 0 < X.n - 1 := by have := X.hn; omega
  have hN : X.D.N = X.n - 1 + 1 := by have := X.hn; rw [X.hN]; omega
  have hν : ∀ p, SKUpper.freeMeasure X.D {p} = 0 := by
    obtain ⟨-, -, h3, -⟩ := hNorm X.D (X.n - 1) hm hN X.ht X.hc X.mass
    exact h3
  have hpt : ∀ x ∈ X.region, |X.rest s e x| ≤ Sides.price (SKSharp.Low.depth s) (4 * CJ) *
      ((∑ i ∈ Finset.range 4, X.growthSingle s e i x) + X.growthSite s e x) := by
    intro x hx
    obtain ⟨hcast1, hcast2⟩ := hCh.cast s x
    have hstrict := hCh.strict s hdep e x hx
    obtain ⟨ho, hocc, hlab, -, -, -, -, hsum, hEb⟩ :=
      hSE X.D (X.n - 1) hm hN X.ht X.hc X.mass s.length 3 (Finset.range 4) (le_refl 3)
        (by simp) (X.times s e x) hstrict (X.atSize (X.n - 1) s x)
        (X.atSize (X.n - 1 + 1) s x) (X.test s x) hcast1 hcast2 (hCh.ignore s x)
    obtain ⟨-, -, hexp, hbud⟩ :=
      hCJ X.D (X.n - 1) hm hN X.hβ X.ht X.hc s.length (X.times s e x)
    have hS0 : 0 ≤ ∑ i ∈ Finset.range 4, X.growthSingle s e i x :=
      Finset.sum_nonneg fun i _ =>
        g08_singlePrice_nonneg X.D hm X.ht X.hc hν (X.atSize (X.n - 1) s x)
          (jointTree (X.times s e x)) hlab ho hocc i 4
    have hSer0 : 0 ≤ X.growthSite s e x :=
      SKSharp.Heat.Sites.siteError_nonneg _ _ _ _ _
    have hP : (2:ℝ) ^ (CJ * (s.length + 1) ^ 2) ≤
        Sides.price (SKSharp.Low.depth s) (4 * CJ) := by
      show (2:ℝ) ^ (CJ * (s.length + 1) ^ 2) ≤ (2:ℝ) ^ ((4 * CJ) * (SKSharp.Low.depth s + 1) ^ 2)
      exact pow_le_pow_right₀ (by norm_num) (g08_sq_depth_le CJ s.length)
    exact g08_real_chain hsum hS0 hSer0 hexp (hbud _ hSer0) hP hEb
  have hmeas : MeasurableSet X.region := SKSharp.LowerFork.retainedRegion_measurable _ _ _ _ _ _
  exact (ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun x hx => hpt x hx)

end SKSharp.Lower.Proofs
