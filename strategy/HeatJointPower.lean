module
public import HeatVariationLimit

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical Topology BigOperators

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

variable {n : ℕ} {O : Type}

def powerObservable (α : ℝ) (g : ℝ → ℝ) (H : (O → Configuration n) → ℝ)
    (A : Labels) (e : ℕ → ℕ) : EndpointObservable (n+1) (Name O) :=
  fun t q σ =>
    let read := fun x => SKRow.restConfiguration (readName t σ x)
    H (fun x => read (.inl x)) *
      ∏ i ∈ A, |compactRestPair α g i (realize t q) read|^(e i)

theorem continuous_powerObservable (α : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (H : (O → Configuration n) → ℝ) (A : Labels) (e : ℕ → ℕ)
    (t : CompactShape (Name O)) (σ : Outcome (Configuration (n+1)) t) :
    Continuous (fun q => powerObservable α g H A e t q σ) :=
  continuous_const.mul (continuous_finsetProd A
    (fun i _ => ((continuous_compactRestPair hg α i t _).abs).pow _))

namespace CompactRow

variable (Q : CompactRow n)

abbrev powerMoment (μ : Paper.ParisiMeasure) (H : (O → Configuration n) → ℝ) (A : Labels)
    (e : ℕ → ℕ) : CompactTree (Name O) → ℝ :=
  endpointValue Q.physicalModel μ Q.floor id (powerObservable Q.alpha Q.center H A e)

theorem powerMoment_nonneg (μ : Paper.ParisiMeasure) (H : (O → Configuration n) → ℝ) (hH : ∀ z, 0≤H z)
    (A : Labels) (e : ℕ → ℕ) (T : CompactTree (Name O)) : 0≤Q.powerMoment μ H A e T :=
  integral_nonneg fun _ => mul_nonneg (hH _) (Finset.prod_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _)

theorem powerObs_bound (H : (O → Configuration n) → ℝ) {C : ℝ} (hH : ∀ z, |H z| ≤ C)
    (A : Labels) (e : ℕ → ℕ) (t : CompactShape (Name O)) (q : clocks t) (σ : Outcome (Configuration (n+1)) t) :
    ‖powerObservable Q.alpha Q.center H A e t q σ‖ ≤ C*∏ i ∈ A, Q.scalarRate^(e i) := by
  unfold powerObservable
  simp only [norm_mul,Real.norm_eq_abs]
  have hp : 0 ≤ ∏ i ∈ A, |compactRestPair Q.alpha Q.center i (realize t q)
      (fun x => SKRow.restConfiguration (readName t σ x))| ^ e i :=
    Finset.prod_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) _)
  rw [abs_of_nonneg hp]
  have hC : 0 ≤ C := (abs_nonneg _).trans (hH (fun _ => default))
  exact mul_le_mul (hH _) (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (abs_nonneg _) _) (fun i _ =>
    pow_le_pow_left₀ (abs_nonneg _) (Q.abs_compactPair i _ _) _)) hp hC

variable {L : Type*} {l : Filter L} [l.IsCountablyGenerated] {μ : L → Paper.ParisiMeasure} {ν : Paper.ParisiMeasure}

def powerTests (hμ : Tendsto μ l (𝓝 ν)) (H : (O → Configuration n) → ℝ)
    {C : ℝ} (hC : 0≤C) (hH : ∀ z, |H z|≤C) (A : Labels) (e : ℕ → ℕ) : TreeTests l (Name O) :=
  endpointTests Q.physicalModel Q.floor hμ monotone_id rfl continuous_id
    (fun _ => powerObservable Q.alpha Q.center H A e) (powerObservable Q.alpha Q.center H A e)
    (fun _ t σ => continuous_powerObservable Q.alpha Q.center_continuous H A e t σ)
    (fun _ => ⟨C*∏ i ∈ A, Q.scalarRate^(e i),by positivity [Q.scalarRate_pos],
      fun _ t _ q σ => Q.powerObs_bound H hH A e t q σ⟩)
    (fun t _ _ hq σ => (continuous_powerObservable Q.alpha Q.center_continuous H A e t σ).continuousAt.tendsto.comp
      ((clockTendsto_iff t _ _).mp hq))

end CompactRow

namespace SKRow.Schedule

variable {k : ℕ} (P : Schedule n k) [Fintype O]

abbrev oldReadOn (M : Finset (Name O)) (a : Assignment (Configuration (n+1)) M) : O → Configuration n :=
  fun o => restConfiguration (readAssignment a (Sum.inl o))

def powerTest (H : (O → Configuration n) → ℝ) (A : Labels) (e : ℕ → ℕ) (t : P.MarkTree O)
    (a : Assignment (Configuration (n+1)) (active (O := O) A)) : ℝ :=
  H (oldReadOn _ a) *
    ∏ i ∈ A, |P.restPair t i (fun x => restConfiguration (readAssignment a x))|^(e i)

theorem powerTest_nonneg (H : (O → Configuration n) → ℝ) (hH : ∀ z, 0≤H z)
    (A : Labels) (e : ℕ → ℕ) (t : P.MarkTree O) (a : Assignment (Configuration (n+1)) (active (O := O) A)) :
    0≤P.powerTest H A e t a :=
  mul_nonneg (hH _) (Finset.prod_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _)

abbrev normalizedPower (H : (O → Configuration n) → ℝ) (A : Labels) (e : ℕ → ℕ) (B : P.MarkTree O) : ℝ :=
  (P.normalizer (O := O) 1)⁻¹ *
    P.jointValue (fun _ _ => 1) (active A) (P.powerTest H A e B) 1 B 0

theorem normalizedPower_nonneg (H : (O → Configuration n) → ℝ) (hH : ∀ w, 0≤H w)
    (A : Labels) (e : ℕ → ℕ) (B : P.MarkTree O) : 0≤P.normalizedPower H A e B :=
  mul_nonneg (inv_nonneg.mpr (Cascade.rootNormalizer_pos _ _).le)
    (P.one_jointValue_nonneg (P.powerTest_nonneg H hH A e B) 1 B)

end SKRow.Schedule

namespace CompactRow

variable (Q : CompactRow n) [Fintype O]

set_option backward.isDefEq.respectTransparency false in
theorem grid_powerMoment (G : GridLaw) (hFloor : G.floor=Q.floor)
    (H : (O → Configuration n) → ℝ) (A : Labels) (e : ℕ → ℕ)
    (t : GridTree (Name O) (G.steps+2)) (hvalid : valid (G.steps+2) A t.expand) :
    let P := Q.schedule G
    (P.normalizer (O := O) 1)⁻¹ *
      P.jointValue (fun _ _ => 1) (active A) (P.powerTest H A e t.expand) 1 t.expand 0 =
        Q.powerMoment G.profile H A e (t.compact G.clock) := by
  let P := Q.schedule G
  let Z := P.normalizer (O := O) 1
  let J := P.powerTest H A e t.expand
  have hZ : 0<Z := Cascade.rootNormalizer_pos _ _
  have h := P.full_joint_endpoint Q.beta_pos.ne' Q.time_range.2 t (active A) J (fun _ hx => count_valid hvalid hx)
  change Z⁻¹ * P.jointValue (fun _ _ => 1) (active A) J 1 t.expand 0 = _
  rw [h]
  change Z⁻¹*(Z*∫ z, J (readNames (active A) (GridTree.shape t) z) ∂spinLaw Q.physicalModel
    (Paper.parisiSchemeMeasure G.scheme) G.floor (GridTree.shape t) (GridTree.clockTuple (schemeClock G.scheme) t)) = _
  unfold powerMoment
  rw [← mul_assoc,inv_mul_cancel₀ hZ.ne',one_mul,G.scheme_profile,G.schemeClock_eq,hFloor,
    ← GridTree.realize_clockTuple (q := G.clock),
    endpointValue_ordered _ _ _ _ _ _ _ (GridTree.ordered_clockTuple G.clock_antitone t 0 (G.clock _).property.1)]
  simp only [mapClocks_id]
  apply integral_congr_ae
  filter_upwards [] with z
  unfold J powerTest powerObservable oldReadOn
  have he (x : Name O) (hx : x∈active A) : readAssignment (readNames (active A) (GridTree.shape t) z) x =
      readName (GridTree.shape t) z x := read_mem _ hx
  have hOld : (fun x => SKRow.restConfiguration (readAssignment (readNames (active A) (GridTree.shape t) z) (Sum.inl x))) =
      (fun x => SKRow.restConfiguration (readName (GridTree.shape t) z (Sum.inl x))) :=
    funext fun x => congrArg SKRow.restConfiguration (he _ (active_original A x))
  rw [hOld,GridTree.realize_clockTuple,← G.schemeClock_eq]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [P.restPair_compact t hvalid hi]
  dsimp only [compactRestPair]
  rw [he _ ((active_mark A i false).mpr hi),he _ ((active_mark A i true).mpr hi)]
  rfl

end CompactRow
end
end SKSharp.Heat
