module
public import SKUpper.Assemblies.VI.ReservedScalarCutMomentVariationV1
public import SKUpper.Assemblies.VI.ReservedScalarCutTransitionV1
import all SKUpper.Assemblies.VI.ReservedScalarCutTransitionV1
import all SKUpper.Assemblies.III.RouteSingleForkScalarProduct

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SKUpper.Route

private theorem finiteScalarProd_unitV1 {J : Type*} (js : Finset J) (a : J → ℝ)
    (ha : ∀ j ∈ js, |a j| ≤ 1) : |∏ j ∈ js, a j| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) ha

private theorem finiteScalarProd_differenceV1 {J : Type*} (js : Finset J) (a b : J → ℝ)
    (ha : ∀ j ∈ js, |a j| ≤ 1) (hb : ∀ j ∈ js, |b j| ≤ 1) :
    |(∏ j ∈ js, b j) - ∏ j ∈ js, a j| ≤ ∑ j ∈ js, |b j - a j| := by
  classical
  induction js using Finset.induction_on with
  | empty => simp
  | @insert j js hj ih =>
    have ha' (i) (hi : i ∈ js) := ha i (Finset.mem_insert_of_mem hi)
    have hb' (i) (hi : i ∈ js) := hb i (Finset.mem_insert_of_mem hi)
    let A : ℝ := ∏ i ∈ js, a i
    let B : ℝ := ∏ i ∈ js, b i
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    change |b j * B - a j * A| ≤ _
    rw [show b j * B - a j * A = (b j-a j)*B + a j*(B-A) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (finiteScalarProd_unitV1 js b hb'))
      ((mul_le_of_le_one_left (abs_nonneg _) (ha j (Finset.mem_insert_self j js))).trans (ih ha' hb'))

private def finiteScalarLinearV1 {J : Type*} [DecidableEq J] (js : Finset J)
    (a δ : J → ℝ) : ℝ :=
  ∑ j ∈ js, δ j * ∏ i ∈ js.erase j, a i

private theorem finiteScalarLinear_insertV1 {J : Type*} [DecidableEq J] {j : J} {js : Finset J}
    (hj : j ∉ js) (a δ : J → ℝ) :
    finiteScalarLinearV1 (insert j js) a δ =
      δ j * (∏ i ∈ js, a i) + a j * finiteScalarLinearV1 js a δ := by
  unfold finiteScalarLinearV1
  rw [Finset.sum_insert hj, Finset.erase_insert hj, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hne : j ≠ k := fun h => hj (h.symm ▸ hk)
  rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => hj (Finset.mem_of_mem_erase h))]
  ring

private theorem finiteScalarProd_remainderV1 {J : Type*} [DecidableEq J]
    (js : Finset J) (a b : J → ℝ)
    (ha : ∀ j ∈ js, |a j| ≤ 1) (hb : ∀ j ∈ js, |b j| ≤ 1) :
    let δ := fun j => b j-a j
    |(∏ j ∈ js, b j) - (∏ j ∈ js, a j) - finiteScalarLinearV1 js a δ| ≤
      (js.card : ℝ) * ∑ j ∈ js, (δ j)^2 := by
  let δ := fun j => b j-a j
  change _ ≤ (js.card : ℝ) * _
  induction js using Finset.induction_on with
  | empty => simp [finiteScalarLinearV1]
  | @insert j js hj ih =>
    have ha' (i) (hi : i ∈ js) := ha i (Finset.mem_insert_of_mem hi)
    have hb' (i) (hi : i ∈ js) := hb i (Finset.mem_insert_of_mem hi)
    let A : ℝ := ∏ i ∈ js, a i
    let B : ℝ := ∏ i ∈ js, b i
    let V : ℝ := ∑ i ∈ js, (δ i)^2
    let L := finiteScalarLinearV1 js a δ
    rw [Finset.prod_insert hj, Finset.prod_insert hj, finiteScalarLinear_insertV1 hj,
      Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, Finset.sum_insert hj]
    change |b j*B - a j*A - (δ j*A + a j*L)| ≤ ((js.card:ℝ)+1) * ((δ j)^2 + V)
    rw [show b j*B - a j*A - (δ j*A + a j*L) =
        a j*(B-A-L)+δ j*(B-A) by dsimp [δ]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hFirst : |a j| * |B-A-L| ≤ (js.card : ℝ) * V :=
      (mul_le_of_le_one_left (abs_nonneg _) (ha j (Finset.mem_insert_self j js))).trans (ih ha' hb')
    have hTerm (k : J) : |δ j| * |δ k| ≤ (δ j)^2 + (δ k)^2 := by
      nlinarith only [sq_nonneg (|δ j| - |δ k|), sq_abs (δ j), sq_abs (δ k),
        sq_nonneg (δ j), sq_nonneg (δ k)]
    have hSecond : |δ j| * |B-A| ≤ (js.card : ℝ) * (δ j)^2 + V := by
      calc
        _ ≤ |δ j| * (∑ k ∈ js, |δ k|) :=
          mul_le_mul_of_nonneg_left (finiteScalarProd_differenceV1 js a b ha' hb') (abs_nonneg _)
        _ ≤ ∑ k ∈ js, ((δ j)^2 + (δ k)^2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun k _ => hTerm k)
        _ = _ := by simp [V, Finset.sum_add_distrib]
    linarith [sq_nonneg (δ j)]

private theorem finiteScalarProd_conditionalIncrementV1 {J Ω : Type*} [MeasurableSpace Ω]
    (js : Finset J) (law : Measure Ω) [IsProbabilityMeasure law]
    (g : J → Ω → ℝ) (hg : ∀ i ∈ js, Measurable (g i))
    (hg₁ : ∀ i ∈ js, ∀ x, |g i x| ≤ 1) :
    let a := fun i => ∫ x, g i x ∂law
    |(∫ x, ∏ i ∈ js, g i x ∂law) - ∏ i ∈ js, a i| ≤
      (js.card : ℝ) * ∑ i ∈ js, ((∫ x, (g i x)^2 ∂law) - (a i)^2) := by
  classical
  let a := fun i => ∫ x, g i x ∂law
  let δ := fun i x => g i x-a i
  let P := fun x => ∏ i ∈ js, g i x
  let L := fun x => finiteScalarLinearV1 js a (fun i => δ i x)
  let A := ∏ i ∈ js, a i
  have hi (i : J) (hi : i ∈ js) : Integrable (g i) law :=
    integrable_of_unit_bound (hg i hi) (hg₁ i hi)
  have ha (i : J) (hij : i ∈ js) : |a i| ≤ 1 :=
    abs_integral_le_one (hg i hij) (hg₁ i hij)
  have δInt (i : J) (hij : i ∈ js) : Integrable (δ i) law := (hi i hij).sub (integrable_const _)
  have δZero (i : J) (hij : i ∈ js) : (∫ x, δ i x ∂law) = 0 := by
    change (∫ x, g i x-a i ∂law) = 0
    rw [integral_sub (hi i hij) (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have iSquare (i : J) (hij : i ∈ js) : Integrable (fun x => (g i x)^2) law := by
    refine integrable_of_unit_bound (c := 1) ((hg i hij).pow_const 2) (fun x => ?_)
    simpa only [abs_pow, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hg₁ i hij x) 2
  have iδSquare (i : J) (hij : i ∈ js) : Integrable (fun x => (δ i x)^2) law := by
    have hIdent : (fun x => (δ i x)^2) = fun x => (g i x)^2 - (2*a i) * g i x + (a i)^2 := by
      funext x
      dsimp [δ]
      ring
    rw [hIdent]
    exact ((iSquare i hij).sub ((hi i hij).const_mul _)).add (integrable_const _)
  have hδSquare (i : J) (hij : i ∈ js) :
      (∫ x, (δ i x)^2 ∂law) = (∫ x, (g i x)^2 ∂law) - (a i)^2 := by
    have hIdent : (fun x => (δ i x)^2) = fun x => (g i x)^2 - (2*a i) * g i x + (a i)^2 := by
      funext x
      dsimp [δ]
      ring
    have hAdd := integral_add ((iSquare i hij).sub ((hi i hij).const_mul (2*a i)))
      (integrable_const (μ := law) ((a i)^2))
    have hSub := integral_sub (iSquare i hij) ((hi i hij).const_mul (2*a i))
    simp only [Pi.sub_apply] at hAdd hSub
    rw [hIdent,hAdd,hSub,integral_const_mul,integral_const,probReal_univ,one_smul]
    change _ - 2*a i*a i + (a i)^2 = _
    ring
  have iP : Integrable P law := integrable_of_unit_bound (js.measurable_prod hg)
    (fun x => finiteScalarProd_unitV1 js (fun i => g i x) (fun i h => hg₁ i h x))
  have iLinear (i : J) (hij : i ∈ js) :
      Integrable (fun x => δ i x * ∏ j ∈ js.erase i, a j) law := (δInt i hij).mul_const _
  have iL : Integrable L law := integrable_finsetSum js iLinear
  have hL : (∫ x, L x ∂law) = 0 := by
    unfold L finiteScalarLinearV1
    rw [integral_finsetSum _ iLinear]
    exact Finset.sum_eq_zero (fun i hij => by rw [integral_mul_const, δZero i hij, zero_mul])
  have hRe : (∫ x, P x-A-L x ∂law) = (∫ x, P x ∂law)-A := by
    have hOuter := integral_sub (iP.sub (integrable_const A)) iL
    have hInner := integral_sub iP (integrable_const A)
    simp only [Pi.sub_apply] at hOuter hInner
    rw [hOuter,hInner,integral_const,probReal_univ,one_smul,hL,sub_zero]
  change |(∫ x, P x ∂law)-A| ≤ _
  rw [← hRe]
  have hBound (x : Ω) : |P x-A-L x| ≤ (js.card : ℝ)*∑ j ∈ js, (δ j x)^2 :=
    finiteScalarProd_remainderV1 js a (fun j => g j x) ha (fun j hij => hg₁ j hij x)
  have hI := (integrable_finsetSum js iδSquare).const_mul (js.card : ℝ)
  refine abs_integral_le_integral_abs.trans ((integral_mono ((iP.sub (integrable_const _)).sub iL).abs hI hBound).trans ?_)
  rw [integral_const_mul, integral_finsetSum _ iδSquare]
  apply le_of_eq
  congr 1
  exact Finset.sum_congr rfl hδSquare

private def finiteScalarMomentV1 {J Ω : Type*} [MeasurableSpace Ω]
    (js : Finset J) (law : Measure Ω) (g : J → Ω → ℝ) : ℝ :=
  ∫ x, ∏ j ∈ js, g j x ∂law

private def finiteScalarEnergyV1 {J Ω : Type*} [MeasurableSpace Ω]
    (js : Finset J) (law : Measure Ω) (g : J → Ω → ℝ) : ℝ :=
  (js.card : ℝ) * ∑ j ∈ js, ∫ x, (g j x)^2 ∂law

private theorem finiteScalarEnergy_boundsV1 {J Ω : Type*} [MeasurableSpace Ω]
    (js : Finset J) (law : Measure Ω) [IsProbabilityMeasure law]
    (g : J → Ω → ℝ) (hg : ∀ i ∈ js, Measurable (g i)) (bg : ∀ i ∈ js, ∀ x, |g i x| ≤ 1) :
    0 ≤ finiteScalarEnergyV1 js law g ∧ finiteScalarEnergyV1 js law g ≤ (js.card : ℝ)^2 := by
  have hlo (i : J) : 0 ≤ ∫ x, (g i x)^2 ∂law := integral_nonneg (fun _ => sq_nonneg _)
  have hhi (i : J) (hi : i ∈ js) : (∫ x, (g i x)^2 ∂law) ≤ 1 := by
    refine (le_abs_self _).trans (abs_integral_le_one ((hg i hi).pow_const 2) (fun x => ?_))
    simpa only [abs_pow,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (bg i hi x) 2
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => hlo i), by
    unfold finiteScalarEnergyV1
    rw [pow_two]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ i ∈ js, (1 : ℝ) := Finset.sum_le_sum hhi
      _ = _ := by simp⟩

private theorem finiteScalarMoment_incrementV1
    {J Ω : Type*} [MeasurableSpace Ω] (js : Finset J)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (κ : Kernel Ω Ω) [IsMarkovKernel κ]
    (f g : J → Ω → ℝ)
    (hf : ∀ i ∈ js, Measurable (f i)) (hg : ∀ i ∈ js, Measurable (g i))
    (bf : ∀ i ∈ js, ∀ x, |f i x| ≤ 1) (bg : ∀ i ∈ js, ∀ x, |g i x| ≤ 1)
    (hMean : ∀ i ∈ js, ∀ x, f i x = ∫ y, g i y ∂κ x) :
    let ν := κ ∘ₘ μ
    |finiteScalarMomentV1 js ν g - finiteScalarMomentV1 js μ f| ≤
      finiteScalarEnergyV1 js ν g - finiteScalarEnergyV1 js μ f := by
  let ν := κ ∘ₘ μ
  let H := fun x => ∏ j ∈ js, f j x
  let G := fun x => ∏ j ∈ js, g j x
  let F := fun x => ∫ y, G y ∂κ x
  let A := fun i x => ∫ y, (g i y)^2 ∂κ x
  let B := fun i x => (f i x)^2
  have iH : Integrable H μ := integrable_of_unit_bound (js.measurable_prod hf)
    (fun x => finiteScalarProd_unitV1 js (fun i => f i x) (fun i hi => bf i hi x))
  have iG : Integrable G ν := integrable_of_unit_bound (js.measurable_prod hg)
    (fun x => finiteScalarProd_unitV1 js (fun i => g i x) (fun i hi => bg i hi x))
  have iF : Integrable F μ := by
    have h := iG
    rw [show ν = (κ ∘ₖ Kernel.const Unit μ) () from Measure.comp_eq_comp_const_apply] at h
    simpa only [Kernel.const_apply] using h.integral_comp
  have iGsq (i : J) (hi : i ∈ js) : Integrable (fun x => (g i x)^2) ν := by
    refine integrable_of_unit_bound (c := 1) ((hg i hi).pow_const 2) (fun x => ?_)
    simpa only [abs_pow,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (bg i hi x) 2
  have iA (i : J) (hi : i ∈ js) : Integrable (A i) μ := by
    have h := iGsq i hi
    rw [show ν = (κ ∘ₖ Kernel.const Unit μ) () from Measure.comp_eq_comp_const_apply] at h
    simpa only [Kernel.const_apply] using h.integral_comp
  have iB (i : J) (hi : i ∈ js) : Integrable (B i) μ := by
    refine integrable_of_unit_bound (c := 1) ((hf i hi).pow_const 2) (fun x => ?_)
    simpa only [B,abs_pow,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (bf i hi x) 2
  have step (x : Ω) : |F x-H x| ≤ (js.card : ℝ) * ∑ i ∈ js, (A i x-B i x) := by
    have h := finiteScalarProd_conditionalIncrementV1 js (κ x) g hg bg
    dsimp only at h
    dsimp only [F,G,H,A,B]
    have hp : (∏ i ∈ js, ∫ y, g i y ∂κ x) = ∏ i ∈ js, f i x :=
      Finset.prod_congr rfl (fun i hi => (hMean i hi x).symm)
    rw [hp] at h
    refine h.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl (fun i hi => by rw [hMean i hi x])
  change |(∫ y, G y ∂ν) - ∫ x, H x ∂μ| ≤ _
  rw [integral_measureComp μ κ iG, ← integral_sub iF iH]
  have hi (i : J) (hi : i ∈ js) : Integrable (fun x => A i x-B i x) μ :=
    (iA i hi).sub (iB i hi)
  have iSum := (integrable_finsetSum js hi).const_mul (js.card : ℝ)
  refine abs_integral_le_integral_abs.trans ((integral_mono (iF.sub iH).abs iSum step).trans ?_)
  rw [integral_const_mul, integral_finsetSum _ hi]
  unfold finiteScalarEnergyV1
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hsplit := integral_sub (iA i hi) (iB i hi)
  rw [hsplit, show (∫ x, A i x ∂μ) = ∫ y, (g i y)^2 ∂ν from
    (integral_measureComp μ κ (iGsq i hi)).symm]

theorem finiteScalarProductMoment_variationV1
    {I J Ω : Type*} [LinearOrder I] [MeasurableSpace Ω] (cell : Set I) (js : Finset J)
    (μ : I → Measure Ω) (prob : ∀ q ∈ cell, IsProbabilityMeasure (μ q))
    (f : I → J → Ω → ℝ)
    (hf : ∀ q ∈ cell, ∀ i ∈ js, Measurable (f q i))
    (bf : ∀ q ∈ cell, ∀ i ∈ js, ∀ x, |f q i x| ≤ 1)
    (transport : ∀ a ∈ cell, ∀ b ∈ cell, a ≤ b → ∃ κ : Kernel Ω Ω,
      IsMarkovKernel κ ∧ μ b = κ ∘ₘ μ a ∧
        ∀ i ∈ js, ∀ x, f a i x = ∫ y, f b i y ∂κ x) :
    eVariationOn (fun q => ∫ x, ∏ i ∈ js, f q i x ∂μ q) cell ≤ (js.card : ℝ≥0∞)^2 := by
  change eVariationOn (fun q => finiteScalarMomentV1 js (μ q) (f q)) cell ≤ _
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n,⟨u,hu,hus⟩⟩
  let E := fun j => finiteScalarEnergyV1 js (μ (u j)) (f (u j))
  have step (j : ℕ) :
      |finiteScalarMomentV1 js (μ (u (j+1))) (f (u (j+1))) -
        finiteScalarMomentV1 js (μ (u j)) (f (u j))| ≤ E (j+1)-E j := by
    let _ := prob _ (hus j)
    obtain ⟨κ,hκ,hLaw,mean⟩ := transport _ (hus j) _ (hus (j+1)) (hu (Nat.le_succ j))
    let _ := hκ
    dsimp only [E]
    rw [hLaw]
    exact finiteScalarMoment_incrementV1 js (μ (u j)) κ (f (u j)) (f (u (j+1)))
      (hf _ (hus j)) (hf _ (hus (j+1))) (bf _ (hus j)) (bf _ (hus (j+1))) mean
  have nneg (j : ℕ) : 0 ≤ E (j+1)-E j := (abs_nonneg _).trans (step j)
  calc
    _ ≤ ∑ j ∈ Finset.range n, ENNReal.ofReal (E (j+1)-E j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [edist_dist,Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (step j)
    _ = ENNReal.ofReal (E n-E 0) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => nneg j), Finset.sum_range_sub]
    _ ≤ (js.card : ℝ≥0∞)^2 := by
      let _ := prob _ (hus 0)
      let _ := prob _ (hus n)
      have lo := (finiteScalarEnergy_boundsV1 js (μ (u 0)) (f (u 0)) (hf _ (hus 0)) (bf _ (hus 0))).1
      have hi := (finiteScalarEnergy_boundsV1 js (μ (u n)) (f (u n)) (hf _ (hus n)) (bf _ (hus n))).2
      have hE : E n-E 0 ≤ (js.card : ℝ)^2 := (sub_le_self _ lo).trans hi
      simpa only [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using
        ENNReal.ofReal_le_ofReal hE

private def scalarCutFieldKernelV1 (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (g : QuantitativePaper.Couplings 1) (a b : Level) : Kernel (Fin 1 → ℝ) (Fin 1 → ℝ) :=
  ⟨edgeEndpoint (responseScalarRow D) g a b, measurable_scalarCutEndpoint D hR g a b⟩

private theorem scalarCutFieldKernel_markovV1 (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (g : QuantitativePaper.Couplings 1) {a b : Level} (hab : a ≤ b) :
    IsMarkovKernel (scalarCutFieldKernelV1 D hR g a b) :=
  ⟨scalarCutEndpoint_probability D hR g a b hab⟩

theorem scalarCutConnectedBlock_variationV1
    (D : Trial) (hR : AdmissibleRow (responseScalarRow D)) (g : QuantitativePaper.Couplings 1)
    (s : Set Level) (a b : Level) (inside : ∀ q ∈ s, a ≤ q ∧ q ≤ b)
    (L : List (ℝ → ℝ)) (hL : ∀ F ∈ L, Measurable F) (bound : ∀ F ∈ L, ∀ x, |F x| ≤ 1)
    (x : ℝ) :
    eVariationOn (fun q => scalarCutTransition D g a q
      (fun y => (L.map (fun F => scalarCutTransition D g q b F y)).prod) x) s ≤
      (L.length : ℝ≥0∞)^2 := by
  let μ (q : Level) := edgeEndpoint (responseScalarRow D) g a q (fun _ => x)
  let f (q : Level) (i : Fin L.length) (y : Fin 1 → ℝ) :=
    scalarCutTransition D g q b L[i] (y 0)
  have hMeas (q : Level) (i : Fin L.length) : Measurable (f q i) :=
    (measurable_scalarCutTransition D hR g q b L[i] (hL _ (List.getElem_mem _))).comp
      (measurable_pi_apply 0)
  have hBound (q : Level) (hq : q ∈ s) (i : Fin L.length) (y : Fin 1 → ℝ) :
      |f q i y| ≤ 1 :=
    scalarCutTransition_abs_le_one D hR g q b (inside q hq).2 _ (bound _ (List.getElem_mem _)) _
  have hTransport (u : Level) (hu : u ∈ s) (v : Level) (hv : v ∈ s) (huv : u ≤ v) :
      ∃ κ : Kernel (Fin 1 → ℝ) (Fin 1 → ℝ), IsMarkovKernel κ ∧ μ v = κ ∘ₘ μ u ∧
        ∀ i ∈ (Finset.univ : Finset (Fin L.length)), ∀ y, f u i y = ∫ z, f v i z ∂κ y := by
    let κ := scalarCutFieldKernelV1 D hR g u v
    refine ⟨κ,scalarCutFieldKernel_markovV1 D hR g huv,?_,?_⟩
    · exact (Marked.rowSemigroupV3 1 (responseScalarRow D) hR g a u v (fun _ => x)
        (inside u hu).1 huv).2.symm
    · intro i _ y
      have hy : (fun _ => y 0) = y := funext fun j => congrArg y (Subsingleton.elim 0 j)
      change f u i y = ∫ z, f v i z ∂edgeEndpoint (responseScalarRow D) g u v y
      rw [← hy]
      change scalarCutTransition D g u b L[i] (y 0) =
        ∫ z, scalarCutTransition D g v b L[i] (z 0) ∂edgeEndpoint (responseScalarRow D) g u v (fun _ => y 0)
      exact (scalarCutTransition_comp D hR g u v b huv (inside v hv).2 L[i]
        (hL _ (List.getElem_mem _)) (bound _ (List.getElem_mem _)) (y 0)).symm
  have hVar := finiteScalarProductMoment_variationV1 s (Finset.univ : Finset (Fin L.length)) μ
    (fun q hq => scalarCutEndpoint_probability D hR g a q (inside q hq).1 _) f
    (fun q _ i _ => hMeas q i) (fun q hq i _ y => hBound q hq i y) hTransport
  have hRead (q : Level) : scalarCutTransition D g a q
      (fun y => (L.map (fun F => scalarCutTransition D g q b F y)).prod) x =
      ∫ y, ∏ i : Fin L.length, f q i y ∂μ q := by
    unfold scalarCutTransition
    congr 1
    funext y
    change (L.map (fun F => scalarCutTransition D g q b F (y 0))).prod = _
    rw [← List.ofFn_getElem_eq_map, List.prod_ofFn]
    rfl
  simpa only [hRead, Finset.card_univ, Fintype.card_fin] using hVar

end SKUpper.Route
