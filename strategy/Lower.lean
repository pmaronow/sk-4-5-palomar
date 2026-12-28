module
public import Family

@[expose] public section

open MeasureTheory SKUpper Set Filter
open scoped Classical
namespace SKSharp
noncomputable section

variable {O : Trial} {β B K M C Z r b : ℝ} {n : ℕ}

def LowerExperiments (β : ℝ) : Prop :=
  ∃ b₀ K B : ℝ, 0 ≤ K ∧ 0 < B ∧ ∀ b : ℝ, b₀ ≤ b → 1 ≤ b →
    ∀ᶠ n : ℕ in atTop,
      ∃ O : Trial, O.N = n ∧ O.β = β ∧ O.ρ = radius n ^ 2 ∧
        O.s = (radius n ^ 4 / b^10) / β ∧ Nonempty (Experiments O K B (radius n) b)

def clockConstant (β Z C : ℝ) := 2*(16*β^2*Z*(C+2*C^3))+1

theorem localChange (hρ : 0 < O.ρ) (hM : halfScale O = O.β^2 / (2*r^3))
    (hr : 0 < r) (hb : 1 ≤ b) (hc : 0 < C) (hz : 0 < Z)
    {l : ℝ} {p m : Profile O.s}
    (hs : CellChange O p m (window l (r*b^4)) l (r*b^4) (1/b^11) C)
    (hp : windowCost (atProfile O p) l (r*b^4) ≤ Z * (r/b^3)^2)
    (hn : windowCost (atProfile O m) l (r*b^4) ≤ Z * (r/b^3)^2) :
    clockChange O p m (window l (r*b^4)) ≤ clockConstant O.β Z C * r / b^8 := by
  have hb₀ := zero_lt_one.trans_le hb
  let μ := window l (r*b^4)
  let D := clockChange O p m μ
  let X := 1/b^11 * (r*b^4)^2 * D + (1/b^11)^2 * (r*b^4)^3
  have hd : 0 ≤ D := integral_nonneg fun _ => abs_nonneg _
  have hx : 0 ≤ X := by unfold X; positivity
  have hI : (∫ z, localMoment (atProfile O p) z + localMoment (atProfile O m) z ∂μ) ≤
      2*Z*(r/b^3)^2 := by
    rw [integral_add (localMoment_integrable (atProfile O p) hρ μ) (localMoment_integrable (atProfile O m) hρ μ)]
    exact (add_le_add hp hn).trans_eq (by ring)
  have hu := cellClock O p m μ hρ hc (by positivity) (by positivity)
    ((windowMass l (by positivity : 0 < r*b^4)).le.trans (by norm_num)) hs
  rw [hM] at hu
  change D ^ 2 ≤ _ * (4 * (O.β^2/(2*r^3) * ((C+2*C^3) * X))) at hu
  refine Entropy.clockBound hd hr hb (show 0 ≤ 16*O.β^2*Z*(C+2*C^3) by positivity) ?_
  exact (hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hI (by norm_num : (0:ℝ) ≤ 4)) (by positivity))).trans_eq (by
      unfold X
      ring)

structure Scales (B M C Z r b : ℝ) : Prop where
  radius : 0 < r
  large : 1 ≤ b
  threshold : 8*Z < b^2
  shift : C*(r*b^4) ≤ 1
  power : (r*b^4)^4 ≤ r^3
  amplitude : (B+2*M)^2*(1/b^11)*(r*b^4) ≤ 1/2

theorem Scales.small {x : ℝ} (h : Scales B M C Z r b) (hx : x ≤ Z*(r/b^3)^2) :
    r*b^4*x < r^3/8 := by
  have hr := h.radius
  have hb := zero_lt_one.trans_le h.large
  refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ r*b^4)).trans_lt ?_
  rw [show r*b^4*(Z*(r/b^3)^2) = Z*r^3/b^2 by field_simp]
  rw [div_lt_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_right h.threshold (pow_pos hr 3)]

theorem decode (e : Cells O n B (r*b^4) (1/b^11)) (hn : 2 ≤ O.N)
    (hρ : 0 < O.ρ) (hm : ShapeBound M) (hB : 0 < B)
    (hp : Scalar.ProjectionBound O.β (3*B) C) (hs : Scales B M C Z r b)
    {s : Fin n → Bool} {i : Fin n} (hg : e.good s (B*r^3) (Z*(r/b^3)^2) i) :
    |readout O (e.smooth s) e.base (e.left i) (r*b^4) +
       signVal (s i)*b*r^3*shapeEnergy| ≤ (C+M^2)*r^3 := by
  let D := atProfile O (e.smooth s)
  have hr := hs.radius
  have hb := zero_lt_one.trans_le hs.large
  have hL : r ≤ r*b^4 := le_mul_of_one_le_right hr.le (one_le_pow₀ hs.large)
  have hd : VarianceMapDomain D := ⟨hρ,e.interior s⟩
  have hw := width O (e.smooth s) hd (e.location i) (e.band s i) hr hL (hs.small hg.2)
  obtain ⟨a,ha⟩ := hg.1
  have hu := hp (scalarSpeed D) (speedBounds D hn) _ (clockContinuousCDF O _ hd (e.noAtoms s))
    (e.left i) (r*b^4) r hr hL hs.shift hs.power
    ((bandSubset _ (hr.trans_le hL)).trans (e.location i).inside)
    hw a (ha.trans (by linarith only [show 0 ≤ B*r^3 by positivity]))
  have he := readoutBound O (e.smooth s) hd (e.location i) hm (e.band s i) hr hL
    (by positivity) (absSign _) (hs.small hg.2)
  rw [show signVal (s i)*(1/b^11)*(r*b^4)^3 = signVal (s i)*b*r^3 by field_simp] at he
  refine he.trans ((add_le_add hu le_rfl).trans ?_)
  have hpow : (r*b^4)^2*M^2*(1/b^11)*r = M^2*r^3/b^3 := by field_simp
  rw [hpow,add_mul]
  exact add_le_add le_rfl (div_le_self (by positivity) (one_le_pow₀ hs.large))

def testConstant (β B M C Z : ℝ) :=
  2*(C+M^2) + M*B*clockConstant β Z (B+2*M)

theorem boundedParameter (e : Cells O n B (r*b^4) (1/b^11))
    (hn : 2 ≤ O.N) (hρ : 0 < O.ρ) (hM : halfScale O = O.β^2/(2*r^3))
    (hm : ShapeBound M) (hB : 0 < B) (hz : 0 < Z)
    (hp : Scalar.ProjectionBound O.β (3*B) C) (hs : Scales B M C Z r b)
    (hg : ∀ s, Fintype.card (Fin n) <
      2*(Finset.univ.filter (e.good s (B*r^3) (Z*(r/b^3)^2))).card) :
    b*(2*shapeEnergy) ≤ testConstant O.β B M C Z := by
  obtain ⟨s,i,hs₁,hs₂⟩ := goodEdge (fun s => e.good s (B*r^3) (Z*(r/b^3)^2)) hg
  let t := flipSign i s
  have hr := hs.radius
  have hb := zero_lt_one.trans_le hs.large
  have hu := hm.pos
  have hh := e.adjacent hB (by positivity) (by positivity) hm hs.amplitude s i
  have hclock := localChange hρ hM hr hs.large (by positivity) hz hh hs₂.2 hs₁.2
  have hL : r ≤ r*b^4 := le_mul_of_one_le_right hr.le (one_le_pow₀ hs.large)
  have ht := (readoutChange O (e.smooth t) (e.smooth s) hρ (e.location i)
    hB.le hm hr hL (hs.small hs₂.2) (hs.small hs₁.2)).trans
      (mul_le_mul_of_nonneg_left hclock (by positivity))
  let X (v : Fin n → Bool) := readout O (e.smooth v) e.base (e.left i) (r*b^4)
  have he : |X t-X s| ≤ M*B*clockConstant O.β Z (B+2*M)*r^3 :=
    ht.trans_eq (by field_simp)
  have h1 := abs_le.mp (decode e hn hρ hm hB hp hs hs₁)
  have h2 := abs_le.mp (decode e hn hρ hm hB hp hs hs₂)
  have he' := abs_le.mp he
  apply le_of_mul_le_mul_right _ (pow_pos hr 3)
  unfold testConstant
  unfold X t at he'
  cases ha : s i <;> simp only [signVal,flipSign,ite_true,ha,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false] at h1 h2 <;> linarith only [h1.1,h1.2,h2.1,h2.2,he'.1,he'.2]

theorem experimentsBound (sec : FixedTrialSecantStatement) (pos : QuantileTangentFloorStatement)
    (e : Experiments O K B r b) (hn : 2 ≤ O.N) (hβ : 1 < O.β)
    (hρ : O.ρ ∈ Ioo (0:ℝ) 1) (hM : halfScale O = O.β^2/(2*r^3))
    (hm : ShapeBound M) (hB : 0 < B) (hk : 0 ≤ K)
    (hp : Scalar.ProjectionBound O.β (3*B) C) (hs : Scales B M C (localBudget B K) r b)
    (hgap : fieldMinimum O.N O.β 1 O.s - fieldMinimum O.N O.β 0 O.s ≤ 2*(O.ρ*(r/b^3)^2)) :
    b*(2*shapeEnergy) ≤ testConstant O.β B M C (localBudget B K) := by
  apply boundedParameter e.cells hn hρ.1 hM hm hB (localBudget_pos hB hk) hp hs
  intro s
  have hd := forcedSmall sec pos (atProfile O (e.raw s)) (e.cells.smooth s) hn hβ hρ
    (sq_nonneg _) hk hgap (e.price s) (e.move s)
  have hr := hs.radius
  have hb := zero_lt_one.trans_le hs.large
  exact e.cells.majority hρ.1 s hB hk (by positivity) hd (e.single s hd)

theorem smallRadius : Tendsto radius atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/5:ℝ))).comp tendsto_natCast_atTop_atTop

theorem scalesEventually (hb : 1 ≤ b) (hz : 8*Z < b^2) (B M C : ℝ) :
    ∀ᶠ n : ℕ in atTop, Scales B M C Z (radius n) b := by
  have hL : Tendsto (fun n => radius n * b^4) atTop (nhds 0) := by
    simpa using smallRadius.mul_const (b^4)
  have hu : Tendsto (fun n => C*(radius n*b^4)) atTop (nhds 0) := by
    simpa using hL.const_mul C
  have hv : Tendsto (fun n => radius n*b^16) atTop (nhds 0) := by
    simpa using smallRadius.mul_const (b^16)
  have hw : Tendsto (fun n => (B+2*M)^2*(1/b^11)*(radius n*b^4)) atTop (nhds 0) := by
    simpa only [mul_zero] using hL.const_mul ((B+2*M)^2*(1/b^11))
  filter_upwards [eventually_gt_atTop (0:ℕ),hu.eventually_lt_const zero_lt_one,
    hv.eventually_lt_const zero_lt_one,hw.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)]
    with n hn h1 h2 h3
  have hr := radius_pos hn
  refine ⟨hr,hb,hz,h1.le,?_,h3.le⟩
  exact (le_of_eq (by ring : (radius n*b^4)^4 = (radius n*b^16)*radius n^3)).trans
    (mul_le_of_le_one_left (by positivity) h2.le)

def endpointDifference (n : ℕ) (β t : ℝ) : ℝ :=
  fieldMinimum n β 1 (t/β) - fieldMinimum n β 0 (t/β)

theorem lowerEndpoints (sec : FixedTrialSecantStatement) (pos : QuantileTangentFloorStatement)
    (hβ : 1 < β) (h : LowerExperiments β) (U : ℝ) :
    ∃ b : ℝ, U ≤ b ∧ 1 ≤ b ∧ ∀ᶠ n : ℕ in atTop,
      2*radius n^4/b^6 < endpointDifference n β (radius n^4/b^10) := by
  obtain ⟨b₀,K,B,hk,hB,hE⟩ := h
  obtain ⟨M,hm⟩ := shapeBound
  obtain ⟨C,_,hp⟩ := Scalar.oneProfile hβ (show 0 ≤ 3*B by positivity) hm
  let Z := localBudget B K
  let W := testConstant β B M C Z
  obtain ⟨b,hb⟩ := exists_gt (max (max b₀ U) (max 1 (max (8*Z) (W/(2*shapeEnergy)))))
  simp only [max_lt_iff] at hb
  have hb1 := hb.2.1.le
  have hz := hb.2.2.1.trans_le (show b ≤ b^2 by nlinarith)
  have hw := (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) shapeEnergy_pos)).mp hb.2.2.2
  refine ⟨b,hb.1.2.le,hb1,?_⟩
  filter_upwards [hE b hb.1.1.le hb1,scalesEventually hb1 hz B M C,eventually_ge_atTop 2]
    with n he hs hn
  obtain ⟨O,hN,hβ',hR,hS,⟨e⟩⟩ := he
  have hρ : O.ρ ∈ Ioo (0:ℝ) 1 := by
    rw [hR]
    have hr := hs.radius
    have ht : radius n < 1 := Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (show 1 < n by omega)) (by norm_num)
    exact ⟨by positivity,pow_lt_one₀ hr.le ht (by decide)⟩
  have hM : halfScale O = O.β^2/(2*radius n^3) := by
    rw [← hN]
    exact halfScale_radius O (hN.symm ▸ hR)
  by_contra! hgap
  apply hw.not_ge
  unfold W
  rw [← hβ']
  apply experimentsBound sec pos e (hN.symm ▸ hn) (hβ'.symm ▸ hβ) hρ hM hm hB hk
    (hβ'.symm ▸ hp) hs
  unfold endpointDifference at hgap
  rw [hN,hβ',hR,hS]
  exact hgap.trans_eq (by ring)

end
end SKSharp
