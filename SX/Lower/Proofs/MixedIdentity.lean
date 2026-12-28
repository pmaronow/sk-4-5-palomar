module
public import SX.Lower.Statements.Mixed

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp SKSharp.Low SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.Cavity
open scoped Classical Topology ENNReal

private lemma lwPoolSmul (K : Finset ℕ) (j : ℕ) (c : ℝ) (f : Finset ℕ → ℝ) :
    poolAverage K j (fun A => c * f A) = c * poolAverage K j f := by
  unfold poolAverage
  rw [← Finset.mul_sum]
  ring

private lemma lwPoolAffine (K : Finset ℕ) {j : ℕ} (hj : j ≤ K.card) (w c : ℝ)
    (f : Finset ℕ → ℝ) :
    poolAverage K j (fun A => w + c * f A) = w + c * poolAverage K j f := by
  have hpos : ((K.card.choose j : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hj).ne'
  have hinv : ((K.card.choose j : ℕ) : ℝ)⁻¹ * ((K.card.choose j : ℕ) : ℝ) = 1 :=
    inv_mul_cancel₀ hpos
  unfold poolAverage
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_powersetCard, nsmul_eq_mul]
  linear_combination w * hinv

private lemma lwPoolCongr (K : Finset ℕ) (j : ℕ) (f g : Finset ℕ → ℝ)
    (h : ∀ S ∈ K.powersetCard j, f S = g S) : poolAverage K j f = poolAverage K j g := by
  unfold poolAverage
  rw [Finset.sum_congr rfl h]

private lemma lwJointPastFst {j : ℕ} (u : Fin j → Level) :
    (jointPast u).map Prod.fst = List.ofFn u := by
  unfold jointPast
  rw [List.map_ofFn]
  all_goals rfl

private lemma lwDomSplit {D : Trial} {j : ℕ} {u : Fin j → Level} {p : Level}
    (h : (u, p) ∈ jointDomain D j (· < ·)) :
    (List.ofFn u ++ [p]).Pairwise (· < ·) ∧
      ∀ c ∈ List.ofFn u ++ [p], c ∈ Set.Ioo (0:Level) 1 := by
  obtain ⟨hpw, hmem⟩ := h
  exact ⟨hpw, fun c hc => (hmem c hc).1⟩

private lemma lwStrictOfDom {D : Trial} {j : ℕ} {u : Fin j → Level} {p : Level}
    (h : (u, p) ∈ jointDomain D j (· < ·)) : StrictAt 0 (jointTree (u, p)) := by
  obtain ⟨hpw, hpos⟩ := lwDomSplit h
  show StrictAt (0:Level)
    (combTree (Sum.inl ((none : Option (Fin j)), false)) (Sum.inl ((none : Option (Fin j)), true))
      p (jointPast u))
  rw [comb_order, lwJointPastFst]
  exact List.pairwise_cons.mpr ⟨fun c hc => (hpos c hc).1, hpw⟩

private lemma lwPairIdentity {P : Parameters} (mo : SKSharp.MixedOrdersStatement)
    (hse : SKSharp.StrictExpansionStatement) (X : Sample P) (hC : X.Charts)
    (hS : X.MixSlope) (hR : X.MixRight) (s : History.Word) (hs : s.length ≤ X.d) (e : Bool)
    (x : ℝ) (hx : x ∈ X.region) (i j : ℕ) (hij : i ≠ j) :
    X.Q.alpha ^ 2 / 8 * (combGateResponse X.D X.ht.1 X.Q ((none : Option (Fin s.length)), false)
        ((none : Option (Fin s.length)), true) (X.test s x)
        (jointTree (X.times s e x)) (X.mark s e x) i j false true +
      combGateResponse X.D X.ht.1 X.Q ((none : Option (Fin s.length)), false)
        ((none : Option (Fin s.length)), true) (X.test s x)
        (jointTree (X.times s e x)) (X.mark s e x) i j true false) =
    blend X.D * X.width s * X.slope s e x +
      X.Q.alpha ^ 2 / 8 * (X.mixOrder s e x i j + X.mixOrder s e x j i) := by
  have hdepth : depth s ≤ X.d := by
    unfold depth
    omega
  have hdom : (X.past s x, X.mark s e x) ∈ jointDomain X.D s.length (· < ·) :=
    hC.strict s hdepth e x hx
  have hN : X.D.N = X.n - 1 + 1 := by
    have := X.hn
    rw [X.hN]
    omega
  have hm : 0 < X.n - 1 := by
    have := X.hn
    omega
  have hcast := hC.cast s x
  have hstr := lwStrictOfDom hdom
  have hlab := (hse X.D (X.n - 1) hm hN X.ht X.hc X.mass s.length 3 (Finset.range 4) le_rfl
    (by simp) (X.past s x, X.mark s e x) hdom (fun _ => 0) (X.atSize (X.n - 1 + 1) s x)
    (X.test s x) hcast.1 hcast.2 (hC.ignore s x)).2.2.1
  have hp : X.mark s e x < 1 := ((lwDomSplit hdom).2 (X.mark s e x) (by simp)).2
  have hRcond : ∀ f g : JointName s.length → Configuration X.D.N,
      (∀ z ∈ mixSide s, f z = g z) → (X.test s x) f = (X.test s x) g := by
    intro f g hfg
    apply hC.ignore s x f g
    intro o h1 h2
    apply hfg
    unfold mixSide
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases o with ⟨_ | k, b⟩
    · cases b
      · exact absurd rfl h1
      · exact absurd rfl h2
    · rfl
  have hmo := mo X.D (X.n - 1) hm hN X.ht X.hc X.mass (JointName s.length) (X.test s x)
    ((none : Option (Fin s.length)), false) ((none : Option (Fin s.length)), true) (by simp)
    (hC.ignore s x) (jointPast (X.past s x)) (X.mark s e x) hp hstr hlab (mixSide s) hRcond i j hij
  obtain ⟨K, K', hK, -, -, hid⟩ := hmo
  have hA1 : jointMixedError X.D X.ht.1 (X.test s x) ((none : Option (Fin s.length)), false)
      ((none : Option (Fin s.length)), true) (jointPast (X.past s x)) (X.mark s e x) (mixSide s)
      i j K = X.mixOrder s e x i j :=
    (hR s hs e x hx i j hij).2.2 K (fun q => (hK q).1)
  have hA2 : jointMixedError X.D X.ht.1 (X.test s x) ((none : Option (Fin s.length)), false)
      ((none : Option (Fin s.length)), true) (jointPast (X.past s x)) (X.mark s e x) (mixSide s)
      j i K' = X.mixOrder s e x j i :=
    (hR s hs e x hx j i (Ne.symm hij)).2.2 K' (fun q => (hK q).2)
  have hZ : jointSlope X.D X.ht.1 X.Q (X.mixJ s e x) (mixMoving s false) (mixMoving s true)
      (jointAugment (jointPast (X.past s x)) (X.mark s e x)) (X.mark s e x) =
      X.width s * X.slope s e x :=
    (hS s hs e).2 x hx
  have hid' : X.Q.alpha ^ 2 / 8 * (combGateResponse X.D X.ht.1 X.Q
        ((none : Option (Fin s.length)), false) ((none : Option (Fin s.length)), true)
        (X.test s x) (jointTree (X.times s e x)) (X.mark s e x) i j false true +
      combGateResponse X.D X.ht.1 X.Q ((none : Option (Fin s.length)), false)
        ((none : Option (Fin s.length)), true) (X.test s x)
        (jointTree (X.times s e x)) (X.mark s e x) i j true false) =
      blend X.D * jointSlope X.D X.ht.1 X.Q (X.mixJ s e x) (mixMoving s false) (mixMoving s true)
          (jointAugment (jointPast (X.past s x)) (X.mark s e x)) (X.mark s e x) +
        X.Q.alpha ^ 2 / 8 * (jointMixedError X.D X.ht.1 (X.test s x)
          ((none : Option (Fin s.length)), false) ((none : Option (Fin s.length)), true)
          (jointPast (X.past s x)) (X.mark s e x) (mixSide s) i j K +
        jointMixedError X.D X.ht.1 (X.test s x) ((none : Option (Fin s.length)), false)
          ((none : Option (Fin s.length)), true) (jointPast (X.past s x)) (X.mark s e x)
          (mixSide s) j i K') :=
    hid
  rw [hZ, hA1, hA2] at hid'
  rw [hid']
  ring

private noncomputable def lwGsum {P : Parameters} (X : Sample P) (s : History.Word) (e : Bool)
    (x : ℝ) (A : Finset ℕ) : ℝ :=
  let i := combMark A
  let j := combMark (A.erase i)
  combGateResponse X.D X.ht.1 X.Q ((none : Option (Fin s.length)), false)
      ((none : Option (Fin s.length)), true) (X.test s x)
      (jointTree (X.times s e x)) (X.mark s e x) i j false true +
    combGateResponse X.D X.ht.1 X.Q ((none : Option (Fin s.length)), false)
      ((none : Option (Fin s.length)), true) (X.test s x)
      (jointTree (X.times s e x)) (X.mark s e x) i j true false

private noncomputable def lwOrd {P : Parameters} (X : Sample P) (s : History.Word) (e : Bool)
    (x : ℝ) (A : Finset ℕ) : ℝ :=
  let i := combMark A
  let j := combMark (A.erase i)
  X.mixOrder s e x i j + X.mixOrder s e x j i

public theorem MixedIdentity : SKSharp.Low.MixedIdentityStatement := by
  unfold SKSharp.Low.MixedIdentityStatement
  intro mo hse P X hC hS hR
  unfold SKSharp.Low.Sample.MixIdentity
  intro s hs e x hx
  have hj : (2:ℕ) ≤ (Finset.range 4).card := by simp
  have hpt : ∀ A ∈ (Finset.range 4).powersetCard 2,
      X.Q.alpha ^ 2 / 8 * lwGsum X s e x A =
        blend X.D * X.width s * X.slope s e x + X.Q.alpha ^ 2 / 8 * lwOrd X s e x A := by
    intro A hA
    have hc2 : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
    exact lwPairIdentity mo hse X hC hS hR s hs e x hx _ _ (combMark_pair hc2).1
  have h1 : X.mixed s e x = X.Q.alpha ^ 2 / 8 * poolAverage (Finset.range 4) 2 (lwGsum X s e x) -
      blend X.D * X.width s * X.slope s e x := rfl
  have h2 := lwPoolSmul (Finset.range 4) 2 (X.Q.alpha ^ 2 / 8) (lwGsum X s e x)
  have h3 := lwPoolCongr (Finset.range 4) 2 (fun A => X.Q.alpha ^ 2 / 8 * lwGsum X s e x A)
    (fun A => blend X.D * X.width s * X.slope s e x + X.Q.alpha ^ 2 / 8 * lwOrd X s e x A) hpt
  have h4 := lwPoolAffine (Finset.range 4) hj (blend X.D * X.width s * X.slope s e x)
    (X.Q.alpha ^ 2 / 8) (lwOrd X s e x)
  show X.mixed s e x = X.Q.alpha ^ 2 / 8 * poolAverage (Finset.range 4) 2 (lwOrd X s e x)
  linear_combination h1 - h2 + h3 + h4

end SKSharp.Lower.Proofs
