module
public import SX.Long.Statements.TaylorCubic

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter

private theorem abs_list_sum_le' {α : Type} (f : α → ℝ) (B : ℝ) :
    ∀ L : List α, (∀ x ∈ L, |f x| ≤ B) → |(L.map f).sum| ≤ (L.length : ℝ) * B
  | [], _ => by simp
  | x :: xs, h => by
    have hx : |f x| ≤ B := h x (by simp)
    have hxs := abs_list_sum_le' f B xs (fun y hy => h y (by simp [hy]))
    have hsplit : ((x :: xs).map f).sum = f x + (xs.map f).sum := by simp
    rw [hsplit, List.length_cons]
    calc |f x + (xs.map f).sum| ≤ |f x| + |(xs.map f).sum| := abs_add_le _ _
      _ ≤ B + (xs.length : ℝ) * B := add_le_add hx hxs
      _ = (((xs.length + 1 : ℕ)) : ℝ) * B := by push_cast; ring

private theorem law_finite' (d : SKSharp.Long.Row) :
    IsFiniteMeasure (SKSharp.Long.Taylor.Law d) := by
  unfold SKSharp.Long.Taylor.Law SKUpper.freeMeasure
  infer_instance

private theorem bm_facts' (d : SKSharp.Long.Row) (t : ℝ)
    (hBase : SKSharp.Long.Taylor.Base d) (hMom : SKSharp.Long.Taylor.Moments d t)
    (z : LongList) :
    0 < d.H ∧ 0 ≤ SKSharp.Long.Taylor.basicMass d 3 z := by
  refine ⟨hBase.signs.2.2.2.1, ?_⟩
  unfold SKSharp.Long.Taylor.basicMass
  have hM : 0 < d.M := hBase.signs.1
  have h1 := (hMom.bound 3).2 z.1
  have h2 := (hMom.bound 3).2 z.2
  have h0 : 0 ≤ 1 / d.M := div_nonneg zero_le_one hM.le
  linarith [h1.1, h2.1]

private theorem pr_bound' (d : SKSharp.Long.Row) (t : ℝ) (ht1 : 1 ≤ t)
    (hSlots : SKSharp.Long.Taylor.SlotsStatement)
    (z : LongList)
    (hH : 0 < d.H) (hbm : 0 ≤ SKSharp.Long.Taylor.basicMass d 3 z)
    (hW : SKSharp.Long.Taylor.Weight d (t^3))
    (hPan : SKSharp.Long.Taylor.Panels d) (hAss : SKSharp.Long.Taylor.Assignments d)
    (hPW : SKSharp.Long.Taylor.Pointwise d (t^5))
    (hz : SKSharp.Long.Taylor.Strict d z)
    (S : Finset ℕ) (hS : S.card = 3) :
    |SKSharp.Heat.Sites.productResponse d.D d.ht.1 d.Q (SKSharp.Long.Taylor.seed d z)
        (SKSharp.Heat.Sites.pair SKSharp.Long.Taylor.a SKSharp.Long.Taylor.b)
        (SKSharp.Long.Taylor.oldTree d z) S|
      ≤ 36^6 * (t^23 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z)) := by
  have hB : 0 ≤ t^23 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z) :=
    mul_nonneg (pow_nonneg (by linarith) _) (mul_nonneg hH.le hbm)
  have hC : 0 ≤ t^5 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z) :=
    mul_nonneg (pow_nonneg (by linarith) _) (mul_nonneg hH.le hbm)
  obtain ⟨l, hT, hlen, hlit, hreg⟩ := hPan z hz S hS
  have hterm : ∀ r ∈ SKSharp.Long.Taylor.forest d z l,
      |SKSharp.Heat.Placement.integrateSlots (SKSharp.Long.Taylor.Law d)
        (SKSharp.Long.Taylor.panel d z S r) r.freeSlots id|
        ≤ t^23 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z) := by
    intro r hr
    obtain ⟨hnd, hlen6, hAE⟩ := hAss z hz S hS l hT r hr
    have hAE' := SKSharp.Heat.Placement.SlotsAE.mono r.freeSlots id hAE
      (Q := fun τ => |SKSharp.Long.Taylor.panel d z S r τ| ≤
        (t^5 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z)) *
          (r.freeSlots.map (fun u => SKSharp.Long.Taylor.weight d (τ u))).prod)
      (fun τ hτ => hPW z hz S hS l hT r hr τ hτ)
    have hnn : ∀ x, 0 ≤ SKSharp.Long.Taylor.weight d x := fun x =>
      le_trans zero_le_one (hW.one x)
    have hint0 : 0 ≤ ∫ x, SKSharp.Long.Taylor.weight d x ∂(SKSharp.Long.Taylor.Law d) :=
      integral_nonneg hnn
    have hSl := hSlots (SKSharp.Long.Taylor.Law d) (law_finite' d)
      (SKSharp.Long.Taylor.weight d) hW.int hnn
      (SKSharp.Long.Taylor.panel d z S r) (hreg r hr)
      (t^5 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z)) hC
      r.freeSlots hnd id hAE'
    have hpow : (∫ x, SKSharp.Long.Taylor.weight d x ∂(SKSharp.Long.Taylor.Law d)) ^
        r.freeSlots.length ≤ (t^3)^6 :=
      calc (∫ x, SKSharp.Long.Taylor.weight d x ∂(SKSharp.Long.Taylor.Law d)) ^
            r.freeSlots.length
          ≤ (t^3) ^ r.freeSlots.length := pow_le_pow_left₀ hint0 hW.price _
        _ ≤ (t^3)^6 := pow_le_pow_right₀ (one_le_pow₀ (by linarith)) hlen6
    calc _ ≤ (t^5 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z)) *
          (∫ x, SKSharp.Long.Taylor.weight d x ∂(SKSharp.Long.Taylor.Law d)) ^
            r.freeSlots.length := hSl
      _ ≤ (t^5 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z)) * (t^3)^6 :=
          mul_le_mul_of_nonneg_left hpow hC
      _ = t^23 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z) := by ring
  have hsum := abs_list_sum_le' (fun r => SKSharp.Heat.Placement.integrateSlots
      (SKSharp.Long.Taylor.Law d) (SKSharp.Long.Taylor.panel d z S r) r.freeSlots id)
    (t^23 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z)) (SKSharp.Long.Taylor.forest d z l) hterm
  have hlenR : ((SKSharp.Long.Taylor.forest d z l).length : ℝ) ≤ 36^6 := by
    exact_mod_cast hlen
  have hlit' : SKSharp.Heat.Sites.productResponse d.D d.ht.1 d.Q (SKSharp.Long.Taylor.seed d z)
        (SKSharp.Heat.Sites.pair SKSharp.Long.Taylor.a SKSharp.Long.Taylor.b)
        (SKSharp.Long.Taylor.oldTree d z) S =
      ((SKSharp.Long.Taylor.forest d z l).map (fun r => SKSharp.Heat.Placement.integrateSlots
        (SKSharp.Long.Taylor.Law d) (SKSharp.Long.Taylor.panel d z S r) r.freeSlots id)).sum :=
    hlit
  rw [hlit']
  calc _ ≤ _ := hsum
    _ ≤ 36^6 * (t^23 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z)) :=
        mul_le_mul_of_nonneg_right hlenR hB

private theorem cubic_bound' (d : SKSharp.Long.Row) (t β : ℝ) (ht1 : 1 ≤ t)
    (hdβ : d.β = β) (hthr : 36^6 * β^6 ≤ t)
    (hSlots : SKSharp.Long.Taylor.SlotsStatement)
    (z : LongList)
    (hH : 0 < d.H) (hbm : 0 ≤ SKSharp.Long.Taylor.basicMass d 3 z)
    (hW : SKSharp.Long.Taylor.Weight d (t^3))
    (hPan : SKSharp.Long.Taylor.Panels d) (hAss : SKSharp.Long.Taylor.Assignments d)
    (hPW : SKSharp.Long.Taylor.Pointwise d (t^5))
    (hz : SKSharp.Long.Taylor.Strict d z) :
    |SKSharp.Heat.Sites.combCubic d.D d.ht.1 d.Q SKSharp.Long.Taylor.a SKSharp.Long.Taylor.b
        (SKSharp.Long.Taylor.seed d z) (SKSharp.Long.Taylor.oldTree d z) SKSharp.Long.pool|
      ≤ t^24 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z) := by
  have hQβ : d.Q.beta = β := by
    show d.D.β = β
    rw [d.hDB, hdβ]
  have hα0 : 0 ≤ d.Q.alpha := d.Q.alpha_pos.le
  have hαle : d.Q.alpha ≤ β^2 := by
    have h := SKSharp.Heat.Sites.alpha_le d.Q
    rw [hQβ] at h
    exact h
  have hcard : ∀ S ∈ (SKSharp.Long.pool).powersetCard 3,
      |(d.Q.alpha/2)^S.card * SKSharp.Heat.Sites.productResponse d.D d.ht.1 d.Q
          (SKSharp.Long.Taylor.seed d z)
          (SKSharp.Heat.Sites.pair SKSharp.Long.Taylor.a SKSharp.Long.Taylor.b)
          (SKSharp.Long.Taylor.oldTree d z) S|
        ≤ (β^2/2)^3 * (36^6 * (t^23 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z))) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [abs_mul, abs_of_nonneg (pow_nonneg (div_nonneg hα0 (by norm_num)) _), hS.2]
    exact mul_le_mul (pow_le_pow_left₀ (div_nonneg hα0 (by norm_num)) (by linarith) 3)
      (pr_bound' d t ht1 hSlots z hH hbm hW hPan hAss hPW hz S hS.2)
      (abs_nonneg _) (by positivity)
  have hpa := SKSharp.Cavity.abs_poolAverage_le SKSharp.Long.pool (j := 3)
    (by simp [SKSharp.Long.pool]) hcard
  have hBd : 0 ≤ d.H * SKSharp.Long.Taylor.basicMass d 3 z := mul_nonneg hH.le hbm
  have hpos : 0 ≤ t^23 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z) :=
    mul_nonneg (pow_nonneg (by linarith) _) hBd
  have key : (β^2/2)^3 * (36^6 * (t^23 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z))) / 6
      ≤ t^24 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z) := by
    have e : (β^2/2)^3 * (36^6 * (t^23 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z))) / 6 =
        (36^6 * β^6) * (t^23 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z)) / 48 := by ring
    rw [e]
    have h1 : (36^6 * β^6) * (t^23 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z)) ≤
        t * (t^23 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z)) :=
      mul_le_mul_of_nonneg_right hthr hpos
    have e2 : t * (t^23 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z)) =
        t^24 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z) := by ring
    have hnn : 0 ≤ t^24 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z) := by
      rw [← e2]; exact mul_nonneg (by linarith) hpos
    linarith
  unfold SKSharp.Heat.Sites.combCubic SKSharp.Heat.Sites.combTaylorTerm
  rw [abs_div]
  have h6 : |((Nat.factorial 3 : ℕ) : ℝ)| = 6 := by norm_num [Nat.factorial]
  rw [h6]
  exact (div_le_div_of_nonneg_right hpa (by norm_num)).trans key

private theorem term6_eq' (d : SKSharp.Long.Row) (z : LongList)
    (hz : SKSharp.Long.Taylor.Strict d z) :
    d.term 6 z = SKSharp.Heat.Sites.combCubic d.D d.ht.1 d.Q SKSharp.Long.Taylor.a
      SKSharp.Long.Taylor.b (SKSharp.Long.Taylor.seed d z) (SKSharp.Long.Taylor.oldTree d z)
      SKSharp.Long.pool := by
  have hx : (SKSharp.Long.args d.D d.H z).1 ∈ SKSharp.jointDomain d.D 1 (· < ·) := by
    have hts : List.ofFn (fun _ : Fin 1 => z.2) ++ [z.1] = [z.2, z.1] := by simp
    show List.Pairwise (· < ·) (List.ofFn (fun _ : Fin 1 => z.2) ++ [z.1]) ∧
      ∀ p ∈ (List.ofFn (fun _ : Fin 1 => z.2) ++ [z.1]),
        p ∈ Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport d.D
    rw [hts]
    refine ⟨List.pairwise_pair.2 hz.1, ?_⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hz.2.2.1
    · exact hz.2.1
  exact congrFun (d.strict _ hx _) 6

public theorem TaylorCubic : SKSharp.Long.Taylor.CubicStatement := by
  intro hSlots
  unfold SKSharp.Long.Across
  intro β _hβ _K _R _hR
  refine ⟨max 1 (36^6 * β^6), 0, le_max_left _ _, le_rfl,
    Filter.Eventually.of_forall fun n d hdβ _ _ _ t ht => ?_⟩
  rw [Real.rpow_zero, mul_one] at ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have hthr : 36^6 * β^6 ≤ t := le_trans (le_max_right _ _) ht
  intro hBase hMom hPan hAss hW hPW z hz
  have hfacts := bm_facts' d t hBase hMom z
  show |d.term 6 z| ≤ t^24 * (d.H * SKSharp.Long.Taylor.basicMass d 3 z)
  rw [term6_eq' d z hz]
  exact cubic_bound' d t β ht1 hdβ hthr hSlots z hfacts.1 hfacts.2 hW hPan hAss hPW hz

end SKSharp.Long.Proofs
