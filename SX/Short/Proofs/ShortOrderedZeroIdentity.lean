module
public import SX.Short.Statements.OrderedZero

namespace SKSharp.Short.Proofs

open MeasureTheory

private theorem lsum_identity {α ι : Type} [Fintype ι] (a b o : α → ℝ) (y y' : ι → α → ℝ)
    (L : List α) (h : ∀ R ∈ L, a R - b R = o R + ∑ i, (y i R - y' i R)) :
    (L.map a).sum - (L.map b).sum =
      (L.map o).sum + ∑ i, ((L.map (y i)).sum - (L.map (y' i)).sum) := by
  induction L with
  | nil => simp
  | cons R L ih =>
    have hR := h R (by simp)
    have hL := ih (fun S hS => h S (by simp [hS]))
    have hsum : ∑ i, ((y i R + (L.map (y i)).sum) - (y' i R + (L.map (y' i)).sum)) =
        ∑ i, (y i R - y' i R) + ∑ i, ((L.map (y i)).sum - (L.map (y' i)).sum) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [List.map_cons, List.sum_cons]
    rw [hsum]
    linarith

private theorem sTree_false (e : SKSharp.ShortOrderedFour) (U L R : SKSharp.ShortOrderedFour.Tree) :
    SKSharp.shortTwigTree (fun _ : Fin 1 => e.c.q) (0 : Fin 1) false U e.c.p L R =
      SKSharp.Heat.CompactTree.fork e.c.q
        (SKSharp.Heat.CompactForest.cons U
          (SKSharp.Heat.CompactForest.cons (SKSharp.Heat.CompactTree.twig (Sum.inl (some 0, true)))
            (SKSharp.Heat.CompactForest.cons
              (SKSharp.Heat.CompactTree.fork e.c.p
                (SKSharp.Heat.CompactForest.cons L
                  (SKSharp.Heat.CompactForest.cons R SKSharp.Heat.CompactForest.nil)))
              SKSharp.Heat.CompactForest.nil))) := by
  rfl

private theorem sTree_true (e : SKSharp.ShortOrderedFour) (U L R : SKSharp.ShortOrderedFour.Tree) :
    SKSharp.shortTwigTree (fun _ : Fin 1 => e.c.q) (0 : Fin 1) true U e.c.p L R =
      SKSharp.Heat.CompactTree.fork e.c.q
        (SKSharp.Heat.CompactForest.cons (SKSharp.Heat.CompactTree.twig (Sum.inl (some 0, false)))
          (SKSharp.Heat.CompactForest.cons U
            (SKSharp.Heat.CompactForest.cons
              (SKSharp.Heat.CompactTree.fork e.c.p
                (SKSharp.Heat.CompactForest.cons L
                  (SKSharp.Heat.CompactForest.cons R SKSharp.Heat.CompactForest.nil)))
              SKSharp.Heat.CompactForest.nil))) := by
  rfl

private theorem shape_eq (e : SKSharp.ShortOrderedFour) (s s' : Bool)
    (U L R U' L' R' : SKSharp.ShortOrderedFour.Tree)
    (hc : Multiset.card U.labels = 3) (hc' : Multiset.card U'.labels = 3)
    (h : SKSharp.shortTwigTree (fun _ : Fin 1 => e.c.q) (0 : Fin 1) s U e.c.p L R =
      SKSharp.shortTwigTree (fun _ : Fin 1 => e.c.q) (0 : Fin 1) s' U' e.c.p L' R') :
    s = s' ∧ U.labels = U'.labels ∧ L.labels = L'.labels ∧ R.labels = R'.labels := by
  cases s <;> cases s'
  · simp only [sTree_false, SKSharp.Heat.CompactTree.fork.injEq,
      SKSharp.Heat.CompactForest.cons.injEq, and_true, true_and] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exfalso
    simp only [sTree_false, sTree_true, SKSharp.Heat.CompactTree.fork.injEq,
      SKSharp.Heat.CompactForest.cons.injEq, and_true, true_and] at h
    have h1 := h.1
    rw [h1] at hc
    simp [SKSharp.Heat.CompactTree.twig, SKSharp.Heat.CompactTree.labels] at hc
  · exfalso
    simp only [sTree_false, sTree_true, SKSharp.Heat.CompactTree.fork.injEq,
      SKSharp.Heat.CompactForest.cons.injEq, and_true, true_and] at h
    have h1 := h.1
    rw [← h1] at hc'
    simp [SKSharp.Heat.CompactTree.twig, SKSharp.Heat.CompactTree.labels] at hc'
  · simp only [sTree_true, SKSharp.Heat.CompactTree.fork.injEq,
      SKSharp.Heat.CompactForest.cons.injEq, and_true, true_and] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem cons_head_eq {α : Type} (a b : α) (T : Multiset α)
    (h : Multiset.cons a T = Multiset.cons b T) (ha : a ∉ T) : a = b := by
  have hm : a ∈ Multiset.cons b T := by
    rw [← h]
    simp
  rcases Multiset.mem_cons.1 hm with h1 | h1
  · exact h1
  · exact absurd h1 ha

private theorem ordinary_iff (e : SKSharp.ShortOrderedFour) (R : SKSharp.ShortOrderedRoute) :
    e.ordinary R ↔ (R ∈ e.c.panels ∧ e.c.active R (Finset.range 2) ∧ ¬ e.special R) :=
  Iff.rfl

private theorem special_iff (e : SKSharp.ShortOrderedFour) (R : SKSharp.ShortOrderedRoute) :
    e.special R ↔ ∃ l, e.same l R.tree :=
  Iff.rfl

private theorem same_unique (e : SKSharp.ShortOrderedFour) {l l' : SKSharp.ShortOrderedFour.args}
    {V : SKSharp.ShortOrderedFour.Tree} (h : e.same l V) (h' : e.same l' V) : l = l' := by
  obtain ⟨s, sw, ex, ey⟩ := l
  obtain ⟨s', sw', ex', ey'⟩ := l'
  obtain ⟨U, L, R, hU, hL, hR, hV⟩ := h
  obtain ⟨U', L', R', hU', hL', hR', hV'⟩ := h'
  have hV2 : SKSharp.shortTwigTree (fun _ : Fin 1 => e.c.q) (0 : Fin 1) s U e.c.p L R =
      SKSharp.shortTwigTree (fun _ : Fin 1 => e.c.q) (0 : Fin 1) s' U' e.c.p L' R' :=
    hV.symm.trans hV'
  have hc : Multiset.card U.labels = 3 := by rw [hU]; simp
  have hc' : Multiset.card U'.labels = 3 := by rw [hU']; simp
  obtain ⟨hss, hUl, hLl, -⟩ := shape_eq e s s' U L R U' L' R' hc hc' hV2
  have hU1 : U.labels = Multiset.cons (Sum.inl (some 0, s))
      (Multiset.cons (SKSharp.Heat.MarkedNames.mark e.i ex)
        (Multiset.cons (SKSharp.Heat.MarkedNames.mark e.j ey) 0)) := hU
  have hU2 : U'.labels = Multiset.cons (Sum.inl (some 0, s'))
      (Multiset.cons (SKSharp.Heat.MarkedNames.mark e.i ex')
        (Multiset.cons (SKSharp.Heat.MarkedNames.mark e.j ey') 0)) := hU'
  have hx : SKSharp.Heat.MarkedNames.mark e.i ex ∈ U.labels := by
    rw [hU1]; simp
  have hy : SKSharp.Heat.MarkedNames.mark e.j ey ∈ U.labels := by
    rw [hU1]; simp
  rw [hUl, hU2] at hx hy
  have hex : ex = ex' := by
    simpa [SKSharp.Heat.MarkedNames.mark, e.neq] using hx
  have hey : ey = ey' := by
    simpa [SKSharp.Heat.MarkedNames.mark, e.neq, Ne.symm e.neq] using hy
  have hlft := hL.symm.trans (hLl.trans hL')
  have hAB := cons_head_eq _ _ _ hlft (by
    intro hm
    cases sw <;> simp [SKSharp.Twig.Arm.left,
      SKSharp.Heat.MarkedNames.mark] at hm)
  subst hex
  subst hey
  have hsw : sw = sw' := by
    revert hAB
    cases sw <;> cases sw' <;>
      simp [SKSharp.Twig.Arm.left,
        SKSharp.Heat.MarkedNames.mark, e.neq, Ne.symm e.neq]
  subst hsw
  subst hss
  rfl

public theorem ShortOrderedZeroIdentity : SKSharp.ShortOrderedZeroIdentityStatement := by
  intro s n d e hZ hF
  have hZ0 := hZ false
  have hZ1 := hZ true
  have hFall : ∀ᵐ z ∂d.χ, ∀ (l : SKSharp.ShortOrderedFour.args) (b : Bool),
      d.fiber e l b z = d.twig e l b z := by
    rw [ae_all_iff]
    intro l
    rw [ae_all_iff]
    intro b
    exact hF l b
  have hF0 : SKSharp.shortOrderedEnd false = Prod.snd := funext fun _ => rfl
  have hT0 : SKSharp.shortOrderedEnd true = Prod.fst := funext fun _ => rfl
  have key : ∀ z, d.routeSum e false z - d.routeSum e true z =
      d.ordinarySum e z + ∑ l : SKSharp.ShortOrderedFour.args,
        (d.fiber e l false z - d.fiber e l true z) := by
    intro z
    unfold SKSharp.ShortOrderedData.routeSum SKSharp.ShortOrderedData.ordinarySum
      SKSharp.ShortOrderedData.fiber
    apply lsum_identity
    intro R hR
    try dsimp only
    by_cases hA : e.c.active R (Finset.range 2)
    · by_cases hS : e.special R
      · obtain ⟨l0, hl0⟩ := hS
        have hO : ¬ e.ordinary R := fun h => ((ordinary_iff e R).1 h).2.2 ((special_iff e R).2 ⟨l0, hl0⟩)
        rw [Finset.sum_eq_single l0]
        · simp [hA, hO, hl0]
        · intro l _ hl
          have hn : ¬ e.same l R.tree := fun h => hl (same_unique e h hl0)
          simp [hn]
        · intro h
          exact absurd (Finset.mem_univ l0) h
      · have hO : e.ordinary R := (ordinary_iff e R).2 ⟨hR, hA, hS⟩
        have hn : ∀ l, ¬ e.same l R.tree := fun l h => hS ((special_iff e R).2 ⟨l, h⟩)
        simp [hA, hO, hn, SKSharp.ShortOrderedData.diff, hF0, hT0]
    · have hO : ¬ e.ordinary R := fun h => hA ((ordinary_iff e R).1 h).2.1
      simp [hA, hO]
  filter_upwards [hZ0, hZ1, hFall] with z h0 h1 hf
  have hsum : ∑ l : SKSharp.ShortOrderedFour.args, (d.fiber e l false z - d.fiber e l true z) =
      ∑ l : SKSharp.ShortOrderedFour.args, SKSharp.shortOrderedDiff (d.twig e l) z := by
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hf l false, hf l true, SKSharp.shortOrderedDiff]
  have h0' : d.R 3 false z = d.Q.alpha ^ 2 / 8 * d.routeSum e false z := h0
  have h1' : d.R 3 true z = d.Q.alpha ^ 2 / 8 * d.routeSum e true z := h1
  have hR : d.R 3 false z - d.R 3 true z =
      d.Q.alpha ^ 2 / 8 * (d.routeSum e false z - d.routeSum e true z) := by
    rw [h0', h1']
    ring
  show d.R 3 false z - d.R 3 true z =
    d.Q.alpha ^ 2 / 8 * (d.ordinarySum e z +
      ∑ l : SKSharp.ShortOrderedFour.args, SKSharp.shortOrderedDiff (d.twig e l) z)
  rw [hR, key z, hsum]

end SKSharp.Short.Proofs
