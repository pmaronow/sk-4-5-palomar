module
public import SX.Short.Statements.ShiftGroups

namespace SKSharp.Short.Proofs

open scoped Classical

open SKSharp.Heat.MarkedNames (mark)

private theorem spine_inj {h : ℕ} (τ : Fin h → SKSharp.Heat.ClockLevel)
    (c c' : Fin h → Bool → SKSharp.Twig.Tree h) (T T' : SKSharp.Twig.Tree h)
    (xs : List (Fin h)) :
    xs.foldr (fun i S => SKSharp.Heat.CompactTree.fork (τ i)
        (.cons (c i false) (.cons (c i true) (.cons S .nil)))) T =
      xs.foldr (fun i S => SKSharp.Heat.CompactTree.fork (τ i)
        (.cons (c' i false) (.cons (c' i true) (.cons S .nil)))) T' →
    T = T' ∧ ∀ i ∈ xs, ∀ b, c i b = c' i b := by
  induction xs with
  | nil => intro heq; exact ⟨heq, by simp⟩
  | cons i xs ih =>
    intro heq
    simp only [List.foldr_cons, SKSharp.Heat.CompactTree.fork.injEq,
      SKSharp.Heat.CompactForest.cons.injEq, true_and, and_true] at heq
    obtain ⟨hf, ht, hrest⟩ := heq
    obtain ⟨hT, hc⟩ := ih hrest
    refine ⟨hT, fun j hj b => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj'
    · cases b
      · exact hf
      · exact ht
    · exact hc j hj' b

private theorem mark_inj {O : Type} {i j : ℕ} {b c : Bool}
    (e : (mark (O := O) i b : SKSharp.Heat.MarkedNames.Name O) = mark j c) :
    i = j ∧ b = c := by
  simpa [mark] using e

private theorem same_unique {h : ℕ} (i j : ℕ) (hd : i ≠ j)
    (τ : Fin h → SKSharp.Heat.ClockLevel) (p : SKSharp.Heat.ClockLevel)
    (s s' : Fin h) (sd sd' sw sw' ex ex' ey ey' : Bool)
    (U U' L L' V V' : SKSharp.Twig.Tree h)
    (hU : U.labels = Sum.inl (some s, sd) ::ₘ mark i ex ::ₘ mark j ey ::ₘ 0)
    (hU' : U'.labels = Sum.inl (some s', sd') ::ₘ mark i ex' ::ₘ mark j ey' ::ₘ 0)
    (hL : L.labels = (if sw then mark j (!ey) else mark i (!ex)) ::ₘ Sum.inl (none, false) ::ₘ 0)
    (hL' : L'.labels = (if sw' then mark j (!ey') else mark i (!ex')) ::ₘ
      Sum.inl (none, false) ::ₘ 0)
    (heq : SKSharp.shortTwigTree τ s sd U p L V = SKSharp.shortTwigTree τ s' sd' U' p L' V') :
    s = s' ∧ sd = sd' ∧ sw = sw' ∧ ex = ex' ∧ ey = ey' := by
  have hsp := spine_inj τ
    (fun i b => if i = s ∧ b = sd then U else SKSharp.Heat.CompactTree.twig (Sum.inl (some i, b)))
    (fun i b => if i = s' ∧ b = sd' then U' else SKSharp.Heat.CompactTree.twig (Sum.inl (some i, b)))
    (.fork p (.cons L (.cons V .nil))) (.fork p (.cons L' (.cons V' .nil)))
    (List.finRange h) (by unfold SKSharp.shortTwigTree at heq; exact heq)
  obtain ⟨hT, hpos⟩ := hsp
  simp only [SKSharp.Heat.CompactTree.fork.injEq, SKSharp.Heat.CompactForest.cons.injEq,
    and_true, true_and] at hT
  obtain ⟨hLL, -⟩ := hT
  have h1 : (if s = s ∧ sd = sd then U else SKSharp.Heat.CompactTree.twig (Sum.inl (some s, sd)))
      = (if s = s' ∧ sd = sd' then U' else SKSharp.Heat.CompactTree.twig (Sum.inl (some s, sd))) :=
    hpos s (List.mem_finRange s) sd
  simp only [and_self, ↓reduceIte] at h1
  by_cases hsd : s = s' ∧ sd = sd'
  · simp only [hsd, and_self, ↓reduceIte] at h1
    obtain ⟨hs, hsd'⟩ := hsd
    subst s'
    subst sd'
    subst U'
    rw [hU] at hU'
    have hxy := (Multiset.cons_inj_right _).1 hU'
    have hm : mark i ex ∈ mark i ex ::ₘ mark j ey ::ₘ
        (0 : Multiset (SKSharp.Heat.MarkedNames.Name (Option (Fin h) × Bool))) :=
      Multiset.mem_cons_self _ _
    rw [hxy] at hm
    have hex : ex = ex' := by
      rcases Multiset.mem_cons.mp hm with h2 | h2
      · exact (mark_inj h2).2
      · rcases Multiset.mem_cons.mp h2 with h3 | h3
        · exact absurd (mark_inj h3).1 hd
        · simp at h3
    subst ex'
    have hm2 : mark j ey ∈ mark i ex ::ₘ mark j ey ::ₘ
        (0 : Multiset (SKSharp.Heat.MarkedNames.Name (Option (Fin h) × Bool))) :=
      Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    rw [hxy] at hm2
    have hey : ey = ey' := by
      rcases Multiset.mem_cons.mp hm2 with h2 | h2
      · exact absurd (mark_inj h2).1.symm hd
      · rcases Multiset.mem_cons.mp h2 with h3 | h3
        · exact (mark_inj h3).2
        · simp at h3
    subst ey'
    subst L'
    have hw : (if sw then mark j (!ey) else mark i (!ex)) ∈ L.labels := by
      rw [hL]; exact Multiset.mem_cons_self _ _
    rw [hL'] at hw
    have hswsw : sw = sw' := by
      rcases Multiset.mem_cons.mp hw with h2 | h2
      · cases sw <;> cases sw' <;> first | rfl | (simp [mark, hd, hd.symm] at h2)
      · exfalso
        rcases Multiset.mem_cons.mp h2 with h3 | h3
        · cases sw <;> simp [mark] at h3
        · simp at h3
    exact ⟨rfl, rfl, hswsw, rfl, rfl⟩
  · exfalso
    simp only [hsd, ↓reduceIte] at h1
    have hl := congrArg SKSharp.Heat.CompactTree.labels h1
    rw [hU] at hl
    have hc := congrArg Multiset.card hl
    simp [SKSharp.Heat.CompactTree.labels, SKSharp.Heat.CompactTree.twig] at hc

private theorem same_flag_unique {h : ℕ} (d : SKSharp.ShortShiftDiagram h)
    (R : SKSharp.ShortRoute h) (l l' : SKSharp.ShortShiftFlags h)
    (hl : d.same l R) (hl' : d.same l' R) : l = l' := by
  obtain ⟨U, L, V, hU, hL, hV, hR⟩ := hl
  obtain ⟨U', L', V', hU', hL', hV', hR'⟩ := hl'
  obtain ⟨hs, hsd, hsw, hex, hey⟩ := same_unique d.i d.j d.distinct d.c.v d.c.p
    l.1 l'.1 l.2.1 l'.2.1 l.2.2.1 l'.2.2.1 l.2.2.2.1 l'.2.2.2.1 l.2.2.2.2 l'.2.2.2.2
    U U' L L' V V' hU hU' hL hL' (hR.symm.trans hR')
  exact Prod.ext hs (Prod.ext hsd (Prod.ext hsw (Prod.ext hex hey)))

private theorem fiber_sum {ι Rt : Type} [Fintype ι] (L : List Rt) (live reg : Rt → Prop)
    (same : ι → Rt → Prop) (T : Rt → ℝ)
    (huniq : ∀ R, ∀ l l', same l R → same l' R → l = l')
    (hreg : ∀ R, reg R ↔ live R ∧ ¬∃ l, same l R) :
    (L.map (fun R => if live R then T R else 0)).sum =
      (L.map (fun R => if reg R then T R else 0)).sum +
        ∑ l, (L.map (fun R => if live R ∧ same l R then T R else 0)).sum := by
  have hpt : ∀ R, (if live R then T R else 0) =
      (if reg R then T R else 0) + ∑ l, (if live R ∧ same l R then T R else 0) := by
    intro R
    by_cases hL : live R
    · by_cases hex : ∃ l, same l R
      · obtain ⟨l0, hl0⟩ := hex
        have hreg0 : ¬ reg R := fun hr => ((hreg R).1 hr).2 ⟨l0, hl0⟩
        have hzero : ∀ l ∈ (Finset.univ : Finset ι), l ≠ l0 →
            (if live R ∧ same l R then T R else 0) = 0 := by
          intro l _ hne
          have hn : ¬(live R ∧ same l R) := fun hh => hne (huniq R l l0 hh.2 hl0)
          simp only [hn, ↓reduceIte]
        have hsum : ∑ l, (if live R ∧ same l R then T R else 0) = T R := by
          rw [Finset.sum_eq_single l0 hzero (fun h => absurd (Finset.mem_univ l0) h)]
          have hp : live R ∧ same l0 R := ⟨hL, hl0⟩
          simp [hp]
        rw [hsum]
        simp only [hL, hreg0, ↓reduceIte, zero_add]
      · have hreg1 : reg R := (hreg R).2 ⟨hL, hex⟩
        have hz : ∑ l, (if live R ∧ same l R then T R else 0) = 0 :=
          Finset.sum_eq_zero (fun l _ => by
            have hn : ¬(live R ∧ same l R) := fun hh => hex ⟨l, hh.2⟩
            simp only [hn, ↓reduceIte])
        rw [hz]
        simp only [hL, hreg1, ↓reduceIte, add_zero]
    · have hreg0 : ¬ reg R := fun hr => hL ((hreg R).1 hr).1
      have hz : ∑ l, (if live R ∧ same l R then T R else 0) = 0 :=
        Finset.sum_eq_zero (fun l _ => by
          have hn : ¬(live R ∧ same l R) := fun hh => hL hh.1
          simp only [hn, ↓reduceIte])
      rw [hz]
      simp only [hL, hreg0, ↓reduceIte, add_zero]
  induction L with
  | nil => simp
  | cons R L ih =>
    simp only [List.map_cons, List.sum_cons, hpt R, ih, Finset.sum_add_distrib]
    ring

public theorem ShortShiftFibers : SKSharp.ShortShiftFibersStatement := by
  unfold SKSharp.ShortShiftFibersStatement SKSharp.ShortThen
  intro Z _ s a
  apply Filter.Eventually.of_forall
  intro k
  apply Filter.Eventually.of_forall
  intro n x _ u _ f w _ _
  unfold SKSharp.shortShiftFibers
  unfold SKSharp.ShortRun.Fibers
  intro d b
  apply Filter.Eventually.of_forall
  intro z
  show d.c.total f (u.upper w b z) (u.centered f w z) d.live =
    f.Q.alpha ^ 2 / 8 * (u.kept f w d b z + ∑ l, u.family f w d l b z)
  have hc : (f.Q.alpha / 2) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) = f.Q.alpha ^ 2 / 8 := by
    rw [Nat.factorial_two]
    push_cast
    ring
  simp only [SKSharp.ShortRun.kept, SKSharp.ShortRun.family, SKSharp.ShortRun.routeValue,
    SKSharp.ShortPanel.total]
  rw [hc]
  congr 1
  exact fiber_sum d.c.rs d.live d.regular d.same
    (fun R => d.c.term f R (u.upper w b z) (u.centered f w z))
    (fun R l l' h1 h2 => same_flag_unique d R l l' h1 h2)
    (fun R => Iff.rfl)

end SKSharp.Short.Proofs
