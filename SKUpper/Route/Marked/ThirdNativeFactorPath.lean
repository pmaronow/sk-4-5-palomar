module
public import SKUpper.Route.Marked.ThirdNativeFactorUpdate

@[expose] public section
noncomputable section
open Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped BigOperators Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

theorem factorTests_path {D p color} {A : SourceChoices D} {cs : List (Fin 2)} {xs ys}
    {r : Fin (rankSlots cs) → ℝ} {a : ℝ} (path : TerminalPath A cs xs r a ys) :
    ∀ (ord : List (Fin 3)), ord.map color = cs → ord.Nodup →
      ∀ ds : List (FactorTests D p color), ds.map FactorTests.raw = xs →
        (∀ j ∈ ord, factorTally ds j = 0) →
        ∃ es : List (FactorTests D p color), es.map FactorTests.raw = ys ∧ factorRate es = factorRate ds ∧
          ∀ j, factorTally es j = factorTally ds j + (if j ∈ ord then 1 else 0) := by
  induction path with
  | nil xs =>
    intro ord h _ ds hd _
    obtain rfl : ord = [] := List.map_eq_nil_iff.mp h
    exact ⟨ds,hd,rfl,fun j => by simp⟩
  | @cons c cs xs ys zs r s u v step next ih =>
    intro ord h nd ds hd fresh
    cases ord with
    | nil => simp at h
    | cons i ord =>
      obtain ⟨hc,ht⟩ := List.cons.inj h
      rw [← hc] at step
      obtain ⟨mid,hm,hr,count⟩ := factorTests_step step ds hd (fresh i List.mem_cons_self)
      have hnd := List.nodup_cons.mp nd
      have hmFresh (j) (hj : j ∈ ord) : factorTally mid j = 0 := by
        have hn : j ≠ i := fun e => hnd.1 (e ▸ hj)
        rw [count,fresh j (List.mem_cons_of_mem _ hj)]
        simp [hn]
      obtain ⟨es,he,hRate,hTally⟩ := ih ord ht hnd.2 mid hm hmFresh
      refine ⟨es,he,hRate.trans hr,fun j => ?_⟩
      rw [hTally,count]
      by_cases hi : j=i
      · subst j; simp [hnd.1]
      · simp [hi]

theorem unique_index_of_count_one {α : Type} (l : List α) (p : α → Bool) (h : l.countP p = 1) :
    ∃ t : Fin l.length, ∀ j : Fin l.length, p (l.get j) = true ↔ j=t := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : p a = true
    · have he : l.countP p = 0 := by simpa [ha] using h
      refine ⟨0,?_⟩
      intro j
      refine Fin.cases (motive := fun j : Fin (l.length+1) => p ((a :: l).get j) = true ↔ j=0) (by simpa using ha) ?_ j
      intro j
      have hn := List.countP_eq_zero.mp he _ (List.get_mem l j)
      change (p (l.get j) = true) ↔ (j.succ = 0)
      exact iff_of_false hn (Fin.succ_ne_zero j)
    · have he : l.countP p = 1 := by simpa [ha] using h
      obtain ⟨t,ht⟩ := ih he
      refine ⟨t.succ,?_⟩
      intro j
      refine Fin.cases (motive := fun j : Fin (l.length+1) => p ((a :: l).get j) = true ↔ j=t.succ) (iff_of_false ha (Fin.succ_ne_zero t).symm) ?_ j
      intro j
      change p (l.get j) = true ↔ j.succ = t.succ
      rw [Fin.succ_inj]
      exact ht j

theorem factorTests_all_three {D p color} {A : SourceChoices D} {xs ys}
    {r : Fin 6 → ℝ} {a : ℝ}
    (path : TerminalPath A [color 0,color 1,color 2] xs r a ys)
    (ds : List (FactorTests D p color)) (hd : ds.map FactorTests.raw = xs)
    (empty : ∀ i, factorTally ds i = 0) :
    ∃ es : List (FactorTests D p color), es.map FactorTests.raw = ys ∧ factorRate es = factorRate ds ∧
      ∃ pay : Fin 3 → Fin es.length, ∀ i t, ((es.get t).slots i).isSome = true ↔ t = pay i := by
  obtain ⟨es,hy,hR,ht⟩ := factorTests_path path [0,1,2] rfl (by decide) ds hd (fun j _ => empty j)
  refine ⟨es,hy,hR,?_⟩
  have h (j : Fin 3) : es.countP (fun X => (X.slots j).isSome) = 1 := by
    have hj : j ∈ ([0,1,2] : List (Fin 3)) := by fin_cases j <;> simp
    change factorTally es j = 1
    simpa only [empty,ite_true,hj,Nat.zero_add] using ht j
  exact Classical.axiomOfChoice (β := fun _ : Fin 3 => Fin es.length)
    (fun i => unique_index_of_count_one es (fun X => (X.slots i).isSome) (h i))

end SKUpper.Route.MarkedHeat.ThirdNative
