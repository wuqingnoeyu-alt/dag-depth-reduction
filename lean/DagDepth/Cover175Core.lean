import DagDepth.Basic

/-! # The three-step bad-edge cover and its exact R − J − restorations identity. -/

open scoped BigOperators
namespace DagDepth
namespace Cover175

variable {n : ℕ} (G : InDeg2DAG n) (c : Color n)

def reds (u : Fin n) : Finset (Fin n) :=
  (G.children u).filter (fun v => c u = false ∧ c v = true)

@[simp] theorem mem_reds {u v : Fin n} :
    v ∈ reds G c u ↔ G.edge u v ∧ c u = false ∧ c v = true := by
  simp [reds]

def first : Finset (Fin n) := Finset.univ.filter (fun u => 2 ≤ (reds G c u).card)

def singles (v : Fin n) : Finset (Fin n) :=
  (G.preds v).filter (fun u => v ∈ reds G c u ∧ (reds G c u).card = 1)

@[simp] theorem mem_singles {u v : Fin n} :
    u ∈ singles G c v ↔ v ∈ reds G c u ∧ (reds G c u).card = 1 := by
  simp only [singles, Finset.mem_filter, InDeg2DAG.mem_preds]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨((mem_reds G c).mp h.1).1, h⟩

def second : Finset (Fin n) := Finset.univ.filter (fun v => (singles G c v).Nonempty)
def recovered : Finset (Fin n) :=
  (first G c).filter (fun u => (G.children u).card = 2 ∧ G.children u ⊆ second G c)
def active : Finset (Fin n) := Finset.univ.filter (fun u => (reds G c u).Nonempty)
def doubled : Finset (Fin n) := Finset.univ.filter (fun v => (singles G c v).card = 2)

def cut : Finset (Fin n) := (first G c \ recovered G c) ∪ second G c

theorem cut_covers : Covers G c (cut G c) := by
  intro u v e hu hv
  have hm : v ∈ reds G c u := (mem_reds G c).mpr ⟨e,hu,hv⟩
  by_cases h : u ∈ first G c
  · by_cases hr : u ∈ recovered G c
    · have hv' : v ∈ second G c := (Finset.mem_filter.mp hr).2.2 (by simpa using e)
      exact Or.inr (Finset.mem_union_right _ hv')
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,hr⟩))
  · have hle : ¬ 2 ≤ (reds G c u).card := by simpa [first] using h
    have hc := Finset.card_pos.mpr ⟨v,hm⟩
    have hs : u ∈ singles G c v := (mem_singles G c).mpr ⟨hm,by omega⟩
    exact Or.inr (Finset.mem_union_right _ (by
      simp only [second,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨u,hs⟩))

theorem singles_le_two (v : Fin n) : (singles G c v).card ≤ 2 :=
  (Finset.card_filter_le _ _).trans (G.preds_card_le_two v)

theorem first_disj_second : Disjoint (first G c) (second G c) := by
  rw [Finset.disjoint_left]
  intro v ha hb
  simp only [first,Finset.mem_filter,Finset.mem_univ,true_and] at ha
  simp only [second,Finset.mem_filter,Finset.mem_univ,true_and] at hb
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (by omega : 0 < (reds G c v).card)
  obtain ⟨u,hu⟩ := hb
  have hfalse := ((mem_reds G c).mp hw).2.1
  have htrue := ((mem_reds G c).mp ((mem_singles G c).mp hu).1).2.2
  rw [hfalse] at htrue
  contradiction

private theorem card_as_sum (s : Finset (Fin n)) :
    s.card = ∑ i : Fin n, if i ∈ s then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

private theorem singles_total :
    ∑ v : Fin n, (singles G c v).card =
      ∑ u : Fin n, if (reds G c u).card = 1 then 1 else 0 := by
  simp only [card_as_sum (singles G c _), mem_singles]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : (reds G c u).card = 1
  · simp only [h, and_true, if_true]
    rw [← card_as_sum, h]
  · simp [h]

theorem cut_accounting :
    (cut G c).card + (recovered G c).card + (doubled G c).card = (active G c).card := by
  have hsub : recovered G c ⊆ first G c := Finset.filter_subset _ _
  have hdisj : Disjoint (first G c \ recovered G c) (second G c) :=
    (first_disj_second G c).mono_left Finset.sdiff_subset
  have hdiff := Finset.card_sdiff_add_card_eq_card hsub
  have hsum : ∑ v : Fin n, (singles G c v).card =
      (second G c).card + (doubled G c).card := by
    rw [card_as_sum (second G c),card_as_sum (doubled G c),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    simp only [second,doubled,Finset.mem_filter,Finset.mem_univ,true_and,
      ← Finset.card_pos]
    have h := singles_le_two G c v
    split_ifs <;> omega
  have hactive : (active G c).card =
      (first G c).card + ∑ u : Fin n, if (reds G c u).card = 1 then 1 else 0 := by
    rw [card_as_sum (active G c),card_as_sum (first G c),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    simp only [active,first,Finset.mem_filter,Finset.mem_univ,true_and,
      ← Finset.card_pos]
    split_ifs <;> omega
  rw [cut,Finset.card_union_of_disjoint hdisj]
  have hst := singles_total G c
  omega

end Cover175
end DagDepth
