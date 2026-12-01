import DagDepth.Basic
import Mathlib.Data.Finset.Prod

namespace DagDepth

open Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

private def initiallyDeleted {n} (G : InDeg2DAG n) (c : Color n) : Finset (Fin n) :=
  univ.filter fun v => c v = true ∧ ∃ u ∈ G.preds v, c u = false

private def privateChildren {n} (G : InDeg2DAG n) (c : Color n) (u : Fin n) :
    Finset (Fin n) :=
  (G.children u).filter fun v =>
    c u = false ∧ c v = true ∧ ∀ t ∈ (G.preds v).erase u, c t = true

private def swapped {n} (G : InDeg2DAG n) (c : Color n) : Finset (Fin n) :=
  univ.filter fun u => 2 ≤ (privateChildren G c u).card

private def restored {n} (G : InDeg2DAG n) (c : Color n) : Finset (Fin n) :=
  (swapped G c).biUnion (privateChildren G c)

/-- Swap each eligible blue parent for its uniquely owned red children. -/
def cut11 {n} (G : InDeg2DAG n) (c : Color n) : Finset (Fin n) :=
  (initiallyDeleted G c \ restored G c) ∪ swapped G c

private theorem private_info {n} {G : InDeg2DAG n} {c : Color n} {u v : Fin n}
    (h : v ∈ privateChildren G c u) :
    G.edge u v ∧ c u = false ∧ c v = true ∧ ∀ t ∈ (G.preds v).erase u, c t = true := by
  simpa [privateChildren] using h

private theorem mem_initiallyDeleted {n} {G : InDeg2DAG n} {c : Color n} {v : Fin n} :
    v ∈ initiallyDeleted G c ↔ c v = true ∧ ∃ u ∈ G.preds v, c u = false := by
  simp [initiallyDeleted]

private theorem mem_swapped {n} {G : InDeg2DAG n} {c : Color n} {u : Fin n} :
    u ∈ swapped G c ↔ 2 ≤ (privateChildren G c u).card := by
  simp [swapped]

private theorem private_unique {n} {G : InDeg2DAG n} {c : Color n} {u t v : Fin n}
    (hu : v ∈ privateChildren G c u) (ht : G.edge t v) (hc : c t = false) :
    t = u := by
  by_contra h
  have ht' := (private_info hu).2.2.2 t
    (Finset.mem_erase.mpr ⟨h, G.mem_preds.mpr ht⟩)
  simp [hc] at ht'

theorem cut11_covers {n} (G : InDeg2DAG n) (c : Color n) : Covers G c (cut11 G c) := by
  intro u v he hu hv
  have hA : v ∈ initiallyDeleted G c :=
    mem_initiallyDeleted.mpr ⟨hv, u, G.mem_preds.mpr he, hu⟩
  by_cases hr : v ∈ restored G c
  · obtain ⟨t, hs, ht⟩ := Finset.mem_biUnion.mp hr
    have htu := private_unique ht he hu
    subst t
    exact Or.inl (Finset.mem_union_right _ hs)
  · exact Or.inr (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hA, hr⟩))

private theorem restored_subset {n} (G : InDeg2DAG n) (c : Color n) :
    restored G c ⊆ initiallyDeleted G c := by
  intro v hv
  obtain ⟨u, -, hu⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨he, hb, hr, -⟩ := private_info hu
  exact mem_initiallyDeleted.mpr ⟨hr, u, G.mem_preds.mpr he, hb⟩

private theorem swapped_initial_disjoint {n} (G : InDeg2DAG n) (c : Color n) :
    Disjoint (initiallyDeleted G c) (swapped G c) := by
  rw [Finset.disjoint_left]
  intro v hv hs
  have hcard : 0 < (privateChildren G c v).card := by
    have := mem_swapped.mp hs
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard
  have h0 := (private_info hu).2.1
  have h1 := (mem_initiallyDeleted.mp hv).1
  simp [h0] at h1

private theorem restored_card {n} (G : InDeg2DAG n) (c : Color n) :
    (restored G c).card = ∑ u ∈ swapped G c, (privateChildren G c u).card := by
  classical
  unfold restored
  apply Finset.card_biUnion
  intro u _ v _ h
  rw [Finset.disjoint_left]
  intro w hu hv
  exact h (private_unique hv (private_info hu).1 (private_info hu).2.1)

private def gain {n} (G : InDeg2DAG n) (c : Color n) (u : Fin n) : ℚ :=
  (((privateChildren G c u).card - 1 : ℕ) : ℚ)

private theorem card_cut11_balance {n} (G : InDeg2DAG n) (c : Color n) :
    ((cut11 G c).card : ℚ) =
      (initiallyDeleted G c).card - ∑ u : Fin n, gain G c u := by
  classical
  have hdisj : Disjoint (initiallyDeleted G c \ restored G c) (swapped G c) :=
    (swapped_initial_disjoint G c).mono_left Finset.sdiff_subset
  have hcard := Finset.card_sdiff (restored_subset G c)
  have hsub := Finset.card_le_card (restored_subset G c)
  have hs : (∑ u : Fin n, gain G c u) =
      (restored G c).card - (swapped G c).card := by
    have hf : ∀ u ∉ swapped G c, gain G c u = 0 := by
      intro u hu
      rw [mem_swapped, not_le] at hu
      unfold gain
      have : (privateChildren G c u).card - 1 = 0 := by omega
      simp [this]
    rw [← Finset.sum_subset (Finset.subset_univ (swapped G c))
      (fun u _ hu => hf u hu)]
    have hpoint : ∀ u ∈ swapped G c, gain G c u =
        ((privateChildren G c u).card : ℚ) - 1 := by
      intro u hu
      have hk := mem_swapped.mp hu
      have h1 : 1 ≤ (privateChildren G c u).card := by omega
      simp [gain, Nat.cast_sub h1]
    rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib, ← Nat.cast_sum,
      ← restored_card, Finset.sum_const]
    simp
  unfold cut11
  rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add, hcard, Nat.cast_sub hsub, hs]
  ring

private theorem sum_ind_filter {ι : Type*} (s : Finset ι) (p : ι → Prop)
    [DecidablePred p] :
    (∑ a ∈ s, ind (p a)) = ((s.filter p).card : ℚ) := by
  classical
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : p a <;> simp [ind,h]

private theorem half_pow_lower {m k : ℕ} (h : m ≤ k) :
    (1 / 2 : ℚ)^k ≤ (1 / 2 : ℚ)^m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private theorem prob_red {n} (v : Fin n) :
    prob (fun c : Color n => c v = true) = 1/2 := by
  have h := prob_prescribe ({v} : Finset (Fin n)) (fun _ => true)
  simpa using h

private theorem prob_initial_bound {n} (G : InDeg2DAG n) (v : Fin n) :
    prob (fun c => v ∈ initiallyDeleted G c) ≤ (((G.preds v).card : ℚ) + 10)/32 := by
  let s := insert v (G.preds v)
  have hself : v ∉ G.preds v := by
    intro h
    exact (lt_irrefl v) (G.ordered (G.mem_preds.mp h))
  have hcard : s.card = (G.preds v).card + 1 := by simp [s, hself]
  have hc : (G.preds v).card ≤ 2 := G.preds_card_le_two v
  have heq : prob (fun c => v ∈ initiallyDeleted G c) =
      1/2 - prob (fun c => ∀ t ∈ s, c t = true) := by
    rw [← prob_red v]
    simp only [prob, ← avg_sub]
    congr 1
    funext c
    have hs (h : v ∈ initiallyDeleted G c) : ¬ ∀ t ∈ s, c t = true := by
      obtain ⟨_, u, hu, hc⟩ := mem_initiallyDeleted.mp h
      intro all
      have ht := all u (mem_insert_of_mem hu)
      simp [hc] at ht
    have hm (h : ∀ t ∈ s, c t = true) : c v = true := h v (mem_insert_self _ _)
    by_cases hav : v ∈ initiallyDeleted G c
    · have hred := (mem_initiallyDeleted.mp hav).1
      simp [ind_of_pos hav, ind_of_pos hred, ind_of_neg (hs hav)]
    · by_cases hred : c v = true
      · have hall : ∀ t ∈ s, c t = true := by
          intro t ht
          rcases mem_insert.mp ht with rfl | ht
          · exact hred
          · cases ht' : c t
            · exact (hav (mem_initiallyDeleted.mpr ⟨hred,t,ht,ht'⟩)).elim
            · rfl
        simp [ind_of_neg hav, ind_of_pos hred, ind_of_pos hall]
      · simp [ind_of_neg hav, ind_of_neg hred, ind_of_neg (mt hm hred)]
  rw [heq, prob_prescribe s (fun _ => true), hcard]
  interval_cases hy : (G.preds v).card <;> norm_num

private theorem avg_initial_bound {n} (G : InDeg2DAG n) :
    avg (fun c => ((initiallyDeleted G c).card : ℚ)) ≤
    ∑ v : Fin n, (((G.preds v).card : ℚ) + 10)/32 := by
  have he : ∀ c, ((initiallyDeleted G c).card : ℚ) =
      ∑ v : Fin n, ind (v ∈ initiallyDeleted G c) := by
    intro c
    rw [sum_ind_filter]
    apply congrArg (fun t : Finset (Fin n) => (t.card : ℚ))
    ext v
    simp
  simp_rw [he]
  rw [avg_sum]
  exact Finset.sum_le_sum fun v _ => prob_initial_bound G v

private theorem prob_private_pair {n} (G : InDeg2DAG n) (u x y : Fin n)
    (hx : x ∈ G.children u) (hy : y ∈ G.children u) :
    1/32 ≤ prob (fun c => x ∈ privateChildren G c u ∧ y ∈ privateChildren G c u) := by
  let px := (G.preds x).erase u
  let py := (G.preds y).erase u
  let s := insert u (insert x (insert y (px ∪ py)))
  let b : Color n := fun t => decide (t ≠ u)
  have hx' := G.mem_children.mp hx
  have hy' := G.mem_children.mp hy
  have hx_ne : x ≠ u := (G.ordered hx').ne'
  have hy_ne : y ≠ u := (G.ordered hy').ne'
  have hpx : px.card ≤ 1 := by
    have hh := Finset.card_erase_of_mem (G.mem_preds.mpr hx')
    have hh' := G.preds_card_le_two x
    change ((G.preds x).erase u).card ≤ 1
    omega
  have hpy : py.card ≤ 1 := by
    have hh := Finset.card_erase_of_mem (G.mem_preds.mpr hy')
    have hh' := G.preds_card_le_two y
    change ((G.preds y).erase u).card ≤ 1
    omega
  have hs : s.card ≤ 5 := by
    have h0 := Finset.card_union_le px py
    calc
      s.card ≤ (insert x (insert y (px ∪ py))).card + 1 := Finset.card_insert_le _ _
      _ ≤ (insert y (px ∪ py)).card + 2 := by
        have := Finset.card_insert_le x (insert y (px ∪ py))
        omega
      _ ≤ (px ∪ py).card + 3 := by
        have := Finset.card_insert_le y (px ∪ py)
        omega
      _ ≤ 5 := by omega
  have hassign : ∀ c : Color n, (∀ i ∈ s, c i = b i) →
      x ∈ privateChildren G c u ∧ y ∈ privateChildren G c u := by
    intro c h
    have hu : c u = false := by simpa [b] using h u (by simp [s])
    have hrx : c x = true := by simpa [b,hx_ne] using h x (by simp [s])
    have hry : c y = true := by simpa [b,hy_ne] using h y (by simp [s])
    have hotherx : ∀ t ∈ px, c t = true := by
      intro t ht
      have hne := (Finset.mem_erase.mp ht).1
      simpa [b,hne] using h t (by simp [s, ht])
    have hothery : ∀ t ∈ py, c t = true := by
      intro t ht
      have hne := (Finset.mem_erase.mp ht).1
      simpa [b,hne] using h t (by simp [s, ht])
    exact ⟨Finset.mem_filter.mpr ⟨hx,hu,hrx,hotherx⟩,
      Finset.mem_filter.mpr ⟨hy,hu,hry,hothery⟩⟩
  calc
    1/32 = (1/2 : ℚ)^5 := by norm_num
    _ ≤ (1/2 : ℚ)^s.card := half_pow_lower hs
    _ = prob (fun c => ∀ i ∈ s, c i = b i) := (prob_prescribe s b).symm
    _ ≤ _ := prob_mono hassign

/-- Count ordered child pairs: K(K-1) ≤ d(K-1)₊. Each pair costs at most five color bits. -/
private theorem avg_gain_bound {n} (G : InDeg2DAG n) (u : Fin n) :
    (((G.children u).card : ℚ) - 1)/32 ≤ avg (fun c => gain G c u) := by
  let d := (G.children u).card
  by_cases hd : d = 0
  · have h0 : (0 : ℚ) ≤ avg (fun c => gain G c u) := by
      rw [← avg_const (n := n) 0]
      exact avg_mono fun _ => by unfold gain; positivity
    change ((d : ℚ) - 1)/32 ≤ _
    simp only [hd, Nat.cast_zero]
    linarith
  let pairs := (G.children u).offDiag
  let both (xy : Fin n × Fin n) (c : Color n) :=
    xy.1 ∈ privateChildren G c u ∧ xy.2 ∈ privateChildren G c u
  have hcount (c : Color n) : (∑ xy ∈ pairs, ind (both xy c)) =
      (((privateChildren G c u).card * ((privateChildren G c u).card - 1) : ℕ) : ℚ) := by
    have he : pairs.filter (fun xy => both xy c) = (privateChildren G c u).offDiag := by
      ext xy
      have inc (z) (h : z ∈ privateChildren G c u) : z ∈ G.children u :=
        (Finset.mem_filter.mp h).1
      simp only [pairs, both, Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨_,_,hne⟩, hx, hy⟩
        exact ⟨hx,hy,hne⟩
      · rintro ⟨hx,hy,hne⟩
        exact ⟨⟨inc _ hx, inc _ hy,hne⟩,hx,hy⟩
    calc
      _ = ((pairs.filter (fun xy => both xy c)).card : ℚ) :=
        sum_ind_filter pairs (fun xy => both xy c)
      _ = _ := by
        rw [he, Finset.offDiag_card]
        congr 1
        let k := (privateChildren G c u).card
        change k * k - k = k * (k - 1)
        rw [Nat.mul_sub, Nat.mul_one]
  have hpoint (c : Color n) :
      (∑ xy ∈ pairs, ind (both xy c)) ≤ gain G c u * (d : ℚ) := by
    rw [hcount, Nat.cast_mul]
    have hle : (privateChildren G c u).card ≤ d :=
      Finset.card_le_card (Finset.filter_subset ..)
    unfold gain
    rw [mul_comm (((privateChildren G c u).card - 1 : ℕ) : ℚ) (d : ℚ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
  have hu := avg_mono hpoint
  rw [avg_sum, avg_mul_const] at hu
  have hl : (∑ xy ∈ pairs, (1/32 : ℚ)) ≤ ∑ xy ∈ pairs, prob (both xy) := by
    apply Finset.sum_le_sum
    intro xy hxy
    have hp := Finset.mem_offDiag.mp hxy
    exact prob_private_pair G u xy.1 xy.2 hp.1 hp.2.1
  rw [Finset.sum_const, nsmul_eq_mul] at hl
  have hcard : pairs.card = d * (d - 1) := by
    change (G.children u).offDiag.card = d * (d - 1)
    rw [Finset.offDiag_card]
    rw [Nat.mul_sub, Nat.mul_one]
  rw [hcard, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hl
  change (∑ xy ∈ pairs, prob (both xy)) ≤ _ at hu
  have hd' : 0 < (d : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have mult : (d : ℚ) * (((d : ℚ)-1)/32) ≤ (d : ℚ) * avg (fun c => gain G c u) := by
    nlinarith [hl.trans hu]
  exact le_of_mul_le_mul_left mult hd'

/-- Each vertex has indegree at most two, but its outdegree is unrestricted. -/
theorem avg_card_cut11 {n} (G : InDeg2DAG n) :
    avg (fun c => ((cut11 G c).card : ℚ)) ≤ (11/32 : ℚ) * n := by
  simp_rw [card_cut11_balance]
  rw [avg_sub, avg_sum]
  have hin := avg_initial_bound G
  have hout := Finset.sum_le_sum
    (fun u (_ : u ∈ (Finset.univ : Finset (Fin n))) => avg_gain_bound G u)
  have he : (∑ u : Fin n, ((G.children u).card : ℚ)) =
      ∑ v : Fin n, ((G.preds v).card : ℚ) := by
    exact_mod_cast G.sum_children_card
  have hsum : (∑ v : Fin n, (((G.preds v).card : ℚ) + 10)/32) -
      (∑ u : Fin n, (((G.children u).card : ℚ) - 1)/32) = (11/32 : ℚ) * n := by
    rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, he]
    simp
    ring
  linarith

end

end DagDepth
