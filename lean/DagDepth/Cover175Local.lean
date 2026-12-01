import DagDepth.Cover175Core

/-! # The doubled-payment event, analyzed by prescribing the actual distinct vertices. -/

open scoped BigOperators
namespace DagDepth.Cover175

variable {n : ℕ} (G : InDeg2DAG n)

def degree (u : Fin n) : ℕ := (G.children u).card

def eta (d : ℕ) : ℚ := if d ≤ 2 then 0 else if d = 3 then 1/2 else 1

def reqZeros (v : Fin n) : Finset (Fin n) :=
  G.preds v ∪ (G.preds v).biUnion (fun u => (G.children u).erase v)

theorem no_loop (v : Fin n) : ¬ G.edge v v :=
  fun h => (lt_irrefl v) (G.ordered h)

theorem not_mem_reqZeros (v : Fin n) : v ∉ reqZeros G v := by
  simp [reqZeros, no_loop]

theorem reds_single_color {u v : Fin n} {c : Color n}
    (e : G.edge u v) (hu : c u = false) (hv : c v = true)
    (hs : ∀ w ∈ (G.children u).erase v, c w = false) :
    u ∈ singles G c v := by
  apply (mem_singles G c).mpr
  refine ⟨(mem_reds G c).mpr ⟨e,hu,hv⟩, ?_⟩
  have heq : reds G c u = {v} := by
    ext w
    constructor
    · intro hw
      obtain ⟨hew,_,hc⟩ := (mem_reds G c).mp hw
      by_cases h : w = v
      · simpa using h
      · have hz := hs w (Finset.mem_erase.mpr ⟨h,(InDeg2DAG.mem_children G).mpr hew⟩)
        simp [hz] at hc
    · intro hw
      have h : w = v := by simpa using hw
      subst w
      exact (mem_reds G c).mpr ⟨e,hu,hv⟩
  simp [heq]

theorem doubled_of_prescription {v : Fin n} {c : Color n}
    (hp : (G.preds v).card = 2) (hred : c v = true)
    (hblue : ∀ w ∈ reqZeros G v, c w = false) :
    v ∈ doubled G c := by
  have hs : singles G c v = G.preds v := by
    apply Finset.Subset.antisymm (Finset.filter_subset _ _)
    intro u hu
    apply reds_single_color G ((InDeg2DAG.mem_preds G).mp hu)
    · exact hblue u (Finset.mem_union_left _ hu)
    · exact hred
    · intro w hw
      exact hblue w (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u,hu,hw⟩))
  simp [doubled,hs,hp]

theorem prob_doubled_prescription {v : Fin n} (hp : (G.preds v).card = 2)
    {k : ℕ} (hk : (reqZeros G v).card+1 ≤ k) :
    (1/2 : ℚ)^k ≤ prob (fun c => v ∈ doubled G c) := by
  let pattern : Color n := fun w => decide (w = v)
  have hp' := prob_prescribe (insert v (reqZeros G v)) pattern
  rw [Finset.card_insert_of_not_mem (not_mem_reqZeros G v)] at hp'
  calc
    (1/2 : ℚ)^k ≤ (1/2 : ℚ)^((reqZeros G v).card+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ = prob (fun c => ∀ w ∈ insert v (reqZeros G v), c w = pattern w) := hp'.symm
    _ ≤ prob (fun c => v ∈ doubled G c) := by
      apply prob_mono
      intro c h
      apply doubled_of_prescription G hp
      · simpa [pattern] using h v (Finset.mem_insert_self _ _)
      · intro w hw
        have hne : w ≠ v := fun he => not_mem_reqZeros G v (he ▸ hw)
        simpa [pattern,hne] using h w (Finset.mem_insert_of_mem hw)

theorem reqZeros_card_le_sum (v : Fin n) :
    (reqZeros G v).card ≤ ∑ u ∈ G.preds v, degree G u := by
  have hb := Finset.card_biUnion_le (s := G.preds v)
    (t := fun u => (G.children u).erase v)
  have hc : (G.preds v).card +
      (∑ u ∈ G.preds v, ((G.children u).erase v).card) = ∑ u ∈ G.preds v, degree G u := by
    have he : ∑ _u ∈ G.preds v, (1 : ℕ) = (G.preds v).card := by simp
    rw [← he]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    have hm : v ∈ G.children u := by simpa using (InDeg2DAG.mem_preds G).mp hu
    rw [Nat.add_comm]
    exact Finset.card_erase_add_one hm
  unfold reqZeros
  exact (Finset.card_union_le _ _).trans ((Nat.add_le_add_left hb _).trans_eq hc)

theorem doubled_nonneg (v : Fin n) : 0 ≤ prob (fun c => v ∈ doubled G c) := by
  rw [← avg_const (n := n) 0, prob]
  apply avg_mono
  intro c
  by_cases h : v ∈ doubled G c <;> simp [ind, h]

theorem doubled_lower {v a b : Fin n} (hne : a ≠ b)
    (hp : G.preds v = {a,b}) :
    (1-eta (degree G a)-eta (degree G b))/32 ≤ prob (fun c => v ∈ doubled G c) := by
  have hc : (G.preds v).card = 2 := by simp [hp,hne]
  have hs := reqZeros_card_le_sum G v
  simp [hp,hne] at hs
  by_cases ha : degree G a ≤ 2
  · by_cases hb : degree G b ≤ 2
    · have h := prob_doubled_prescription G hc (k := 5) (by omega)
      norm_num [eta, ha, hb]
      norm_num at h
      exact h
    · by_cases hb' : degree G b = 3
      · have h := prob_doubled_prescription G hc (k := 6) (by omega)
        norm_num [eta, ha, hb, hb']
        norm_num at h
        exact h
      · norm_num [eta, ha, hb, hb']
        exact doubled_nonneg G v
  · by_cases ha' : degree G a = 3
    · by_cases hb : degree G b ≤ 2
      · have h := prob_doubled_prescription G hc (k := 6) (by omega)
        norm_num [eta, ha, ha', hb]
        norm_num at h
        exact h
      · by_cases hb' : degree G b = 3
        · norm_num [eta,ha,ha',hb,hb']
          exact doubled_nonneg G v
        · norm_num [eta,ha,ha',hb,hb']
          linarith [doubled_nonneg G v]
    · by_cases hb : degree G b ≤ 2
      · norm_num [eta,ha,ha',hb]
        exact doubled_nonneg G v
      · by_cases hb' : degree G b = 3
        · norm_num [eta,ha,ha',hb,hb']
          linarith [doubled_nonneg G v]
        · norm_num [eta,ha,ha',hb,hb']
          linarith [doubled_nonneg G v]

end DagDepth.Cover175
