import DagDepth.Cover175Local

/-! # Per-vertex probabilities, including the degree table and the enhanced witness bonus. -/

open scoped BigOperators
namespace DagDepth.Cover175

variable {n : ℕ} (G : InDeg2DAG n)

theorem prob_active (u : Fin n) :
    prob (fun c => u ∈ active G c) = 1/2 - (1/2 : ℚ)^((degree G u)+1) := by
  have hnone := prob_prescribe (insert u (G.children u)) (fun _ => false)
  have hone := prob_prescribe ({u} : Finset (Fin n)) (fun _ => false)
  simp only [Finset.card_singleton,pow_one] at hone
  rw [Finset.card_insert_of_not_mem (by simpa using no_loop G u)] at hnone
  rw [show degree G u = (G.children u).card by rfl, ← hnone, ← hone]
  simp only [prob, ← avg_sub]
  congr 1
  funext c
  classical
  by_cases hu : c u = false
  · have hsingle : ∀ w ∈ ({u} : Finset (Fin n)), c w = false := by simpa using hu
    by_cases hr : (reds G c u).Nonempty
    · have hnot : ¬ ∀ w ∈ insert u (G.children u), c w = false := by
        obtain ⟨w,hw⟩ := hr
        obtain ⟨e,_,ht⟩ := (mem_reds G c).mp hw
        intro hh
        have hz := hh w (Finset.mem_insert_of_mem (by simpa using e))
        simp [ht] at hz
      have hact : u ∈ active G c := by simpa [active] using hr
      rw [ind_of_pos hact,ind_of_pos hsingle,ind_of_neg hnot]
      norm_num
    · have hall : ∀ w ∈ insert u (G.children u), c w = false := by
        intro w hw
        rcases Finset.mem_insert.mp hw with he | he
        · simpa [he] using hu
        · cases hc : c w
          · rfl
          · exact False.elim (hr ⟨w,(mem_reds G c).mpr ⟨by simpa using he,hu,hc⟩⟩)
      have hact : u ∉ active G c := by simpa [active] using hr
      rw [ind_of_neg hact,ind_of_pos hsingle,ind_of_pos hall]
      norm_num
  · have hr : ¬ (reds G c u).Nonempty :=
      fun ⟨w,hw⟩ => hu ((mem_reds G c).mp hw).2.1
    have hnot : ¬ ∀ w ∈ insert u (G.children u), c w = false :=
      fun hh => hu (hh u (Finset.mem_insert_self _ _))
    simp [ind, active, hu, hr, hnot]

theorem active_budget (u : Fin n) :
    prob (fun c => u ∈ active G c) + (degree G u : ℚ) * eta (degree G u)/32 ≤
      3/8 + (15 * ((degree G u : ℚ)-2) - |(degree G u : ℚ)-2|)/128 := by
  rw [prob_active]
  generalize degree G u = d
  by_cases hd : d ≤ 4
  · interval_cases d <;> norm_num [eta]
  · have hd2 : ¬ d ≤ 2 := by omega
    have hd3 : d ≠ 3 := by omega
    have hd5 : (5:ℚ) ≤ d := by exact_mod_cast (show 5 ≤ d by omega)
    have hd2' : (0:ℚ) ≤ (d:ℚ)-2 := by linarith
    rw [abs_of_nonneg hd2']
    simp only [eta, if_neg hd2, if_neg hd3, mul_one]
    have hn : (0:ℚ) ≤ (1/2:ℚ)^(d+1) := by positivity
    linarith

def small (v : Fin n) : Prop :=
  (G.preds v).card = 2 ∧ (∀ u ∈ G.preds v, degree G u = 2) ∧
    (reqZeros G v).card ≤ 3

noncomputable def smallSet : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (small G)

noncomputable def jbase (v : Fin n) : ℚ :=
  ((G.preds v).card - (1:ℚ) - ∑ u ∈ G.preds v, eta (degree G u))/32

theorem eta_nonneg (d : ℕ) : 0 ≤ eta d := by
  unfold eta
  split_ifs <;> norm_num

theorem doubled_budget (v : Fin n) :
    jbase G v + ind (small G v)/32 ≤ prob (fun c => v ∈ doubled G c) := by
  classical
  by_cases hp : (G.preds v).card = 2
  · obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hp
    by_cases hs : small G v
    · have ha := hs.2.1 a (by simp [he])
      have hb := hs.2.1 b (by simp [he])
      have h := prob_doubled_prescription G hp (k := 4) (by have hh := hs.2.2; omega)
      norm_num [jbase, hp, he, hab, ha, hb, eta, ind_of_pos hs] at *
      exact h
    · have h := doubled_lower G hab he
      convert h using 1
      simp [jbase, hp, he, hab, ind_of_neg hs]
      ring
  · have hnot : ¬ small G v := fun h => hp h.1
    rw [ind_of_neg hnot]
    have hc : (G.preds v).card ≤ 1 := by have h := G.preds_card_le_two v; omega
    have hcq : ((G.preds v).card : ℚ) ≤ 1 := by exact_mod_cast hc
    have hs : 0 ≤ (∑ u ∈ G.preds v, eta (degree G u)) :=
      Finset.sum_nonneg (fun i _ => eta_nonneg (degree G i))
    have hn := doubled_nonneg G v
    unfold jbase
    linarith

end DagDepth.Cover175
