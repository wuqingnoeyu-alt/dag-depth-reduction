import DagDepth.Cover175Defects

/-! # Exact global summation for the 175/512 bad-edge-cover budget. -/

open scoped BigOperators
namespace DagDepth

variable {n : ℕ}

def cut175 (G : InDeg2DAG n) (c : Color n) : Finset (Fin n) := Cover175.cut G c

theorem cut175_covers (G : InDeg2DAG n) (c : Color n) : Covers G c (cut175 G c) :=
  Cover175.cut_covers G c

namespace Cover175

variable (G : InDeg2DAG n)

private theorem cast_card_eq_sum_ind (S : Finset (Fin n)) :
    (S.card : ℚ) = ∑ v : Fin n, ind (v ∈ S) := by
  classical
  have hs : (Finset.univ.filter (fun v => v ∈ S)) = S := by ext; simp
  calc
    (S.card : ℚ) = ((Finset.univ.filter (fun v => v ∈ S)).card : ℚ) := by rw [hs]
    _ = ∑ v : Fin n, ind (v ∈ S) := by
      rw [Finset.card_filter,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : v ∈ S <;> simp [ind,h]

private theorem avg_card_eq_sum_prob (F : Color n → Finset (Fin n)) :
    avg (fun c => ((F c).card : ℚ)) = ∑ v : Fin n, prob (fun c => v ∈ F c) := by
  simp_rw [cast_card_eq_sum_ind]
  exact avg_sum Finset.univ (fun v c => ind (v ∈ F c))

private theorem eta_edge_account :
    (∑ v : Fin n, ∑ u ∈ G.preds v, eta (degree G u)) =
      ∑ u : Fin n, (degree G u : ℚ) * eta (degree G u) := by
  classical
  simp only [InDeg2DAG.preds, InDeg2DAG.children, degree, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> simp

private theorem avg_account :
    avg (fun c => ((cut G c).card : ℚ)) +
        avg (fun c => ((recovered G c).card : ℚ)) +
        avg (fun c => ((doubled G c).card : ℚ)) =
      avg (fun c => ((active G c).card : ℚ)) := by
  rw [← avg_add, ← avg_add]
  congr 1
  funext c
  exact_mod_cast cut_accounting G c

private theorem avg_active_corr :
    avg (fun c => ((active G c).card : ℚ)) +
      (∑ u : Fin n, (degree G u : ℚ) * eta (degree G u))/32 ≤
      3*(n:ℚ)/8 - (15*(defD G:ℚ)+(defT G:ℚ))/128 := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun u _ => active_budget G u)
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at h
  rw [avg_card_eq_sum_prob]
  refine h.trans_eq ?_
  have he : (∑ v : Fin n, |(degree G v:ℚ)-2|) = (defT G : ℚ) := by
    simp [defT, Nat.cast_sum, cast_deviation]
  have hd := cast_defD G
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, he]
  linarith

private theorem sum_jbase :
    (∑ v : Fin n, jbase G v) =
      ((n:ℚ) - (defD G:ℚ) -
        ∑ u : Fin n, (degree G u:ℚ)*eta (degree G u))/32 := by
  unfold jbase
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib, eta_edge_account]
  have he : (∑ v : Fin n, ((G.preds v).card : ℚ)) = ∑ v : Fin n, (degree G v : ℚ) := by
    exact_mod_cast G.sum_children_card.symm
  rw [he]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  linarith [cast_defD G]

private theorem avg_doubled_lower :
    ((n:ℚ) - (defD G:ℚ) - ∑ u : Fin n, (degree G u:ℚ)*eta (degree G u))/32 +
        ((smallSet G).card : ℚ)/32 ≤
      avg (fun c => ((doubled G c).card : ℚ)) := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun v _ => doubled_budget G v)
  have he : (∑ v : Fin n, ind (small G v)) = ((smallSet G).card : ℚ) := by
    simpa only [smallSet,Finset.mem_filter,Finset.mem_univ,true_and] using
      (cast_card_eq_sum_ind (smallSet G)).symm
  rw [Finset.sum_add_distrib, sum_jbase, ← Finset.sum_div, he] at h
  simpa only [avg_card_eq_sum_prob] using h

private theorem avg_recovered_lower :
    ((restRegular G).card : ℚ)/128 ≤ avg (fun c => ((recovered G c).card : ℚ)) := by
  classical
  rw [avg_card_eq_sum_prob]
  have h := Finset.sum_le_sum (s := restRegular G) (fun v hv => by
    simp only [restRegular,regularSet,Finset.mem_filter,Finset.mem_univ,true_and] at hv
    exact restore_bound G hv.1 hv.2)
  have hn : ∀ v : Fin n, 0 ≤ prob (fun c => v ∈ recovered G c) := by
    intro v
    rw [← avg_const (n := n) 0, prob]
    apply avg_mono
    intro c
    by_cases hg : v ∈ recovered G c <;> simp [ind,hg]
  have hs := h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun v _ _ => hn v))
  simpa [nsmul_eq_mul, mul_div_assoc] using hs

end Cover175

/-- The precise finite-size estimate before paying only attention to its uniform constant. -/
theorem avg_card_cut175_refined (G : InDeg2DAG n) :
    avg (fun c => ((cut175 G c).card : ℚ)) ≤
      11*(n:ℚ)/32 - ((Cover175.defT G:ℚ) + 11*(Cover175.defD G:ℚ) +
        max 0 ((n:ℚ) - 4*(Cover175.defT G:ℚ) - (Cover175.defD G:ℚ)))/128 := by
  have hA := Cover175.avg_active_corr G
  have hJ := Cover175.avg_doubled_lower G
  have hR := Cover175.avg_recovered_lower G
  have hE := Cover175.avg_account G
  have hC : ((Cover175.chargedRegular G).card : ℚ) ≤ 2 * (Cover175.smallSet G).card := by
    exact_mod_cast Cover175.charged_card G
  have hN : (n:ℚ) ≤ ((Cover175.regularSet G).card : ℚ) +
      4*(Cover175.defT G:ℚ) + (Cover175.defD G:ℚ) := by
    exact_mod_cast Cover175.regular_deficit G
  have hS : ((Cover175.regularSet G).card : ℚ) =
      ((Cover175.chargedRegular G).card : ℚ) + ((Cover175.restRegular G).card : ℚ) := by
    exact_mod_cast Cover175.regular_card_split G
  have hsc : (0:ℚ) ≤ ((Cover175.smallSet G).card : ℚ) := by positivity
  have hrc : (0:ℚ) ≤ ((Cover175.restRegular G).card : ℚ) := by positivity
  change avg (fun c => ((Cover175.cut G c).card : ℚ)) ≤ _
  by_cases h : (n:ℚ) - 4*(Cover175.defT G:ℚ) - (Cover175.defD G:ℚ) ≤ 0
  · rw [max_eq_left h]
    linarith
  · rw [max_eq_right (le_of_not_ge h)]
    linarith

theorem avg_card_cut175 (G : InDeg2DAG n) :
    avg (fun c => ((cut175 G c).card : ℚ)) ≤ (175/512 : ℚ) * n := by
  refine (avg_card_cut175_refined G).trans ?_
  have hD : (0:ℚ) ≤ (Cover175.defD G:ℚ) := by positivity
  have h₁ := le_max_left 0 ((n:ℚ) - 4*(Cover175.defT G:ℚ) - (Cover175.defD G:ℚ))
  have h₂ := le_max_right 0 ((n:ℚ) - 4*(Cover175.defT G:ℚ) - (Cover175.defD G:ℚ))
  linarith

end DagDepth
