import DagDepth.Cover175Restore

/-! # Counting irregular centers by charging each missing or abnormal incidence once. -/

open scoped BigOperators
namespace DagDepth.Cover175

variable {n : ℕ} (G : InDeg2DAG n)

def deviation (d : ℕ) : ℕ := (d - 2) + (2 - d)
def defT : ℕ := ∑ v : Fin n, deviation (degree G v)
def defD : ℕ := ∑ v : Fin n, (2 - (G.preds v).card)

theorem cast_deviation (d : ℕ) : (deviation d : ℚ) = |(d:ℚ)-2| := by
  by_cases h : d ≤ 2
  · have hc : (d:ℚ) ≤ 2 := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith : (d:ℚ)-2 ≤ 0)]
    simp [deviation, Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
  · have h' : 2 ≤ d := by omega
    have hc : (2:ℚ) ≤ d := by exact_mod_cast h'
    rw [abs_of_nonneg (by linarith : 0 ≤ (d:ℚ)-2)]
    simp [deviation, Nat.sub_eq_zero_of_le h', Nat.cast_sub h']

theorem cast_defD :
    (defD G : ℚ) = 2*(n:ℚ) - ∑ v : Fin n, (degree G v : ℚ) := by
  have he : (∑ v : Fin n, (degree G v : ℚ)) = ∑ v : Fin n, ((G.preds v).card : ℚ) := by
    exact_mod_cast G.sum_children_card
  rw [he,defD,Nat.cast_sum]
  simp_rw [Nat.cast_sub (G.preds_card_le_two _)]
  rw [Finset.sum_sub_distrib]
  simp [nsmul_eq_mul,mul_comm]

private def badDegree : Finset (Fin n) := Finset.univ.filter (fun v => degree G v ≠ 2)
private def missingPred : Finset (Fin n) :=
  Finset.univ.filter (fun v => (G.preds v).card ≠ 2)
private def beside (w : Fin n) : Finset (Fin n) :=
  (G.children w).biUnion (fun v => (G.preds v).erase w)

private theorem beside_card (w : Fin n) : (beside G w).card ≤ degree G w := by
  have h := Finset.card_biUnion_le_card_mul (G.children w)
    (fun v => (G.preds v).erase w) 1 (by
      intro v hv
      change ((G.preds v).erase w).card ≤ 1
      have he : w ∈ G.preds v := by simpa using (InDeg2DAG.mem_children G).mp hv
      have hx := Finset.card_erase_add_one he
      have hy := G.preds_card_le_two v
      omega)
  simpa [beside,degree] using h

private theorem bad_card : (badDegree G).card ≤ defT G := by
  have h : (badDegree G).card = ∑ _v ∈ badDegree G, (1:ℕ) := by simp
  rw [h]
  have hs : (∑ _v ∈ badDegree G, (1:ℕ)) ≤ ∑ v ∈ badDegree G, deviation (degree G v) := by
    apply Finset.sum_le_sum
    intro v hv
    simp only [badDegree,Finset.mem_filter,Finset.mem_univ,true_and] at hv
    unfold deviation
    omega
  exact hs.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

private theorem bad_beside_card :
    ((badDegree G).biUnion (beside G)).card ≤ 3 * defT G := by
  apply le_trans Finset.card_biUnion_le
  apply le_trans (Finset.sum_le_sum (fun v _ => beside_card G v))
  have h : (∑ v ∈ badDegree G, degree G v) ≤
      ∑ v ∈ badDegree G, 3 * deviation (degree G v) := by
    apply Finset.sum_le_sum
    intro v hv
    simp only [badDegree,Finset.mem_filter,Finset.mem_univ,true_and] at hv
    unfold deviation
    omega
  exact h.trans (by
    rw [← Finset.mul_sum,defT]
    exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.subset_univ _)))

private theorem missing_union_card :
    ((missingPred G).biUnion (G.preds)).card ≤ defD G := by
  apply le_trans Finset.card_biUnion_le
  have h : (∑ v ∈ missingPred G, (G.preds v).card) ≤
      ∑ v ∈ missingPred G, (2 - (G.preds v).card) := by
    apply Finset.sum_le_sum
    intro v hv
    simp only [missingPred,Finset.mem_filter,Finset.mem_univ,true_and] at hv
    have hg := G.preds_card_le_two v
    omega
  exact h.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

theorem regular_deficit : n ≤ (regularSet G).card + 4*defT G + defD G := by
  classical
  let A := badDegree G
  let B := (missingPred G).biUnion G.preds
  let C := (badDegree G).biUnion (beside G)
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ (regularSet G) ∪ A ∪ B ∪ C := by
    intro u _
    by_cases h : regular G u
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (by simp [regularSet,h])))
    · by_cases hd : degree G u = 2
      · have h' : ¬ ∀ v ∈ G.children u, (G.preds v).card = 2 ∧
            ∀ w ∈ G.preds v, degree G w = 2 := fun hg => h ⟨hd,hg⟩
        push_neg at h'
        obtain ⟨v,hv,hfail⟩ := h'
        have hp : u ∈ G.preds v := by simpa using (InDeg2DAG.mem_children G).mp hv
        by_cases hi : (G.preds v).card = 2
        · obtain ⟨w,hw,hwbad⟩ := hfail hi
          have hwne : u ≠ w := fun he => hwbad (he ▸ hd)
          have hmem : u ∈ beside G w := Finset.mem_biUnion.mpr
            ⟨v,by simpa using (InDeg2DAG.mem_preds G).mp hw,Finset.mem_erase.mpr ⟨hwne,hp⟩⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,by simp [badDegree,hwbad],hmem⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨v,by simp [missingPred,hi],hp⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (by simp [A,badDegree,hd])))
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_univ,Fintype.card_fin] at hcard
  have hU1 := Finset.card_union_le (regularSet G) A
  have hU2 := Finset.card_union_le ((regularSet G) ∪ A) B
  have hU3 := Finset.card_union_le (((regularSet G) ∪ A) ∪ B) C
  have hA : A.card ≤ defT G := bad_card G
  have hB : B.card ≤ defD G := missing_union_card G
  have hC : C.card ≤ 3 * defT G := bad_beside_card G
  omega

theorem charged_card : (chargedRegular G).card ≤ 2*(smallSet G).card := by
  classical
  have hsub : chargedRegular G ⊆ (smallSet G).biUnion G.preds := by
    intro u hu
    simp only [chargedRegular,Finset.mem_filter,charged] at hu
    obtain ⟨v,hv,hs⟩ := hu.2
    exact Finset.mem_biUnion.mpr ⟨v,by simp [smallSet,hs],
      by simpa using (InDeg2DAG.mem_children G).mp hv⟩
  exact (Finset.card_le_card hsub).trans (by
    rw [Nat.mul_comm]
    exact Finset.card_biUnion_le_card_mul _ _ 2 (fun v _ => G.preds_card_le_two v))

theorem regular_card_split :
    (regularSet G).card = (chargedRegular G).card + (restRegular G).card := by
  classical
  have hdisj : Disjoint (chargedRegular G) (restRegular G) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    exact (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hv).2
  have hcover : chargedRegular G ∪ restRegular G = regularSet G := by
    ext v
    simp only [Finset.mem_union,chargedRegular,restRegular,Finset.mem_filter]
    constructor
    · intro h
      exact h.elim And.left And.left
    · intro h
      by_cases hc : charged G v
      · exact Or.inl ⟨h,hc⟩
      · exact Or.inr ⟨h,hc⟩
  rw [← hcover,Finset.card_union_of_disjoint hdisj]

end DagDepth.Cover175
