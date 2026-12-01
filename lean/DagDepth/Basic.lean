import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg

open scoped BigOperators
open Finset

namespace DagDepth

structure InDeg2DAG (n : ℕ) where
  edge : Fin n → Fin n → Prop
  edgeDecidable : DecidableRel edge
  ordered : ∀ {u v}, edge u v → u < v
  indegree_le_two : ∀ v,
    (@Finset.filter (Fin n) (fun u => edge u v) (fun u => edgeDecidable u v) Finset.univ).card ≤ 2

namespace InDeg2DAG
variable {n : ℕ} (G : InDeg2DAG n)

def preds (v : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun u => G.edge u v) (fun u => G.edgeDecidable u v) Finset.univ

def children (u : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun v => G.edge u v) (G.edgeDecidable u) Finset.univ

@[simp] theorem mem_preds {u v : Fin n} : u ∈ G.preds v ↔ G.edge u v := by
  simp [preds]

@[simp] theorem mem_children {u v : Fin n} : v ∈ G.children u ↔ G.edge u v := by
  simp [children]

theorem preds_card_le_two (v : Fin n) : (G.preds v).card ≤ 2 := G.indegree_le_two v

theorem sum_children_card :
    (∑ u : Fin n, (G.children u).card) = ∑ v : Fin n, (G.preds v).card := by
  classical
  simp only [children, preds, Finset.card_filter]
  exact Finset.sum_comm

end InDeg2DAG

abbrev Color (n : ℕ) := Fin n → Bool

noncomputable def ind (p : Prop) : ℚ := by
  classical
  exact if p then 1 else 0

@[simp] theorem ind_true : ind True = 1 := by simp [ind]
@[simp] theorem ind_false : ind False = 0 := by simp [ind]
theorem ind_of_pos {p : Prop} (hp : p) : ind p = 1 := by classical exact if_pos hp
theorem ind_of_neg {p : Prop} (hp : ¬p) : ind p = 0 := by classical exact if_neg hp

noncomputable def avg {n : ℕ} (f : Color n → ℚ) : ℚ :=
  (∑ c : Color n, f c) / (2 : ℚ)^n

noncomputable def prob {n : ℕ} (p : Color n → Prop) : ℚ :=
  avg (fun c => ind (p c))

theorem avg_add {n : ℕ} (f g : Color n → ℚ) :
    avg (fun c => f c + g c) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_sub {n : ℕ} (f g : Color n → ℚ) :
    avg (fun c => f c - g c) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_const {n : ℕ} (x : ℚ) : avg (fun _ : Color n => x) = x := by
  simp [avg, Fintype.card_fun, nsmul_eq_mul]

theorem avg_mul_const {n : ℕ} (f : Color n → ℚ) (x : ℚ) :
    avg (fun c => f c * x) = avg f * x := by
  rw [avg, ← Finset.sum_mul, avg]
  ring

theorem avg_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Color n → ℚ) :
    avg (fun c => ∑ x ∈ s, f x c) = ∑ x ∈ s, avg (f x) := by
  simp only [avg, ← Finset.sum_div]
  congr 1
  exact Finset.sum_comm

theorem avg_mono {n : ℕ} {f g : Color n → ℚ} (h : ∀ c, f c ≤ g c) :
    avg f ≤ avg g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => h c) (by positivity)

theorem prob_mono {n : ℕ} {p q : Color n → Prop} (h : ∀ c, p c → q c) :
    prob p ≤ prob q := by
  classical
  apply avg_mono
  intro c
  by_cases hp : p c
  · simp [ind_of_pos hp, ind_of_pos (h c hp)]
  · by_cases hq : q c <;> simp [ind, hp, hq]

theorem prob_or_le {n : ℕ} (p q : Color n → Prop) :
    prob (fun c => p c ∨ q c) ≤ prob p + prob q := by
  rw [prob, prob, prob, ← avg_add]
  apply avg_mono
  intro c
  classical
  by_cases hp : p c <;> by_cases hq : q c <;> simp [ind, hp, hq]

theorem prob_as_card {n : ℕ} (p : Color n → Prop) [DecidablePred p] :
    prob p = (Fintype.card {c : Color n // p c} : ℚ) / (2 : ℚ)^n := by
  classical
  rw [Fintype.card_subtype]
  unfold prob avg
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi <;> simp [ind, hi]

/-- Restrict prescribed colorings to their free coordinates. -/
noncomputable def freeColorEquiv {n : ℕ} (s : Finset (Fin n)) (b : Color n) :
    {c : Color n // ∀ i ∈ s, c i = b i} ≃ ({i : Fin n // i ∉ s} → Bool) := by
  classical
  refine { toFun := fun c i => c.1 i.1
           invFun := fun f => ⟨fun i => if hi : i ∈ s then b i else f ⟨i,hi⟩, ?_⟩
           left_inv := ?_, right_inv := ?_ }
  · intro i hi
    simp [hi]
  · intro c
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · simp [hi, c.2 i hi]
    · simp [hi]
  · intro f
    funext i
    simp [i.2]

theorem prob_prescribe {n : ℕ} (s : Finset (Fin n)) (b : Color n) :
    prob (fun c => ∀ i ∈ s, c i = b i) = (1/2 : ℚ)^s.card := by
  classical
  rw [prob_as_card]
  have hfree : Fintype.card {c : Color n // ∀ i ∈ s, c i = b i} =
      Fintype.card ({i : Fin n // i ∉ s} → Bool) :=
    Fintype.card_congr (freeColorEquiv s b)
  erw [hfree]
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl]
  have hsub : Fintype.card {i : Fin n // i ∈ s} = s.card := by
    exact Fintype.card_coe s
  rw [hsub, Fintype.card_fin]
  push_cast
  have hn : (n-s.card)+s.card = n := by
    have := Finset.card_le_univ s
    simp at this
    omega
  have hpow : (2 : ℚ)^n = (2 : ℚ)^(n-s.card) * (2 : ℚ)^s.card := by
    rw [← pow_add, hn]
  rw [hpow, div_pow]
  have hne : (2 : ℚ)^(n-s.card) ≠ 0 := by positivity
  field_simp

theorem prob_finset_exists_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (p : ι → Color n → Prop) :
    prob (fun c => ∃ i ∈ s, p i c) ≤ ∑ i ∈ s, prob (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prob, avg, ind]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h : (fun c => ∃ j ∈ insert i s, p j c) =
        (fun c => p i c ∨ ∃ j ∈ s, p j c) := by
      funext c
      apply propext
      simp [Finset.mem_insert, or_and_right, exists_or]
    rw [h]
    exact (prob_or_le _ _).trans (add_le_add_left ih _)

theorem avg_exists_le {n : ℕ} (f : Color n → ℚ) : ∃ c, f c ≤ avg f := by
  classical
  obtain ⟨c,hc,hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Color n)) f Finset.univ_nonempty
  exact ⟨c, by simpa [avg_const] using
    (avg_mono (f := fun _ => f c) (g := f) (fun d => hmin d (mem_univ _)))⟩

open scoped Classical in
theorem avg_card_filter {n : ℕ} {ι : Type*} (s : Finset ι)
    (p : ι → Color n → Prop) :
    avg (fun c => ((s.filter (fun i => p i c)).card : ℚ)) =
      ∑ i ∈ s, prob (p i) := by
  classical
  unfold prob
  rw [← avg_sum s (fun i c => ind (p i c))]
  congr 1
  funext c
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi <;> simp [ind, hi]

def Covers {n : ℕ} (G : InDeg2DAG n) (c : Color n) (S : Finset (Fin n)) : Prop :=
  ∀ ⦃u v⦄, G.edge u v → c u = false → c v = true → u ∈ S ∨ v ∈ S

def Mono {n : ℕ} (G : InDeg2DAG n) (c : Color n) (b : Bool) :
    ℕ → Fin n → Prop
  | 0, v => c v = b
  | r+1, v => c v = b ∧ ∃ u, G.edge u v ∧ Mono G c b r u

end DagDepth
