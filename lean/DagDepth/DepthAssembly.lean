import DagDepth.MonotonePath
import DagDepth.HarrisBranching

open Finset
open scoped BigOperators

namespace DagDepth

variable {n : ℕ} (G : InDeg2DAG n)

theorem prob_mono_actual_le (a : ℕ) (v : Fin n) :
    prob (fun c => Mono G c (c v) a v) ≤ 2 * monoBound a := by
  have h : ∀ c : Color n, Mono G c (c v) a v →
      Mono G c false a v ∨ Mono G c true a v := by
    intro c hc
    cases hv : c v with
    | false => exact Or.inl (by simpa only [hv] using hc)
    | true => exact Or.inr (by simpa only [hv] using hc)
  calc
    _ ≤ prob (fun c => Mono G c false a v ∨ Mono G c true a v) := prob_mono h
    _ ≤ prob (fun c => Mono G c false a v) + prob (fun c => Mono G c true a v) :=
      prob_or_le _ _
    _ ≤ 2 * monoBound a := by linarith [prob_mono_le G false a v, prob_mono_le G true a v]

theorem prob_retained_back_le (C : Color n → Finset (Fin n))
    (hC : ∀ c, Covers G c (C c)) (a b : ℕ) (v : Fin n) :
    prob (fun c => Back G (C c) (a+b) v) ≤
      2 * monoBound a + (2:ℚ)^(a+2) * monoBound b := by
  calc
    _ ≤ prob (fun c => Mono G c (c v) a v ∨
        ∃ w ∈ ancestors G v a, Mono G c (c w) b w) :=
      prob_mono fun c h => back_split G (hC c) a b h
    _ ≤ prob (fun c => Mono G c (c v) a v) +
        prob (fun c => ∃ w ∈ ancestors G v a, Mono G c (c w) b w) := prob_or_le _ _
    _ ≤ 2 * monoBound a + ∑ w ∈ ancestors G v a, prob (fun c => Mono G c (c w) b w) :=
      add_le_add (prob_mono_actual_le G a v) (prob_finset_exists_le _ _)
    _ ≤ 2 * monoBound a + ∑ _w ∈ ancestors G v a, 2 * monoBound b :=
      add_le_add_left (Finset.sum_le_sum fun w _ => prob_mono_actual_le G b w) _
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply add_le_add_left
      have hc0 : (ancestors G v a).card ≤ 2^(a+1) :=
        (Nat.le_succ _).trans (card_ancestors G a v)
      have hc : ((ancestors G v a).card : ℚ) ≤ (2:ℚ)^(a+1) := by exact_mod_cast hc0
      calc
        _ ≤ (2:ℚ)^(a+1) * (2 * monoBound b) :=
          mul_le_mul_of_nonneg_right hc (by have := monoBound_nonneg b; positivity)
        _ = _ := by rw [show a+2 = (a+1)+1 by omega, pow_succ]; ring

def depthA (ε : ℚ) : ℕ := max 1 ⌈8/ε⌉₊
def depthB (ε : ℚ) : ℕ := max 1 ⌈(2:ℚ)^(depthA ε+4)/ε⌉₊
def depthH (ε : ℚ) : ℕ := depthA ε + depthB ε

theorem depthH_pos (ε : ℚ) : 0 < depthH ε := by
  unfold depthH depthA
  omega

theorem depth_error_le {ε : ℚ} (hε : 0 < ε) :
    2 * monoBound (depthA ε) + (2:ℚ)^(depthA ε+2) * monoBound (depthB ε) ≤ ε := by
  have ha : 8/ε ≤ (depthA ε : ℚ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right 1 ⌈(8:ℚ)/ε⌉₊))
  have hb : (2:ℚ)^(depthA ε+4)/ε ≤ (depthB ε : ℚ) := (Nat.le_ceil _).trans (by
    apply Nat.cast_le.mpr
    unfold depthB
    exact le_max_right _ _)
  have ha' := (div_le_iff₀ hε).mp ha
  have hb' := (div_le_iff₀ hε).mp hb
  have h₁ : 2 * monoBound (depthA ε) ≤ ε/2 := by
    calc
      _ ≤ 2 * (2 / ((depthA ε : ℚ)+4)) :=
        mul_le_mul_of_nonneg_left (monoBound_le _) (by norm_num)
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity)).mpr
        linarith
  have h₂ : (2:ℚ)^(depthA ε+2) * monoBound (depthB ε) ≤ ε/2 := by
    calc
      _ ≤ (2:ℚ)^(depthA ε+2) * (2 / ((depthB ε : ℚ)+4)) :=
        mul_le_mul_of_nonneg_left (monoBound_le _) (by positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity)).mpr
        rw [show depthA ε+4=(depthA ε+2)+2 by omega, pow_add] at hb'
        norm_num at hb'
        linarith
  linarith

theorem realize_cover_budget {α ε : ℚ} (hε : 0 < ε)
    (C : Color n → Finset (Fin n)) (hC : ∀ c, Covers G c (C c))
    (hbudget : avg (fun c => ((C c).card : ℚ)) ≤ α * n) :
    ∃ S : Finset (Fin n), (S.card : ℚ) ≤ (α+ε)*n ∧ NoDirPathOfLen G S (depthH ε) := by
  classical
  let B := fun c => cutLong G (C c) (depthH ε)
  have hb : avg (fun c => ((B c).card : ℚ)) ≤ ε*n := by
    change avg (fun c => (((Finset.univ : Finset (Fin n)).filter
      (fun v => Back G (C c) (depthH ε) v)).card : ℚ)) ≤ _
    rw [avg_card_filter]
    calc
      _ ≤ ∑ _v : Fin n, ε := Finset.sum_le_sum fun v _ =>
        (prob_retained_back_le G C hC (depthA ε) (depthB ε) v).trans (depth_error_le hε)
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hall : avg (fun c => (((C c ∪ B c).card : ℚ))) ≤ (α+ε)*n := calc
    _ ≤ avg (fun c => ((C c).card : ℚ) + ((B c).card : ℚ)) := by
      apply avg_mono
      intro c
      exact_mod_cast Finset.card_union_le (C c) (B c)
    _ ≤ _ := by rw [avg_add, add_mul]; exact add_le_add hbudget hb
  obtain ⟨c,hc⟩ := avg_exists_le (fun c => (((C c ∪ B c).card : ℚ)))
  exact ⟨C c ∪ B c, hc.trans hall, remove_long_endpoints G (C c) (depthH ε)⟩

end DagDepth
