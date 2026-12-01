import DagDepth.Basic

open Finset
open scoped BigOperators

namespace DagDepth

variable {n : ℕ} (G : InDeg2DAG n)

/-- A retained path of exactly r edges ending at v. Strict order guarantees
    all vertices on the path are distinct. -/
def Back (S : Finset (Fin n)) : ℕ → Fin n → Prop
  | 0, v => v ∉ S
  | r+1, v => v ∉ S ∧ ∃ u, G.edge u v ∧ Back S r u

def NoDirPathOfLen (S : Finset (Fin n)) (h : ℕ) : Prop :=
  ∀ v, ¬Back G S h v

noncomputable def ancestors (v : Fin n) : ℕ → Finset (Fin n)
  | 0 => {v}
  | a+1 => insert v ((G.preds v).biUnion fun u => ancestors u a)

theorem self_mem_ancestors (v : Fin n) (a : ℕ) : v ∈ ancestors G v a := by
  cases a <;> simp [ancestors]

theorem mem_ancestors_step {u v w : Fin n} {a : ℕ} (h : G.edge u v)
    (hw : w ∈ ancestors G u a) : w ∈ ancestors G v (a+1) := by
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨u, (G.mem_preds).mpr h, hw⟩)

theorem card_ancestors (a : ℕ) : ∀ v, (ancestors G v a).card + 1 ≤ 2^(a+1) := by
  induction a with
  | zero => intro v; simp [ancestors]
  | succ a ih =>
    intro v
    classical
    have hsum : (∑ u ∈ G.preds v, (ancestors G u a).card) ≤
        (G.preds v).card * (2^(a+1)-1) := by
      simpa using (Finset.sum_le_sum (s := G.preds v)
        (fun u _ => show (ancestors G u a).card ≤ 2^(a+1)-1 by
          have := ih u
          omega))
    have hprod := Nat.mul_le_mul_right (2^(a+1)-1) (G.preds_card_le_two v)
    have hins := Finset.card_insert_le v ((G.preds v).biUnion (fun u => ancestors G u a))
    have hbi := Finset.card_biUnion_le (s := G.preds v) (t := fun u => ancestors G u a)
    have hp : 0 < (2:ℕ)^(a+1) := by positivity
    rw [show a+1+1 = (a+1)+1 by omega, pow_succ]
    change (insert v ((G.preds v).biUnion fun u => ancestors G u a)).card + 1 ≤ _
    omega

theorem mono_shorten {c : Color n} {b : Bool} {r s : ℕ} {v : Fin n}
    (h : Mono G c b r v) (hs : s ≤ r) : Mono G c b s v := by
  induction r generalizing s v with
  | zero =>
    obtain rfl : s = 0 := by omega
    exact h
  | succ r ih =>
    rcases h with ⟨hc,u,hu,hm⟩
    cases s with
    | zero => exact hc
    | succ s => exact ⟨hc,u,hu,ih hm (by omega)⟩

theorem back_avoid {S T : Finset (Fin n)} (h : S ⊆ T) {r : ℕ} {v : Fin n}
    (hp : Back G T r v) : Back G S r v := by
  induction r generalizing v with
  | zero => exact fun hv => hp (h hv)
  | succ r ih =>
    rcases hp with ⟨hv,u,he,hu⟩
    exact ⟨fun hs => hv (h hs),u,he,ih hu⟩

theorem back_current_not_mem {S : Finset (Fin n)} {r : ℕ} {v : Fin n}
    (hp : Back G S r v) : v ∉ S := by cases r with
  | zero => exact hp
  | succ r => exact hp.1

theorem back_true_mono {c : Color n} {S : Finset (Fin n)} (hc : Covers G c S)
    {r : ℕ} {v : Fin n} (hp : Back G S r v) (hv : c v = true) :
    Mono G c true r v := by
  induction r generalizing v with
  | zero => exact hv
  | succ r ih =>
    rcases hp with ⟨hn,u,he,hu⟩
    have hcu : c u = true := by
      cases h : c u with
      | true => rfl
      | false =>
        rcases hc he h hv with hh | hh
        · exact ((back_current_not_mem G hu) hh).elim
        · exact (hn hh).elim
    exact ⟨hv,u,he,ih hu hcu⟩

theorem back_split {c : Color n} {S : Finset (Fin n)} (hc : Covers G c S)
    (a b : ℕ) {v : Fin n} (hp : Back G S (a+b) v) :
    Mono G c (c v) a v ∨ ∃ w ∈ ancestors G v a, Mono G c (c w) b w := by
  induction a generalizing v with
  | zero => exact Or.inl rfl
  | succ a ih =>
    rw [Nat.succ_add] at hp
    rcases hp with ⟨hn,u,he,hu⟩
    by_cases hsame : c u = c v
    · rcases ih hu with hm | ⟨w,hw,hm⟩
      · rw [hsame] at hm
        exact Or.inl ⟨rfl,u,he,hm⟩
      · exact Or.inr ⟨w,mem_ancestors_step G he hw,hm⟩
    · have hcu : c u = true := by
        cases h : c u with
        | true => rfl
        | false =>
          have hv : c v = true := by cases hv : c v <;> simp_all
          rcases hc he h hv with hh | hh
          · exact ((back_current_not_mem G hu) hh).elim
          · exact (hn hh).elim
      have hm := mono_shorten G (back_true_mono G hc hu hcu) (s := b) (by omega)
      rw [← hcu] at hm
      exact Or.inr ⟨u,mem_ancestors_step G he (self_mem_ancestors G u a),hm⟩

noncomputable def cutLong (C : Finset (Fin n)) (h : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => Back G C h v)

theorem remove_long_endpoints (C : Finset (Fin n)) (h : ℕ) :
    NoDirPathOfLen G (C ∪ cutLong G C h) h := by
  classical
  intro v hv
  have hb := back_avoid G (S := C) (T := C ∪ cutLong G C h)
    (fun _ hx => Finset.mem_union_left _ hx) hv
  have hmem : v ∈ cutLong G C h := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  exact back_current_not_mem G hv (Finset.mem_union_right _ hmem)

end DagDepth
