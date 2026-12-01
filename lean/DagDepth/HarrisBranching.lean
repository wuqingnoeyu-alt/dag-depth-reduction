import DagDepth.Basic

namespace DagDepth

open scoped BigOperators

private theorem avg_equiv {n : ℕ} (e : Color n ≃ Color n) (f : Color n → ℚ) :
    avg (fun c => f (e c)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp e f]

private def prepend {n : ℕ} (b : Bool) (c : Color n) : Color (n+1) := Fin.cases b c

private def cubeSplit (n : ℕ) : Bool × Color n ≃ Color (n+1) where
  toFun p := prepend p.1 p.2
  invFun c := (c 0, fun i => c i.succ)
  left_inv p := by cases p; simp [prepend]
  right_inv c := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [prepend]

private theorem avg_split {n : ℕ} (f : Color (n+1) → ℚ) :
    avg f = (avg (fun c => f (prepend false c)) + avg (fun c => f (prepend true c))) / 2 := by
  unfold avg
  rw [← Equiv.sum_comp (cubeSplit n) f, Fintype.sum_prod_type]
  simp only [cubeSplit, Equiv.coe_fn_mk, Fintype.sum_bool, pow_succ]
  rw [← add_div, div_div, add_comm]

private theorem avg_zero_dim (f : Color 0 → ℚ) : avg f = f (fun i => Fin.elim0 i) := by
  classical
  let c₀ : Color 0 := fun i => Fin.elim0 i
  have hsingle : (Finset.univ : Finset (Color 0)) = {c₀} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i
    exact Fin.elim0 i
  rw [avg, hsingle]
  simp [c₀]

private theorem prepend_mono {n : ℕ} {a b : Bool} {c d : Color n}
    (h₀ : a ≤ b) (ht : ∀ i, c i ≤ d i) (i : Fin (n+1)) :
    prepend a c i ≤ prepend b d i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [prepend] using h₀
  · simpa [prepend] using ht j

/-- Harris's inequality on a uniformly sampled Boolean cube, proved by conditioning
on the first bit. The codomain order alone requires no nonnegativity assumption. -/
theorem harris_avg {n : ℕ} (f g : Color n → ℚ)
    (hf : ∀ c d, (∀ i, c i ≤ d i) → f c ≤ f d)
    (hg : ∀ c d, (∀ i, c i ≤ d i) → g c ≤ g d) :
    avg f * avg g ≤ avg (fun c => f c * g c) := by
  induction n with
  | zero => simp only [avg_zero_dim, le_refl]
  | succ n ih =>
    let f₀ : Color n → ℚ := fun c => f (prepend false c)
    let f₁ : Color n → ℚ := fun c => f (prepend true c)
    let g₀ : Color n → ℚ := fun c => g (prepend false c)
    let g₁ : Color n → ℚ := fun c => g (prepend true c)
    have lower := ih f₀ g₀
      (fun c d h => hf _ _ (prepend_mono (by decide) h))
      (fun c d h => hg _ _ (prepend_mono (by decide) h))
    have upper := ih f₁ g₁
      (fun c d h => hf _ _ (prepend_mono (by decide) h))
      (fun c d h => hg _ _ (prepend_mono (by decide) h))
    have hF : avg f₀ ≤ avg f₁ := avg_mono fun c =>
      hf _ _ (prepend_mono (by decide) (fun _ => le_rfl))
    have hG : avg g₀ ≤ avg g₁ := avg_mono fun c =>
      hg _ _ (prepend_mono (by decide) (fun _ => le_rfl))
    have hCross := mul_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr hG)
    rw [avg_split f, avg_split g, avg_split (fun c => f c * g c)]
    change ((avg f₀ + avg f₁) / 2) * ((avg g₀ + avg g₁) / 2) ≤
      (avg (fun c => f₀ c * g₀ c) + avg (fun c => f₁ c * g₁ c)) / 2
    nlinarith [lower, upper, hCross]

private def normalizeColor {n : ℕ} (b : Bool) : Color n ≃ Color n where
  toFun c i := if b then c i else !(c i)
  invFun c i := if b then c i else !(c i)
  left_inv c := by cases b <;> funext i <;> simp
  right_inv c := by cases b <;> funext i <;> simp

private theorem normalizeColor_eq {n : ℕ} (b : Bool) (c : Color n) (i : Fin n) :
    normalizeColor b c i = b ↔ c i = true := by
  cases b <;> cases h : c i <;> simp [normalizeColor, h]

private theorem indicator_mono' {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp_all [ind]

private theorem indicator_and {p q : Prop} : ind (p ∧ q) = ind p * ind q := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

/-- Both events are increasing in the indicators for their common target color b.
Taking b=false therefore treats decreasing events in the original color bits. -/
theorem harris_prob {n : ℕ} (b : Bool) (p q : Color n → Prop)
    (hp : ∀ c d, (∀ i, c i = b → d i = b) → p c → p d)
    (hq : ∀ c d, (∀ i, c i = b → d i = b) → q c → q d) :
    prob p * prob q ≤ prob (fun c => p c ∧ q c) := by
  let e := normalizeColor (n := n) b
  have norm_mono (c d : Color n) (h : ∀ i, c i ≤ d i) :
      ∀ i, e c i = b → e d i = b := by
    intro i hi
    have hc := (normalizeColor_eq b c i).1 hi
    apply (normalizeColor_eq b d i).2
    have hd := h i
    rw [hc] at hd
    exact Bool.eq_true_of_true_le hd
  have H := harris_avg (fun c => ind (p (e c))) (fun c => ind (q (e c)))
    (fun c d h => indicator_mono' (hp _ _ (norm_mono c d h)))
    (fun c d h => indicator_mono' (hq _ _ (norm_mono c d h)))
  rw [show (fun c => ind (p (e c)) * ind (q (e c))) =
    (fun c => ind (p (e c) ∧ q (e c))) from funext (fun _ => indicator_and.symm),
    avg_equiv e (fun c => ind (p c)), avg_equiv e (fun c => ind (q c)),
    avg_equiv e (fun c => ind (p c ∧ q c))] at H
  exact H

private def flipAt {n : ℕ} (v : Fin n) (c : Color n) : Color n :=
  fun i => if i = v then !(c i) else c i

private def flipEquiv {n : ℕ} (v : Fin n) : Color n ≃ Color n where
  toFun := flipAt v
  invFun := flipAt v
  left_inv c := by funext i; by_cases h : i = v <;> simp [flipAt, h]
  right_inv c := by funext i; by_cases h : i = v <;> simp [flipAt, h]

private theorem prob_pin {n : ℕ} (v : Fin n) (b : Bool) (p : Color n → Prop)
    (h : ∀ c, p (flipAt v c) ↔ p c) :
    prob (fun c => c v = b ∧ p c) = prob p / 2 := by
  classical
  have partition : prob (fun c => c v = b ∧ p c) + prob (fun c => c v = !b ∧ p c) =
      prob p := by
    unfold prob
    rw [← avg_add]
    congr 1
    funext c
    by_cases hpc : p c <;> cases cb : c v <;> cases b <;> simp [ind, hpc, cb]
  have matchParts : prob (fun c => c v = !b ∧ p c) = prob (fun c => c v = b ∧ p c) := by
    unfold prob
    rw [← avg_equiv (flipEquiv v) (fun c => ind (c v = !b ∧ p c))]
    congr 1
    funext c
    change ind (flipAt v c v = !b ∧ p (flipAt v c)) = ind (c v = b ∧ p c)
    simp only [h]
    cases b <;> cases hv : c v <;> simp [flipAt, hv]
  linarith

private theorem prob_true' (n : ℕ) : prob (n := n) (fun _ => True) = 1 := by
  simp only [prob, ind_true, avg_const]

private theorem prob_false' (n : ℕ) : prob (n := n) (fun _ => False) = 0 := by
  simp [prob, avg, ind]

private theorem prob_or_eq {n : ℕ} (p q : Color n → Prop) :
    prob (fun c => p c ∨ q c) + prob (fun c => p c ∧ q c) = prob p + prob q := by
  classical
  unfold prob
  rw [← avg_add, ← avg_add]
  congr 1
  funext c
  by_cases hp : p c <;> by_cases hq : q c <;> simp [ind, hp, hq]

def monoBound : ℕ → ℚ
  | 0 => 1/2
  | r+1 => monoBound r - (monoBound r)^2/2

theorem monoBound_pos (r : ℕ) : 0 < monoBound r := by
  have both (s : ℕ) : 0 < monoBound s ∧ monoBound s ≤ 1/2 := by
    induction s with
    | zero => norm_num [monoBound]
    | succ s ih =>
      rw [monoBound]
      constructor
      · have H := mul_pos ih.1 (show 0 < 1 - monoBound s / 2 by linarith [ih.2])
        nlinarith
      · nlinarith [ih.2, sq_nonneg (monoBound s)]
  exact (both r).1

theorem monoBound_nonneg (r : ℕ) : 0 ≤ monoBound r := (monoBound_pos r).le

theorem monoBound_le_half (r : ℕ) : monoBound r ≤ 1/2 := by
  induction r with
  | zero => norm_num [monoBound]
  | succ r ih => rw [monoBound]; nlinarith [sq_nonneg (monoBound r)]

private theorem inv_monoBound_ge (r : ℕ) : ((r : ℚ)+4)/2 ≤ 1/monoBound r := by
  induction r with
  | zero => norm_num [monoBound]
  | succ r ih =>
    let u := monoBound r
    have hu : 0 < u := monoBound_pos r
    have hs : 0 < u-u^2/2 := monoBound_pos (r+1)
    have hcalc : (1/u + 1/2) * (u-u^2/2) = 1-u^2/4 := by
      field_simp [ne_of_gt hu]
      ring
    have hstep : 1/u + 1/2 ≤ 1/(u-u^2/2) := by
      apply (le_div_iff₀ hs).2
      rw [hcalc]
      nlinarith [sq_nonneg u]
    change ((r : ℚ)+4)/2 ≤ 1/u at ih
    change ((↑(r+1) : ℚ)+4)/2 ≤ 1/(u-u^2/2)
    push_cast
    linarith

theorem monoBound_le (r : ℕ) : monoBound r ≤ 2/((r : ℚ)+4) := by
  apply (le_div_iff₀ (by positivity : (0:ℚ) < (r:ℚ)+4)).2
  have H := (le_div_iff₀ (monoBound_pos r)).1 (inv_monoBound_ge r)
  nlinarith

private theorem mono_increasing {n : ℕ} (G : InDeg2DAG n) (b : Bool) (r : ℕ)
    (c d : Color n) (h : ∀ i, c i = b → d i = b) (v : Fin n) :
    Mono G c b r v → Mono G d b r v := by
  induction r generalizing v with
  | zero => exact h v
  | succ r ih =>
    rintro ⟨hc, u, huv, hup⟩
    exact ⟨h v hc, u, huv, ih u hup⟩

private theorem mono_below {n : ℕ} (G : InDeg2DAG n) (b : Bool) (r : ℕ)
    (c d : Color n) (v : Fin n) (h : ∀ i, i ≤ v → c i = d i) :
    Mono G c b r v ↔ Mono G d b r v := by
  induction r generalizing v with
  | zero => change c v = b ↔ d v = b; rw [h v le_rfl]
  | succ r ih =>
    change (c v = b ∧ ∃ u, G.edge u v ∧ Mono G c b r u) ↔
      (d v = b ∧ ∃ u, G.edge u v ∧ Mono G d b r u)
    rw [h v le_rfl]
    constructor
    · rintro ⟨hv, u, huv, hu⟩
      exact ⟨hv, u, huv,
        (ih u (fun i hi => h i (hi.trans (G.ordered huv).le))).1 hu⟩
    · rintro ⟨hv, u, huv, hu⟩
      exact ⟨hv, u, huv,
        (ih u (fun i hi => h i (hi.trans (G.ordered huv).le))).2 hu⟩

/-- Predecessor sharing creates positive, not negative, association. -/
theorem prob_mono_le {n : ℕ} (G : InDeg2DAG n) (b : Bool) (r : ℕ) (v : Fin n) :
    prob (fun c => Mono G c b r v) ≤ monoBound r := by
  induction r generalizing v with
  | zero =>
    change prob (fun c => c v = b) ≤ 1/2
    have h := prob_pin v b (fun _ => True) (by simp)
    simp only [and_true, prob_true'] at h
    rw [h]
  | succ r ih =>
    let P := fun (c : Color n) => ∃ u, G.edge u v ∧ Mono G c b r u
    have hFlip : ∀ c, P (flipAt v c) ↔ P c := by
      intro c
      dsimp [P]
      constructor
      · rintro ⟨u, huv, hu⟩
        have hc (i : Fin n) (hi : i ≤ u) : flipAt v c i = c i := by
          simp [flipAt, ne_of_lt (lt_of_le_of_lt hi (G.ordered huv))]
        exact ⟨u, huv, (mono_below G b r _ _ u hc).1 hu⟩
      · rintro ⟨u, huv, hu⟩
        have hc (i : Fin n) (hi : i ≤ u) : flipAt v c i = c i := by
          simp [flipAt, ne_of_lt (lt_of_le_of_lt hi (G.ordered huv))]
        exact ⟨u, huv, (mono_below G b r _ _ u hc).2 hu⟩
    have hpin := prob_pin v b P hFlip
    change prob (fun c => c v = b ∧ P c) ≤ monoBound (r+1)
    rw [hpin, monoBound]
    suffices H : prob P ≤ 2 * monoBound r - (monoBound r)^2 by linarith
    let s := G.preds v
    have hs : s.card ≤ 2 := G.preds_card_le_two v
    have hsCases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    have hP : P = fun c => ∃ u ∈ s, Mono G c b r u := by
      funext c
      dsimp [P, s]
      simp only [InDeg2DAG.mem_preds]
    have hU := monoBound_nonneg r
    have hH := monoBound_le_half r
    rcases hsCases with hn | hn | hn
    · have he := Finset.card_eq_zero.mp hn
      simp [hP, he, prob_false']
      nlinarith [mul_nonneg hU (show 0 ≤ 2-monoBound r by linarith)]
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hn
      simp [hP, hu]
      have hh := mul_nonneg hU (show 0 ≤ 1-monoBound r by linarith)
      nlinarith [ih u]
    · obtain ⟨u, w, _, he⟩ := Finset.card_eq_two.mp hn
      simp only [hP, he, Finset.mem_insert, Finset.mem_singleton,
        or_and_right, exists_or, exists_eq_left]
      let p := fun (c : Color n) => Mono G c b r u
      let q := fun (c : Color n) => Mono G c b r w
      change prob (fun c => p c ∨ q c) ≤ _
      have Hpq := harris_prob b p q
        (fun c d h => mono_increasing G b r c d h u)
        (fun c d h => mono_increasing G b r c d h w)
      have hsum := prob_or_eq p q
      have pu : prob p ≤ monoBound r := ih u
      have qu : prob q ≤ monoBound r := ih w
      have h₁ := mul_nonneg (sub_nonneg.mpr pu) (show 0 ≤ 1-prob q by linarith)
      have h₂ := mul_nonneg (sub_nonneg.mpr qu) (show 0 ≤ 1-monoBound r by linarith)
      nlinarith

end DagDepth
