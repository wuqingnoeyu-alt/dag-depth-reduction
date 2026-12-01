import DagDepth.Cover175Budget

/-! # Classifying good centers into charged coincidences and ≤7-site restoration events. -/

open scoped BigOperators
namespace DagDepth.Cover175

variable {n : ℕ} (G : InDeg2DAG n)

def regular (u : Fin n) : Prop :=
  degree G u = 2 ∧ ∀ v ∈ G.children u, (G.preds v).card = 2 ∧
    ∀ w ∈ G.preds v, degree G w = 2

noncomputable def regularSet : Finset (Fin n) := by
  classical exact Finset.univ.filter (regular G)

def charged (u : Fin n) : Prop :=
  ∃ v ∈ G.children u, small G v

noncomputable def chargedRegular : Finset (Fin n) := by
  classical exact (regularSet G).filter (charged G)

noncomputable def restRegular : Finset (Fin n) := by
  classical exact (regularSet G).filter (fun u => ¬ charged G u)

private theorem pair_of_mem {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {u : ι} (hu : u ∈ s) (hc : s.card = 2) :
    ∃ w, u ≠ w ∧ s = {u,w} := by
  have hcard := Finset.card_erase_add_one hu
  have h1 : (s.erase u).card = 1 := by omega
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp h1
  have hwu : w ≠ u := by
    have h : w ∈ s.erase u := by simp [hw]
    exact (Finset.mem_erase.mp h).1
  exact ⟨w,Ne.symm hwu, by rw [← Finset.insert_erase hu,hw]⟩

private theorem small_of_overlap
    {v u a j t : Fin n}
    (hne : u ≠ a) (hp : G.preds v = {u,a})
    (hu : G.children u = {v,j}) (ha : G.children a = {v,t})
    (hvj : v ≠ j) (hvt : v ≠ t)
    (h : a = j ∨ j = t) : small G v := by
  have huc : degree G u = 2 := by simp [degree, hu, hvj]
  have hac : degree G a = 2 := by simp [degree, ha, hvt]
  refine ⟨by simp [hp,hne],?_,?_⟩
  · intro w hw
    simp [hp] at hw
    rcases hw with rfl | rfl <;> assumption
  · have he : reqZeros G v = {u,a,j,t} := by
      ext w
      simp only [reqZeros, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase,
        hp,Finset.mem_insert,Finset.mem_singleton,hu,ha]
      constructor
      · intro h'
        rcases h' with (h' | h') | ⟨z,hz,hw,hzw⟩
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · rcases hz with hz | hz
          · rw [hz,hu] at hzw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzw
            exact Or.inr (Or.inr (Or.inl (hzw.resolve_left hw)))
          · rw [hz,ha] at hzw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzw
            exact Or.inr (Or.inr (Or.inr (hzw.resolve_left hw)))
      · intro h'
        rcases h' with h' | h' | h' | h'
        · exact Or.inl (Or.inl h')
        · exact Or.inl (Or.inr h')
        · exact Or.inr ⟨u,Or.inl rfl,fun h'v => hvj (h'v.symm.trans h'),by simp [hu,h']⟩
        · exact Or.inr ⟨a,Or.inr rfl,fun h'v => hvt (h'v.symm.trans h'),by simp [ha,h']⟩
    rw [he]
    rcases h with h | h
    · have hk : ({u,j,t} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
      simpa [h] using hk
    · have hk : ({u,a,t} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
      simpa [h] using hk

theorem restore_bound {u : Fin n} (hu : regular G u) (hn : ¬ charged G u) :
    (1/128:ℚ) ≤ prob (fun c => u ∈ recovered G c) := by
  classical
  obtain ⟨i,j,hij,hch⟩ := Finset.card_eq_two.mp hu.1
  have hi : i ∈ G.children u := by simp [hch]
  have hj : j ∈ G.children u := by simp [hch]
  have epi : G.edge u i := (InDeg2DAG.mem_children G).mp hi
  have epj : G.edge u j := (InDeg2DAG.mem_children G).mp hj
  obtain ⟨a,hua,hpi⟩ := pair_of_mem ((InDeg2DAG.mem_preds G).mpr epi) (hu.2 i hi).1
  obtain ⟨b,hub,hpj⟩ := pair_of_mem ((InDeg2DAG.mem_preds G).mpr epj) (hu.2 j hj).1
  have eai : G.edge a i := (InDeg2DAG.mem_preds G).mp (by simp [hpi])
  have ebj : G.edge b j := (InDeg2DAG.mem_preds G).mp (by simp [hpj])
  obtain ⟨s,his,has⟩ := pair_of_mem ((InDeg2DAG.mem_children G).mpr eai)
    ((hu.2 i hi).2 a (by simp [hpi]))
  obtain ⟨t,hjt,hbt⟩ := pair_of_mem ((InDeg2DAG.mem_children G).mpr ebj)
    ((hu.2 j hj).2 b (by simp [hpj]))
  have haj : a ≠ j := by
    intro h
    exact hn ⟨i,hi,small_of_overlap G hua hpi hch has hij his (Or.inl h)⟩
  have hbi : b ≠ i := by
    intro h
    have hch' : G.children u = {j,i} := by rw [hch]; ext w; simp [or_comm]
    exact hn ⟨j,hj,small_of_overlap G hub hpj hch' hbt hij.symm hjt (Or.inl h)⟩
  have hab : a ≠ b := by
    intro h
    have hjs : j = s := by
      have he : G.edge a j := by simpa [h] using ebj
      have hm := (InDeg2DAG.mem_children G).mpr he
      rw [has] at hm
      rcases Finset.mem_insert.mp hm with h' | h'
      · exact False.elim (hij h'.symm)
      · simpa using h'
    exact hn ⟨i,hi,small_of_overlap G hua hpi hch has hij his (Or.inr hjs)⟩
  have hsj : s ≠ j := by
    intro h
    have he : G.edge a j := (InDeg2DAG.mem_children G).mp (by simp [has,h])
    have hm := (InDeg2DAG.mem_preds G).mpr he
    simp [hpj] at hm
    exact hm.elim hua.symm hab
  have hti : t ≠ i := by
    intro h
    have he : G.edge b i := (InDeg2DAG.mem_children G).mp (by simp [hbt,h])
    have hm := (InDeg2DAG.mem_preds G).mpr he
    simp [hpi] at hm
    exact hm.elim hub.symm hab.symm
  have hai : a ≠ i := ne_of_lt (G.ordered eai)
  have hbj : b ≠ j := ne_of_lt (G.ordered ebj)
  have hui : u ≠ i := ne_of_lt (G.ordered epi)
  have huj : u ≠ j := ne_of_lt (G.ordered epj)
  let pat : Color n := fun w => decide (w = i ∨ w = j)
  let sites : Finset (Fin n) := {i,j,u,a,b,s,t}
  have hc : sites.card ≤ 7 := by
    unfold sites
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_six)
  have hp := prob_prescribe sites pat
  have hprob : (1/2:ℚ)^7 ≤ prob (fun c => ∀ w ∈ sites, c w = pat w) := by
    rw [hp]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
  calc
    (1/128:ℚ) = (1/2:ℚ)^7 := by norm_num
    _ ≤ prob (fun c => ∀ w ∈ sites, c w = pat w) := hprob
    _ ≤ prob (fun c => u ∈ recovered G c) := by
      apply prob_mono
      intro c h
      have hui' : c u = false := by simpa [pat,hui,huj] using h u (by simp [sites])
      have hai' : c a = false := by simpa [pat,hai,haj] using h a (by simp [sites])
      have hbi' : c b = false := by simpa [pat,hbi,hbj] using h b (by simp [sites])
      have hsi' : c s = false := by simpa [pat,his.symm,hsj] using h s (by simp [sites])
      have hti' : c t = false := by simpa [pat,hti,hjt.symm] using h t (by simp [sites])
      have hi' : c i = true := by simpa [pat] using h i (by simp [sites])
      have hj' : c j = true := by simpa [pat] using h j (by simp [sites])
      have hh : reds G c u = {i,j} := by
        ext w
        simp only [reds,hch,Finset.mem_filter,hui',true_and]
        constructor
        · exact fun h => h.1
        · intro hw
          refine ⟨hw, ?_⟩
          simp at hw
          rcases hw with rfl | rfl <;> assumption
      have hAi : a ∈ singles G c i := by
        refine reds_single_color G eai hai' hi' ?_
        intro w hw
        obtain ⟨hnw,hmw⟩ := Finset.mem_erase.mp hw
        rw [has] at hmw
        rcases Finset.mem_insert.mp hmw with he | he
        · exact False.elim (hnw he)
        · have he' : w = s := by simpa using he
          simpa [he'] using hsi'
      have hBj : b ∈ singles G c j := by
        refine reds_single_color G ebj hbi' hj' ?_
        intro w hw
        obtain ⟨hnw,hmw⟩ := Finset.mem_erase.mp hw
        rw [hbt] at hmw
        rcases Finset.mem_insert.mp hmw with he | he
        · exact False.elim (hnw he)
        · have he' : w = t := by simpa using he
          simpa [he'] using hti'
      apply Finset.mem_filter.mpr
      refine ⟨by simp [first,hh,hij],?_,?_⟩
      · exact hu.1
      · intro w hw
        simp [hch] at hw
        simp only [second,Finset.mem_filter,Finset.mem_univ,true_and]
        rcases hw with rfl | rfl
        · exact ⟨a,hAi⟩
        · exact ⟨b,hBj⟩

end DagDepth.Cover175
