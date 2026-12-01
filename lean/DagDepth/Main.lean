import DagDepth.Milestone
import DagDepth.Cover175Over512

namespace DagDepth

theorem depth_reduction_175_512_at {ε : ℚ} (hε : 0 < ε)
    {n : ℕ} (G : InDeg2DAG n) :
    ∃ S : Finset (Fin n), (S.card : ℚ) ≤ (175/512+ε)*n ∧
      NoDirPathOfLen G S (depthH ε) :=
  realize_cover_budget G hε (cut175 G) (cut175_covers G) (avg_card_cut175 G)

theorem exists_depth_reduction_175_512
    (ε : ℚ) (hε : 0 < ε) :
    ∃ h : ℕ, 0 < h ∧ ∀ (n : ℕ) (G : InDeg2DAG n),
      ∃ S : Finset (Fin n), (S.card : ℚ) ≤ (175/512+ε)*n ∧ NoDirPathOfLen G S h :=
  ⟨depthH ε, depthH_pos ε, fun _ G => depth_reduction_175_512_at hε G⟩

end DagDepth
