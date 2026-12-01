import DagDepth.DepthAssembly
import DagDepth.Swap11Over32

namespace DagDepth

theorem depth_reduction_11_32_at {ε : ℚ} (hε : 0 < ε)
    {n : ℕ} (G : InDeg2DAG n) :
    ∃ S : Finset (Fin n), (S.card : ℚ) ≤ (11/32+ε)*n ∧
      NoDirPathOfLen G S (depthH ε) :=
  realize_cover_budget G hε (cut11 G) (cut11_covers G) (avg_card_cut11 G)

theorem exists_depth_reduction_11_32
    (ε : ℚ) (hε : 0 < ε) :
    ∃ h : ℕ, 0 < h ∧ ∀ (n : ℕ) (G : InDeg2DAG n),
      ∃ S : Finset (Fin n), (S.card : ℚ) ≤ (11/32+ε)*n ∧ NoDirPathOfLen G S h :=
  ⟨depthH ε, depthH_pos ε, fun _ G => depth_reduction_11_32_at hε G⟩

end DagDepth
