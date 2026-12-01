# Constant-depth reduction for indegree-two DAGs

For every ε > 0, there is a positive integer h depending only on ε such that every finite n-vertex DAG of maximum indegree at most two has a vertex set S with

> |S| ≤ (175/512 + ε)n,

and the induced DAG after deleting S has no directed path with h edges. There is **no maximum outdegree restriction**. Lean checks the full existence theorem for rational ε; the real-ε statement follows by choosing a smaller positive rational.

## Comparison and scope

Theorem 3 of Charbit, Couteau, Meyer and Naserasr, [*A Note on Low-Communication Secure Multiparty Computation via Circuit Depth-Reduction*](https://eprint.iacr.org/2024/1473) (TCC 2024), gives a deletion fraction of 2/5 + 3/[5(k+1)] for residual depth at most k, counted in vertices. This note gives a different construction with an asymptotic upper bound of **175/512 ≈ 34.18%**, versus **40%** in that theorem. It does not establish optimality, priority, superiority at the same small depth, or a cryptographic performance improvement.

The proof randomly colors vertices, covers all edges from color 0 to color 1, and deletes the endpoints of the remaining long paths. The first cover bound, 11/32, comes from exchanging a parent for its private children. The sharper 175/512 bound accounts for degree deviations and recovers redundant cover vertices. Harris positive association bounds the long-path term even when the predecessor neighborhoods overlap.

## Proof and reproducibility

- [Mathematical proof (Chinese)](PROOF.zh.md)
- [Lean main theorem](lean/DagDepth/Main.lean) and [11/32 milestone](lean/DagDepth/Milestone.lean)
- [Formalization map](lean/README.md) and [recorded audit](checks/lean-audit.txt)

With Lean 4.16.0 and the pinned Mathlib dependencies, run:

```sh
cd lean
bash verify.sh
```

First setup needs network access to fetch dependencies. Lean checks the explicit depth witness, the two deletion bounds, and the no-path conclusion. The build and 14 dependency audits passed with no placeholder proofs or custom axioms. The separate Python script provides finite regression checks:

```sh
python3 checks/verify_dag.py
```

This is a human-directed, AI-assisted research artifact, not a peer-reviewed publication.
