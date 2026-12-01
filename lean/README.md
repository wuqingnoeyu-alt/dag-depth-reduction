# IND-DAG-3418 · 入度二 DAG 常数深度约化

证明对象为按拓扑序编号的有限简单 DAG，顶点为 `Fin n`。边必从较小编号指向较大编号、每点入度至多 2，不限制出度。路径长度按边计。主定理用有理数 ε，足以导出通常实数 ε 的数学陈述：对任意实数 ε>0，先选 0<δ<ε 的有理数并应用定理。形式化使用有限公平染色的有理数平均，不使用测度概率空间。条件期望的位运行时间不在 Lean 主定理中。

工具链：Lean 4.16.0；Mathlib v4.16.0（由随附 `lake-manifest.json` 锁定 commit 和传递依赖）。首轮需获取依赖；官方缓存可加快，但不是正确性要求。后续若依赖已缓存可离线重跑。

```sh
# 环境已有 elan/Lean；若可联网，可先运行 lake exe cache get。
bash verify.sh
```

## 对照

| 数学定本 | Lean |
|---|---|
| 拓扑图和公平颜色的有限平均 | `DagDepth.Basic` |
| 覆盖后的单调路和终点补删 | `DagDepth.MonotonePath` |
| Harris 正关联与单色路递推 | `DagDepth.HarrisBranching` |
| 显式余深度和总期望取样 | `DagDepth.DepthAssembly` |
| 私有孩子换端与 11/32 预算 | `DagDepth.Swap11Over32` |
| 两端点覆盖、出度分类、恢复计数及重合归责 | `DagDepth.Cover175*` |
| 端到端主张 | `DagDepth.exists_depth_reduction_11_32`、`DagDepth.exists_depth_reduction_175_512` |

`AxiomCheck.lean` 检查端到端定理及关键部件，`verify.sh` 只允许 Lean 标准公理 `propext`、`Classical.choice`、`Quot.sound`。档案内附 Python 小图穷举用于交叉验证，不充当一般定理的证明。双向度二的 1/3 附加结果不在本次形式化范围。
