# Stage37：一份覆盖 LP 到实际真图标签的形式化连接

本轮的新证明位于 [audit.lean](audit.lean)，直接导入并调用第 36 轮已经证明的覆盖饱和定理。第 36 轮源码保持不变。新增部分证明实际短图的两侧正交性、覆盖变量排斥、有限候选集凸性、从真图逐项误差构造短见证，最后组合为具名主定理 `roundedChartLabel`。

这是对既有标签算法的形式化补全，不作为本轮新的复杂度收益。它也没有把一般 LP 的总指数下降写成条件恒等式。

## 1. 实际成对短图

头部、尾部分别用有限类型 `P,M` 表示，物理坐标是 `P ⊕ M`。给定一份短尾矩阵 `G`，定义 `pairedBasis G`，其行数为 `N=card(P⊕M)`，槽数为 `2N`：

- `true` 槽承载正侧 `[I|G]`；
- `false` 槽承载负侧 `[-Gᵀ|I]`；
- 两块使用独立的行系数。

`pairedBasisOrthogonal` 对任意实际系数向量证明

\[
\sum_i y_{i+}y_{i-}=0.
\]

证明展开两块的真实矩阵条目，交换有限求和并逐项抵消；没有把正交性当成该定理的前提。任意物理排列只涉及坐标重命名，算法中依旧使用同一份 `G` 构造两侧。

## 2. 正交性排除同时覆盖

若每个槽值在 `[-ε,2]`，则每个配对乘积至少为 `−2ε`。`orthogonalCoordinateBound` 内部对全部坐标求和，推出每个目标坐标

\[
y_{i+}y_{i-}\le 2N\epsilon.
\]

这里使用了略宽松的 `N` 而非 `N−1`，与实际参数仍有充分严格余量。

假设同一坐标的两份覆盖变量都至少为 `1/2`。实际覆盖约束给出

\[
y_{i+},y_{i-}\ge\tau/2-\epsilon.
\]

当 `4ε≤τ` 时，二者至少为 `τ/4`，其乘积至少为 `τ²/16`。`pairedCoverageExclusive` 在 `32Nε<τ²` 下由上述正交乘积界导出矛盾。输入是实际覆盖不等式、盒和正交关系；输出是两份覆盖不能同时达到门槛。

`coveragePrecisionMargins` 进一步证明：对任意自然数 `N`，若 `0<τ≤1`，取

\[
\epsilon=\frac{\tau^2}{256(N+1)},
\]

就有 `0≤ε≤1`、`4ε≤τ` 和严格的 `32Nε<τ²`。最终主定理使用这一实际参数公式，无需调用者另行假设排斥所需的乘积余量。

## 3. 实际候选集和扰动见证

对短表 `B`，`ChartCandidates B ε` 定义为所有实际行组合

\[
y_s=\sum_j c_j B_{js},\qquad
|c_j|\le1,\qquad -\epsilon\le y_s\le2.
\]

`chartCandidatesConvex` 显式混合两份行系数，检查系数盒、有限线性组合等式和全部槽盒，从而证明该集合凸。这一性质没有作为最终主定理的假设传入。

`chartPerturbationWitness` 从真表 `T` 的非负单位盒组合出发。它调用已正式证明的 `calibration_combination_error`，由

\[
|B_{js}-T_{js}|\le\delta,\qquad
|c_j|\le1,\qquad N\delta\le\epsilon
\]

得到所有槽的实际组合误差至多 `ε`，构造同系数的短组合，并证明它属于 `ChartCandidates B ε`。若某真槽至少为 `θ`，同时证明其短值加 `ε` 仍至少为 `θ`。可行性和这个强坐标下界均是结论。

## 4. 主定理：从真见证推出实际标签

`roundedChartLabel` 输入如下具体数据：

1. 一份实际短尾 `G`，以及真表 `T`；短表固定为 `pairedBasis G`。
2. 真表的单位主元列、真非负组合的系数 `c`，以及其全部槽值在 `[0,1]`。
3. 逐条入口误差 `|B−T|≤δ` 和预算 `Nδ≤ε`。
4. 覆盖 LP 当前点的实际可行性，以及对所有可行点成立的真实精确最优性。
5. 真组合在指定侧、指定物理坐标上的强度至少为 `τ(2N+1)`。

定理首先调用正式库的 `calibration_identity_coeffs`，从真单位主元和单位盒导出 `|c_j|≤1`，并不要求再提交系数盒证明。随后使用上述扰动见证和凸性，直接调用未修改的 `Stage36Audit.coverageOptimumSaturates`，得到指定侧覆盖值等于一。实际 `pairedBasis` 的正交性和配对排斥保证：

\[
\begin{aligned}
\text{正侧有强见证}&\implies v_{i+}\ge\tfrac12,\\
\text{负侧有强见证}&\implies v_{i+}<\tfrac12.
\end{aligned}
\]

这正是执行程序的标签规则。主定理没有把短见证的可行性、凸性、正交性、饱和模式或正确标签作为输入。

第 36 轮取 `τ=1/[32⌈√N⌉(2N+1)]`。因而强度门槛为 `1/[32⌈√N⌉]`：两格近最大真槽的 `1/12` 强度足够，旧平方反馈的半门槛也恰好够用。算法的实际入口误差预算为 `Nδ≤ε/4`，强于本定理所需的 `Nδ≤ε`。

## 5. 七条新具名定理

| 定理 | 正式覆盖内容 |
|---|---|
| `orthogonalCoordinateBound` | 从全坐标盒及正交和推出目标配对乘积界 |
| `pairedCoverageExclusive` | 实际覆盖约束不能使同一坐标两侧同时过半 |
| `coveragePrecisionMargins` | 实际精度公式给出所需严格数值余量 |
| `chartCandidatesConvex` | 构造行系数凸组合并证明完整候选集凸性 |
| `chartPerturbationWitness` | 由真图逐项误差构造实际短图强见证 |
| `pairedBasisOrthogonal` | 从 `[I|G]` 与 `[-Gᵀ|I]` 的实际条目证明正交 |
| `roundedChartLabel` | 将以上结论与旧覆盖饱和定理组合为标签结论 |

## 6. 明确保留的算法接口

定理以原电路已经映射到某个真基本图的非负单位盒见证为输入，且该见证达到上述明确强度。原价、共同缩放、保型代理与两格剩余如何给出这一真见证，继续使用第 26–36 轮书面校准证明。真表与短表的实际误差来自原校准算法；本文件没有再次形式化整个解码器、换基器或其高度界。

覆盖 LP 的精确最优性也是实际算法接口；它对所有可行点量化，并不是最终标签的改写。数值 LP 求解器、全程资金树、熵摊还或新的通用复杂度界不在本模块之中。

## 7. 环境和复核

环境恢复过程见 [lean_restore.json](lean_restore.json)，可复用入口为 [lean_restore.py](lean_restore.py)。官方 Lean 4.34.1 Linux 发布包经发布方 SHA-256 核对，mathlib 及其八个依赖都检出原 manifest 的锁定提交。正式 `lean/` 和第 36 轮证明保持不变。恢复脚本只使用官方发布包、普通公开 GitHub 克隆和官方 mathlib 缓存，没有更改网络访问限制。

运行 [lean_verify.py](lean_verify.py) 会构建正式库，在临时模块目录先编译未修改的 `Stage36Audit`，再编译本轮 `Stage37Audit`；检查全部具名定理的公理清单，并独立使用 `leanchecker` 重放 `LPBounds.FundedCharge24` 和这两个局部模块。源码摘要与完整结果写入 [lean_run.json](lean_run.json)。脚本拒绝缺失的定理、公理清单外的项及核验中变化的源码。

本轮已实际完成正式库 3461 项构建，以及上述三个模块的独立内核重放。旧两条覆盖定理与新七条标签桥定理均只使用 `propext`、`Classical.choice`、`Quot.sound`。本轮源码摘要为 `dc2f335ab9704b7f4a71881270e19d04f11f175999f546b9384623a1fabfab88`。原第 36 轮文件摘要仍为 `7ff852b232f6cbdff69856ed3d4ccc15a0bfbda0bc98509faf6c1b31ad35cc21`。

正式库源树还经独立 Git 对象编码重建：逐文件内容、路径和模式形成的完整树摘要精确等于已发布的 `1409b220ff3c26cce0882361078a5fdaacad73d5`，只排除生成目录 `.lake`。因此即使整个仓库的 Git 元数据尚在恢复，也能核实本地正式库逐字节对应既有树；Git 就绪后，脚本还会交叉核对 `HEAD:lean`。没有直接填入一个未经当前源码计算的旧编号。

~~~sh
python3 -B research/stage37/lean_restore.py --runtime /path/to/lean_runtime
PATH=/path/to/lean-4.34.1-linux/bin:$PATH python3 -B research/stage37/lean_verify.py
~~~
