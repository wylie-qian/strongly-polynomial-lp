# Stage36：覆盖 LP 的构造性改进与饱和证明

本轮 Lean 新证明位于 [audit.lean](audit.lean)。它们形式化一份覆盖目标同时处理所有强坐标的核心数学理由；没有把改进点的可行性、严格收益或饱和结论当成输入假设。

## 两条定理和精确假设

令有限索引型为 `I`，`M=card I`。给定凸集 `K⊂(I→ℝ)`，且所有 `z∈K` 满足 `z_j≥−ε`。定义

\[
\operatorname{CoverageFeasible}(y,v)
\iff y\in K\ \land\
\forall j,\quad 0\le v_j\le1,\quad \tau v_j\le y_j+\epsilon.
\]

`Stage36Audit.coverageStrictImprovement` 的输入为当前实际可行点 `(y,v)`、某个 `w∈K`、坐标 `i` 以及

\[
\tau(M+1)\le w_i+\epsilon,\qquad v_i<1.
\]

其结论是存在实际可行的 `(y',v')`，满足 `v'_i=1` 和严格更大的目标 `Σv' > Σv`。证明内部定义

\[
\alpha=M+1,\qquad
\lambda=\frac{1-v_i}{\alpha-v_i},\qquad
y'=(1-\lambda)y+\lambda w,
\]

以及 `v'_i=1`、其余坐标 `v'_j=(1−λ)v_j`。Lean 检查分母为正、`0<λ≤1`、凸组合属于 `K`、每条覆盖约束与上下界，以及

\[
\sum_jv'_j=(1-\lambda)\sum_jv_j+\lambda\alpha,
\qquad \sum_jv_j\le M.
\]

因此严格收益为 `λ(α−Σv)>0`。这是实际有限可行点的构造定理。

`Stage36Audit.coverageOptimumSaturates` 额外给定当前点的真实最优性：对每个实际可行的 `(y',v')`，其目标不超过当前目标。若存在上述强见证，则 `v_i=1`。证明在 `v_i<1` 时调用第一条已经证明的改进，直接与最优性矛盾。

定理对任意实数 `ε,τ` 形式上都成立，因为证明只用给出的不等式和凸性；本轮标签实例取 `ε,τ>0`。不需要预先知道强坐标集合，不假设某个最优解的饱和模式，也没有添加人为的候选缩减前提。

## 与本轮算法的连接及范围

[labels.md](labels.md) 将两侧同一份基本短图的全部 `2N` 配对槽代入该凸集。当前参数包括平方根维数因子，保证保留两格近最大标签及旧平方反馈接口。这些参数、近似图到强见证的误差控制、正交性排除配对槽同时过阈值、短 LP 的具体精确求解和位费用仍由该书面证明及精确程序检查支持。

新的 [在线标量解码器](calibration_registers.py)、终点三字段投影、原数高度、Γ=0 当前行顶三角、通用符号母表插值和总体六次方校准计费在 [calibration.md](calibration.md) 中给出。本文件的两条 Lean 结论没有形式化这些算法，也没有将新的通用 LP 总指数称为端到端 Lean 定理。已有 `Stage19Scalar` 的比较式整数输出定理仍可用于理解该实现的输出接口，本轮没有修改它。

正式 `lean/` 源树和旧各轮证明都未改动；新文件按独立审计模块编译。定义 `CoverageFeasible` 不加入任何公理。

## 编译和独立内核核验

可复现入口为 [calibration_lean_verify.py](calibration_lean_verify.py)，机器记录为 [calibration_lean_run.json](calibration_lean_run.json)。本轮实际执行结果：

| 项目 | 结果 |
|---|---|
| Lean | 4.34.1，Linux，编译器提交 `5045d0056413266e57c625dcd7c365b10e377c52` |
| 锁定 mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| 完整正式库 | `lake build` 成功，3461 项 |
| 正式库 Git 树 | `1409b220ff3c26cce0882361078a5fdaacad73d5` |
| 新具名定理 | 两条全部编译通过 |
| 独立内核重放 | `LPBounds.FundedCharge24` 与 `Stage36Audit` 均通过 |
| 允许公理清单 | 只有 `propext`、`Classical.choice`、`Quot.sound` |
| 交付源码 SHA-256 | `7ff852b232f6cbdff69856ed3d4ccc15a0bfbda0bc98509faf6c1b31ad35cc21` |

核验脚本比对所有具名定理和全部 `#print axioms` 行，逐一拒绝清单以外的公理，并核对核验前后的源码摘要。文件没有 `sorry`、新 `axiom` 或占位证明。

~~~sh
python3 -B research/stage36/calibration_lean_verify.py --lake /path/to/lean-4.34.1-linux/bin/lake
~~~

执行时应将同一个工具链的 `bin` 目录加入 `PATH`，以便 `lake env leanchecker` 使用已锁定的内核工具。
