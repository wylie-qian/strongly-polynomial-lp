# Stage35：实际多行零证书与整带联合未命中界

## 固定基线和恢复结果

本轮从 GitHub 提交 `aeb415aeeae0a5c3e3c0a038810754f0240fd0d6` 恢复既有资产。Lean 使用官方 Linux 4.34.1，编译器提交为 `5045d0056413266e57c625dcd7c365b10e377c52`；mathlib 及其八个依赖逐一核对为仓库 manifest 锁定的 Git 提交。

未修改的正式库 `lake build` 通过，共 3461 项。其 Git 树为 `1409b220ff3c26cce0882361078a5fdaacad73d5`，与 Stage34 记录一致。Stage34 的 17 条定理及 `LPBounds.FundedCharge24` 又在恢复后的 Linux 环境中独立编译、逐声明内核重放；只出现标准的 `propext`、`Classical.choice`、`Quot.sound`。基线证据保存在 [lean_restore.json](lean_restore.json)。

本轮新增定理仍位于独立文件 [audit.lean](audit.lean)，没有修改正式库或往既有源码追加条件总账。

## 实际多行证书

设有限目标集为 `T`。给定非负系数 `A_ij`、目标集上的非负向量 `x`、严格正的测试向量 `w`，以及实际行

\[
d_i x_i\le\sum_{j\in T}A_{ij}x_j,
\qquad
\sum_{j\in T}A_{ij}w_j<d_iw_i.
\]

`weightedRowsForceZero` 证明所有 `i∈T` 都有 `x_i=0`。允许对角系数 `d_i`，因此原平方行无需先作除法归一。

证明没有把“最大比值满足收缩”放入假设。若某个 `x_i` 非零，其非负性给出严格正比值。有限性给出达到最大 `x_k/w_k` 的坐标 `k`，记最大比值为 `r>0`。对所有 `j∈T`，严格正的 `w_j` 给出 `x_j≤r w_j`。于是从实际第 `k` 行得到

\[
d_kx_k
\le\sum_jA_{kj}x_j
\le r\sum_jA_{kj}w_j
<r d_kw_k
=d_kx_k,
\]

矛盾。最大值的存在、正性、逐项支配与加权求和均由 Lean 证明。

令 `d_i=1` 即得到 `nonnegativeMatrixForcesZero`：

\[
A\ge0,\quad w>0,\quad Aw<w,\quad x\ge0,\quad x\le Ax
\quad\Longrightarrow\quad x=0.
\]

接口无需给谱半径、矩阵逆或已经归纳出的收缩结论。

## 闭集与先前认证零坐标

实际记录的行可以在更大有限坐标集 `V` 上。`removeCertifiedZeroTerms` 先证明：若每个被删去的乘积项有零系数或零变量，则完整行的和恰等于目标集 `T` 上的和。`closedRowsForceZero` 将这条等式与上述多行证明组合。

更具体的 `afterCertifiedZeros` 使用已认证零集 `Z`：

- 所有 `j∈Z` 的 `x_j` 已经为零；
- 对每个目标行 `i∈T`，非零右端系数只指向 `T∪Z`；
- 只在余下的 `T` 上检查严格正势与严格收缩。

定理据此推出 `x|T=0`。未认证的外部坐标不会被默默删去；若它有非零右端系数，闭合假设就不成立。

`squaredRowsForceZero` 直接取 `x_i=c_i²`、`d_i=scale_i²`。其输入是实际平方行、原坐标上的已认证零集、同样的闭合证据和正势检查，输出 `c|T=0`。这个结论不需要额外假设 `c≥0`，因为平方变量的非负性在证明中导出；真实非负 LP 见证当然也包含在内。

## 六条行证书定理

| 定理 | 证明内容 |
|---|---|
| `weightedRowsForceZero` | 带对角系数的完整有限加权最大值论证 |
| `nonnegativeMatrixForcesZero` | `A≥0, Aw<w, 0≤x≤Ax` 的零结论 |
| `removeCertifiedZeroTerms` | 按零系数或已认证零变量精确删去求和项 |
| `closedRowsForceZero` | 完整观测行到闭目标集的组合接口 |
| `afterCertifiedZeros` | 右端只指向目标集或已认证零集时的零证书 |
| `squaredRowsForceZero` | 将平方行零结论返回到原坐标 |

## 整带联合未命中界

另有四条新定理对应 [selector.md §1](selector.md) 的整带联合引理。设 `A` 为有限旧枢轴集，`M` 为有限菜单族，每个菜单是有限坐标集，权重 `w_b` 与 `v_m` 非负。所有枢轴使用同一个 `M,v`，这在有限质量形式中明确表达了菜单分布独立于具体枢轴。令

\[
\operatorname{miss}(F)=
\sum_{\substack{m\in M\\m\cap F=\varnothing}}v_m.
\]

给定 `F*⊆F_b` 对每个 `b∈A` 成立，`wholeBandJointMissBound` 证明

\[
\sum_{\substack{b\in A\\b\notin F_b}}
w_b\,\operatorname{miss}(F_b)
\le
\left(\sum_{b\in A\setminus F_*}w_b\right)\operatorname{miss}(F_*).
\]

这里不需要预先假设质量归一。Lean 首先从集合包含证明：菜单若未命中 `F_b`，就未命中 `F*`；非负菜单质量使 `miss(F_b)≤miss(F*)`。然后内部证明 `b∉F_b` 蕴含 `b∉F*`，利用非负枢轴质量扩充求和范围，最后把共同的 `miss(F*)` 提到和外。最终联合界、未命中单调性以及枢轴事件包含都没有隐藏在输入假设中。

| 定理 | 证明内容 |
|---|---|
| `missEventSubset` | 对测试集包含，逐菜单证明未命中事件的包含 |
| `menuMissNonnegative` | 非负菜单质量给出非负未命中质量 |
| `menuMissAntitone` | 测试集扩大时未命中质量不增 |
| `wholeBandJointMissBound` | 相同独立菜单分布下的整带联合带权未命中界 |

此部分只覆盖该节的第一条联合不等式。平衡相邻计数分布的凸序比较、据此得到的 `(k+1)` 次命中公式，以及递归所需要的失败子前缀命中保证均不在这些 Lean 结论中。将枢轴条件化到失败子前缀后，相同集合引理仍可用于新的枢轴集；它没有保证原先按整个旧带设计的菜单仍有所需的增强命中率。

## 明确的证明范围

这六条定理补齐 Stage34 公开正势方法中，从实际多行输入到强制零结论的形式化步骤。它们证明给定证书的可靠性；没有把选择合适实际行、闭集或正势的工作当成免费，也没有证明这些证据会在足够早的真实报价前缀出现。

从具体校准缩放与标签推出每一条平方行，仍使用相应书面校准接口。本轮定理不把整个原 LP 求解器、资金树和校准执行的复杂度都纳入 Lean，也不单独改变 Stage34 的两列通用指数。此处没有新增纯指数恒等式。

新增整带联合定理也没有补齐失败子前缀的递归归纳，不据此宣称通用树降阶。本轮实际扇出与严格指数的细化由独立的 [有理扇出审计](fanout_tightening.md) 核验。

独立核验入口为 [lean_verify.py](lean_verify.py)。它重建正式库、独立编译本轮文件、检查全部具名定理的公理清单，并分别用 `leanchecker` 重放基础资金模块和本轮模块。结果写入 [lean_run.json](lean_run.json)。

本轮 10 条具名定理已经全部核验通过：正式库 3461 项构建成功，逐条只依赖上述三个标准公理，`LPBounds.FundedCharge24` 与 `Stage35Audit` 均完成独立内核重放。核验记录保存交付源码 SHA-256，原六条行证书的声明和证明未修改。

```sh
python3 -B research/stage35/lean_verify.py --lake /path/to/lean-4.34.1-linux/bin/lake
```
