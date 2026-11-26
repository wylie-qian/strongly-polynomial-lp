# Stage19 Lean 范围与独立数学审计

## 本轮新增内容

入口是 [`Stage19.lean`](../../lean/LPBounds/Stage19.lean)。本轮新增四个模块、49 条公开定理；全部采用 Lean 4.34.1 与仓库锁定的 mathlib。正式核验命令为：

```sh
python3 lean/verify.py LPBounds.Stage19 --record research/stage19/lean_verification.json
```

核验脚本重建入口、逐个重放所有本地依赖模块，并检查每条公开定理的公理依赖。最终结果与源码 SHA256 记录在 [`lean_verification.json`](lean_verification.json)。本轮未引入 `sorry` 或新公理。下述“已形式化”均指具体定理陈述；纸面运行时间与代码参考实现不因此自动成为端到端形式化的 LP 算法。

本轮实际核验已完成：**17 个本地模块内核重放、200 条公开定理公理审计通过**，公理仅为 `Classical.choice`、`Quot.sound`、`propext`。顶层已导入 `Stage19`，整库 `lake build` 通过，共 3427 个任务。

| 模块 | 新公开定理数 | 主要内容 |
|---|---:|---|
| `Stage19Scalar` | 11 | 比较式二进制输出、整数截面、Newton 端点求和 |
| `Stage19Rows` | 13 | 两行证书充要条件、行最大 dyadic 归一化、精确对角证书转移 |
| `Stage19Submodular` | 13 | 真正的贪心 base 证明、重排、范数、凸组合与可验下界 |
| `Stage19` | 12 | 实际候选市场的归一化函数、9/16 收缩、指数与受限预算接口 |

## 一、标量寄存器与显式二进制输出

`stage19Binary` 是一个具体递归过程。每一步比较当前标量与一个二的幂，按比较结果减去该幂，输出一位，再将阈值减半。也可先用连续倍增生成二的幂表，并逆序读取；没有假设 floor、分子抽取或标量直接转字符串的机器指令。

`stage19_binary_reconstruction` 对任意 `0 ≤ x < 2^b` 证明：输出整数加余数恰等于输入，且余数属于 `[0,1)`。`stage19_binary_integer` 因而证明整值寄存器的余数为零，输出恰为原整数。`stage19_binary_signed` 处理负价格；符号比较多付一次。`stage19_price_serialization_work` 对整个价格向量给出精确的 `N(b+1)` 次比较数，包括符号测试。

这支持“每个实际报价支付一次输出位工作”的接口，不能把每次历史索引访问都当作已输出一遍该标量的全部二进制位。反过来，确实送给压缩器、输出接口或按位子程序的值必须显式付费。

`stage19_integer_strict` 与 `stage19_difference_complement` 证明整数差约束的严格边界及补边界只需加减一。这里应使用第十七轮同号专家的**整数价格实现**。任意半格价格直接乘二，并不把原来的偶数格自动变成全整数格；例如 `2x ≤ z` 在 `z` 为奇数时仍需正确处理格点约束。若另走半格提升版本，必须补模数/余数维护；本轮没有将它默认为已解决。

`stage19_newton_difference` 证明 Newton 基

\[
P_k(x)=\frac{x(x-1)\cdots(x-k+1)}{k!}
\]

的精确恒等式 `P_(k+1)(x+1)-P_(k+1)(x)=P_k(x)`。`stage19_newton_sum` 和 `stage19_newton_polynomial_sum` 将任意长整数区间上的求和变成两端求值，起点可以为负。分母只依赖多项式次数，均不是从寄存器数值中抽取出的整数部分。它们验证固定维计数器中不逐个遍历巨大区间的算术接口；完整差约束纤维分割、B+ 树的三次截面访问界与所有懒更新仍由原账本和本轮实现审计支撑。

### 与原论文算术模型的关系

独立核对了固定稿 [`lp.tex` 的 Arithmetic and bit lengths 节](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex)。其模型对实际显式字符串支付位操作，同时允许标量环运算及比较，并要求有理数据上的中间高度为输入长度的多项式。因此，在同一模型中改变数据表示是合法的算法改动；不能据此宣称所有短整数的图灵位成本都已消失。

高度证明仍须使用明确的共同分母方案：固定维原始矩统一清固定分母 `L`，精确财富沿时间以二进制共同分母和显式指数表示。不能在循环内把普通未约分有理对任意反复相加，并忽略分母可能反复平方的高度增长。参考 Python 中的 `Fraction` 只是对标量接口的精确解释器，不能把 Python 自身的整数运行时间作为标量一步的证据。

## 二、缓存原始行的两行证书

设 `u_target ≠ 0`，令

\[
a_i=u_i/u_{target},\qquad b_i=v_i-v_{target}a_i.
\]

`stage19_two_normal_form` 与 `stage19_two_parameter` 证明：所有目标坐标为一的两行组合，恰为 `a+q b`。不要求两行线性无关；若两目标项均为零，`stage19_two_zero_target` 排除目标证书。

`stage19_affine_nonnegative` 给出每个坐标的三种情况：

- `b_i=0` 时必须有 `a_i≥0`；
- `b_i>0` 时给下界 `q≥−a_i/b_i`；
- `b_i<0` 时给上界 `q≤−a_i/b_i`。

`stage19_interval_feasible` 证明这些条件的有限区间充要性，显式覆盖没有上界或没有下界的情况。结合参数化得到 `stage19_two_row_interval`。取所有下界的最大值与所有上界的最小值只需顺序扫描；Lean 证明的是该数学判据和证书正确性，未把 Python 扫描程序的步数自动抽取成运行时间定理。

这里 `u,v` 必须来自原输入空间的真实余子式行。短表中看似非负的行不能省略回到原空间的核验。

## 三、行最大 dyadic 归一化

对基本表 `[I | G]`，若非零条目满足精确关系 `|G_ij|=2^ell_ij`，取每行最大指数 `m_i`，并用价格 `p_i=−m_i−c`、非基价格零。规范化后的尾部是

\[
H_{ij}=G_{ij}2^{-m_i-c}.
\]

`stage19_rowmax_exact_magnitude` 证明其实际绝对值为 `2^(ell_ij−m_i−c)`。若该行指数宽度至多 `w_i`，且截断参数满足 `E≥c+w_i`，则 `stage19_rowmax_dyadic` 给出

\[
2^{-E}\le |H_{ij}|\le 2^{-c}.
\]

`stage19_rowmax_margin_four` 专取 `c=4`，尾部上界为 `1/16`。

`stage19_rowmax_chart` 还显式构造正列缩放：基列取 `2^(m_i+c)`，非基列取一，并证明短表与原表满足 `chartMatches`。`stage19_rowmax_witness_transfer` 由此调用已有的两侧精确转移定理，对任意指定正支撑与零坐标，行空间及正交空间证书均双向保持。

上述证明没有假设一般重编码必然保持真实对数。真实运行仍须核对访问到的代理差确实满足精确 dyadic 关系、没有截断/舍入误差，而且实际返回表等于该规范化公式。实验中的这些条件应逐项由证据文件提供。

## 四、通用次模方向证书

`stage19_greedy_lower` 直接从次模不等式证明贪心链差分是每个子集的 modular 下界。证明在逐个加入坐标时使用次模的边际收益不增性质，未把 base 合法性放进假设。`stage19_submodular_relabel`、`stage19_base_relabel` 与 `stage19_ordered_greedy_base` 覆盖有限坐标集的任意排列，包括每次按当前向量重新排序的贪心调用。

若 `f(∅)=f(V)=0` 且所有子集值至多一，正分量集合的 base 不等式给出正质量至多一；总和为零给出 `‖g‖₁≤2`，进而 `‖g‖₂²≤4`。这些分别由 `stage19_base_positive_mass`、`stage19_base_l1`、`stage19_base_norm_sq` 证明。`stage19_base_convex` 验证任意非负、和为一的权重平均仍是 base。

对所得平均向量 `gbar`，令

\[
L=\sum_i\min(0,\bar g_i).
\]

`stage19_negative_part_lower` 与 `stage19_base_certificate` 证明 `L≤f(S)` 对所有子集成立。因此 `L≥−1/2` 是可以独立核验的统一方向证书。

`stage19_certificate_or_descent` 明确要求一个已经建立的 gap 条件 `f(best)−L≤1/8`，并给出统一 `−1/2` 证书或 `f(best)<−3/8`。参考算法中 `best` 是真实查询过的链集合，故它属于实际有限坐标集。**投影次梯度的整个 regret 推导、256N 次迭代及 O(N² EO) 运行时间没有在本模块中形式化。** 这部分依本轮独立数学推导与参考代码；不能将 gap 前提藏起来声称端到端证明。

### 已接到真实候选市场

入口中的 `stage19NormalizedDirection` 是实际

\[
f(S)=\frac{F(p+1_S)-F(p)}{PM}.
\]

`stage19_unit_energy_range` 从精确幸存计数公式证明每次单位移动的能量差属于 `[-PM,PM]`，所以 `stage19_normalized_range` 给出 `f∈[-1,1]`。`stage19_normalized_empty`、`stage19_normalized_full` 和 `stage19_normalized_submodular` 证明空集值、全集值和真实次模性。全集零值明确要求所有菜单支撑属于所声明的有限 ground set；其中包括 anchor。

`stage19_normalized_pair_contraction` 将 `f(S)≥−1/2` 转成整数能量条件并调用第十八轮的精确计数引理，得 `16P'M'≤9PM`。`stage19_modular_pair_certificate` 将平均 base 证书直接接上该结论，对每个实际有限回复都成立，包括拆开旧历史类的回复。它不要求回复在旧类内常标。

## 五、指数究竟形式化到了哪里

`stage19_register_exponents` 记录 `N^8 B Q^4` 在 `B=~N^4`、`Q=~N^a B` 下给出 `28+4a`。`stage19_register_ceilings` 复用已内核核验的对数夹界，得到

\[
28+4a<181.86,\qquad 32+4a<185.86,
\quad a=\log(22037)/\log(10855000/8369849).
\]

新表示的论文级结论将前者用于标量与实际显式控制之和；后者仍是完整短市场逐位计费的独立上界。第十七轮已经证明过前者作为**标量项**的数值，本轮新工作是审计如何不让同阶 `B` 位镜像费用在每个历史节点发生。不能把这组数值恒等式单独当作新的完整算法定理。

`stage19_five_type_register_cost` 与 `stage19_six_type_register_cost` 分别组合 `N^20/N^24` 每价预算、`N^6` 总报价预算、`N^23` 每价校准和 `N^28` 设置预算，得到 29 与 30。它们明确保留预算假设。固定类型上限的正确含义是新均匀商市场的实际轨迹始终满足该上限，而非旧算法曾在某个时刻只有五/六类，也非对任意 LP 自动成立。

一般 LP 并未因此获得 30 次方上界；候选能量 EO 的统一低次实现、无限增长的类型数以及完整组合运行时间仍是下一步真正需要解决的部分。
