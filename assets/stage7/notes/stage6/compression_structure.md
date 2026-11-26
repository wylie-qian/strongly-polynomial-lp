# Stage 6：压缩接口的逻辑审计与循环规范化

日期：2026-11-26。本文针对原文固定版本 `92b516ef8e2abf66c3db7aa31438d3010bc7956f`，保留前轮全部文件。本轮不提出新的通用运行时间指数。

## 0. 结论和证明状态

**可以先剔除输入中纯粹来自行、列单位选择的数值尺度，再对真正留下的循环不变量使用原文压缩。** 一个精确、无需取对数的生成森林规范化给出了可直接插入当前框架的预处理；在规范化后的支撑图无环这一可检测分支，短数据的普通 LP 已足够，整个在线 minor-log 压缩和重启层均可绕开。一般情形仍有行列式相消，尚不能删除压缩。

本文完成的手证明包括：

1. 正坐标缩放保持全部非负侧别、支撑和 primal/dual 互易正交关系。
2. `[I | X]` 的非零支撑二分图上，生成森林边可全部精确规范化为 `±1`，剩余大小仅由基本循环乘积比决定。
3. 若弦边数为 `k`，规范化后 `[I | X]` 及其标准正交补基的每个 minor 是 `k` 个弦变量的多线性整数多项式，系数属于 `{0,±1}`，至多 `2^k` 个单项。森林分支因此全幺模。
4. 一个真实有理矩阵的 minor-log 反例，说明“已请求坐标保持同级局部线性类型”并不能代替原文的全体 minor 延拓保证。
5. `C=span(1,T)` 的例子说明压缩失败可能只暴露可消除的坐标单位，并不自动产生 LP 维数、支撑或面上的进展。

森林规范化是经典表示拟阵方法，不主张其原创性。本轮新增的是把它作为当前压缩框架的接口预处理，并明确哪些层能在何种条件下删除。完整的图论规范化、行列式匹配证明、LP 分支及计费尚未全部形式化。新增 Lean 局部模块已有 19 个定理实际编译并逐个检查 axioms，准确范围见第 10 节，不能据此称整个新流程已获 Lean 证明。

## 1. 原文究竟需要什么，而非表面上请求什么

原文实际只逐次请求少量消元 cofactor，但正确性要覆盖所有未见 circuit。

| 层 | 实际执行 | 证明所需证书 | 原文位置 |
|---|---|---|---|
| side decision | 对每个价格查询返回若干符号 | 每条非负 circuit 的固定 demand 在整段查询历史中都一致 | `lp.tex:133–158` |
| calibration | 请求当前消元用的 minors，输出短有理近似基 | 每次查询存在一个对所有 circuits 共用的真实 reciprocal scaling | `calibration.tex:47–56,142–187` |
| compression | 回答被请求的 log，或报告失败 | 当前全部答复可延拓到所有非零 minors；延拓向量与真 log 的小扰动同型 | `calibration.tex:117–140` |
| restart | 丢弃未完成价格搜索，保留扩大后的 `J` | 同一搜索中的 demand 不随新尺度改变；失败次数由 dissociation 界控制 | `compression.tex:250–260`; `architecture.tex:29–36` |

关键量词不是“每次答案各自存在一种解释”，而是：

\[
\exists\text{ 一份共同 circuit-demand assignment}\quad
\forall\text{ 本轮查询 }p\quad
\exists D_p\quad
\forall\text{ circuits }u.
\]

把它误换成 `∀p ∃ demand_p ∃D_p`，就无法把同一 circuit 作为 price-search 的一个固定 hypothesis。`calibration.tex:248–254` 特意用共同的 `f` 定义 demands，`lp.tex:150–153` 正是在使用跨查询一致性。

### 1.1 压缩并不是简单的截断小数

压缩允许 `f` 与真 log 在数值大小上完全不同。它保留的是有界整数仿射形式的三值符号；再用 common lift 证明某个真实 scaling 可实现 `f,p` 描述的几何。原文见 `calibration.tex:47–66,158–175`。

因此，保留若干 entry 的近似大小或几个 pivot 次序不够；未被询问的 circuit 同样必须拥有可见的最大 surplus 位置。反过来说，这也说明当前“所有 minor 的所有短 affine signs”是一个充分的通用证书，并未证明它是 LP 本身不可削弱的必要接口。

### 1.2 两个容易混淆的结构结果属于前轮

- common lift 的价格系数只有两个有符号坐标，故可变成 signed difference graph；短循环证书把通用投影界变成 `2NA`。这已在 `stage3_compression.md:9,254–283` 及 `GraphPotential.lean/CommonLift.lean` 完成，不是本轮发现。
- 自适应支撑限制共享一个固定 `G` 的 minor oracle、把重启收费从乘积改为相加，已在 `stage3_compression.md:61–230` 完成手证明和部分 Lean 代数。不能再次作为本轮成果。

## 2. 已证反例：同级局部 type 不能自动延拓

取一个真实的 `1×3` 有理矩阵

\[
B=\begin{pmatrix}33/32&9/8&3/2\end{pmatrix}.
\]

它的三个 `1×1` minor 的 log 为

\[
y=\log_2(33/32),\quad x=\log_2(9/8),\quad z=\log_2(3/2).
\]

假设目前只请求了 `y`，返回 `f_y=1/4`。

**断言 A：`y` 和 `1/4` 对所有 `|a|+|b|≤4` 的整数 affine forms `a+bt` 同型。**

证明：二者都在 `(0,1/3)`。若 `a+bt` 在该区间有零点，则 `a,b` 异号且 `|a|≥1`，所以 `|b|≤3`，该正零点 `|a|/|b|≥1/3`，矛盾。`a=0` 的形式在整个区间也有固定符号。包含恒零形式在内，三值符号全部相同。

**断言 B：这个单坐标答案不能延拓为与 `(y,x,z)` 在 coefficient norm `4` 下同型的完整向量。**

原 log 满足三个严格不等式

\[
x-3y>0,\qquad z-3x>0,\qquad 1-z>0.
\]

这些是 coefficient norm 分别为 `4,4,2` 的 forms，且由精确有理比较得到：

\[
(33/32)^3=35937/32768<36864/32768=9/8,
\]
\[
(9/8)^3=729/512<768/512=3/2<2.
\]

若以 `f_y=1/4` 延拓，则必须 `f_x>3/4`、`f_z>3f_x>9/4` 且 `f_z<1`，矛盾。

这不是零号边界的人为漏洞：三个真 log forms 都有正裕量；足够小的扰动仍保持矛盾。它解释了原文 `compression.tex:75–125` 为什么把已答坐标的 type 半径提高到 `M` 后才应用投影延拓。

**适用范围。** 此例否定的是“仅维护已请求坐标的同级 type 就可满足当前 full-type contract”。它不证明所有 LP 算法都需要这个强 contract。事实上该 rank-one 例子正可由下一节的 gauge 预处理消去全部幅值；这说明压缩接口确有可能利用 LP 的额外结构而进一步削弱。

### 2.1 只保存逐条比较的另一个障碍：环

普通差分约束已经给出最小示例：

\[
q_2-q_1\le1,\quad q_3-q_2\le1,\quad q_1-q_3\le-1
\]

可行；把最后的 `−1` 换成 `−3` 后不可行。三条右端的逐项符号完全不变；对每条边单独看也都可行。三个式子相加得到 `0≤−1`，才暴露冲突。

因此，即使把 common lift 改写为图，也至少要保留相关循环和的符号，而不只是边的符号。当前图还是隐含了所有 cofactor/circuit 的多重边图；原文 `calibration.tex:174–175` 明确算法不构造此图。显式短路算法的存在不能自动成为该隐式图的强多项式 separation oracle。

## 3. 已证预处理：先除去可消除的坐标尺度

### 3.1 规范化定理

设 `C⊆R^n` 的行基经精确消元和列重排写成

\[
B=[I_r\mid X],\qquad X\in\mathbb R^{r\times(n-r)}.
\]

定义二分图 `G_X`：左侧是 `X` 的行，右侧是非 pivot 列，非零 entry `X_ij` 对应一条边。孤立顶点也计入。设 `T` 是任意生成森林，

\[
k=|E(G_X)|-|V(G_X)|+c(G_X)=|E(G_X)\setminus T|.
\]

**定理。** 可构造正对角行矩阵 `A=diag(α_i)` 和正对角坐标矩阵

\[
D=\operatorname{diag}(\alpha_1^{-1},\ldots,\alpha_r^{-1},
\beta_1,\ldots,\beta_{n-r})
\]

使得

\[
A B D=[I_r\mid \bar X],\qquad
\bar X_{ij}=\alpha_iX_{ij}\beta_j,
\]

并且每条森林边满足 `|bar X_ij|=1`。所有零和符号均保留。

**构造与证明。** 每个树连通分量选择一个根，其对应的 `α` 或 `β` 设为 `1`。沿树遍历：

\[
\beta_j=(\alpha_i|X_{ij}|)^{-1}
\quad\text{或}\quad
\alpha_i=(|X_{ij}|\beta_j)^{-1}.
\]

森林无环，因此每次只给尚未赋值的顶点定值，无一致性冲突；所有因子正。森林边得到 `bar X_ij=X_ij/|X_ij|∈{−1,1}`，pivot 列因 `α_i·α_i^{-1}=1` 保持单位阵。

一条弦 `e` 与森林唯一路径构成基本偶环；将上述等式沿环交替相乘后，`α,β` 消去。故其规范化幅值 `γ_e=|bar X_e|` 恰好等于该环交替两组原边幅值的乘积比。

对固定森林，规范化矩阵是正行列缩放等价类的代表：同一连通分量的根值虽可改，但它在每条边上以互逆方式消去。纯粹把原行、列换单位，不会改变规范化后的弦值和符号。

### 3.2 为什么这合法作用于 LP 的两侧

令 `C'=C D`。正对角性给出

\[
\operatorname{supp}(uD)=\operatorname{supp}(u),\qquad
uD\ge0\iff u\ge0,\qquad (uD)_i>0\iff u_i>0.
\]

又有

\[
(CD)^\perp=C^\perp D^{-1},\qquad
\langle uD,vD^{-1}\rangle=\langle u,v\rangle.
\]

证明可逐项约去正的 `D_ii`。包含关系加相同维数给出正交补等式。故所有坐标的 side decision、最小支撑 circuit 和零坐标限制均保持，已求出的向量按相应逆缩放映回即可。

在原文成对空间 `W=C×C^⊥` 中，只需先施加固定 reciprocal scaling `diag(D,D^{-1})`。这与 `lp.tex:25–39,81–88` 的不变量完全一致。后续查询可以把规范化空间当成新的固定输入，不必让价格显式承担这组可能很大的原尺度。

### 3.3 准确计费：不把原输入位长藏进常数

这里不求 `log|X_ij|`，也不把大的缩放因子读成短 bitstring。构造使用精确的零/符号测试、乘法和除法。

- 得到 `[I|X]`：沿用原文 `lp.tex:285–317` 的 bordered-minor pivot 和 Cramer 基构造，标量操作次数为维数的多项式。不用反复未约分的朴素消元代替其高度论证。
- 构造非零模式、森林并遍历：`O(r(n-r))` 标量零/符号测试，`O(n+|E|)` 离散图操作和标量乘除。
- 应用缩放及保存映回因子：`O(r(n-r))` 标量操作。

对有理输入，标准基变换 entries 是原 minors 的比值；每个树缩放因子是至多 `n−1` 个这些 entry 的绝对值的交替乘积或商。每个弦是至多 `n` 个因子的循环乘积比；若直接用两条根路径形成表达式，叶出现次数仍至多 `2n+1`。原文的 determinant 例程先保证各基 entry 的 pair 高度为多项式，随后这些多项式大小表达式保持该高度。因此不但约分后的有理数，而且原文未约分的 numerator/denominator pair 模型也可控制；依据是 `lp.tex:274–283` 的公式叶数计费。不能仅凭“乘除次数少”推出任意共享递推都有此性质。

**结论只是算术步骤数不依赖输入位长，且中间数高度受输入长度多项式控制。普通 bit 总时间仍包含读入、处理和输出原长有理数的成本。** 本预处理符合原论文强多项式模型，不声称 bit 总时间与输入位长无关。

## 4. 已证：所有剩余数值只出现在循环变量的稀疏多项式中

给每条弦保留独立变量 `γ_e>0`。森林 entry 为固定符号 `±1`，弦 entry 为 `σ_e γ_e`，零 entry 仍为零。

**minor 多项式定理。** `[I|bar X]` 的每个 square minor 都是 `k` 个变量的 squarefree 多项式，系数为 `0,±1`，至多 `2^k` 个非零单项，次数至多 `min(r,k)`。标准正交补基 `[-bar X^T|I]` 也有同样性质。

**证明。**

1. 展开选中的 identity columns 后，一个非零 minor 化为 `bar X` 的某个 square submatrix 的 determinant，至多差一个符号。
2. determinant 的非零排列项对应这个二分子图的 perfect matching，每条弦最多出现一次，所以单项 squarefree。
3. 固定某个被使用的弦子集 `S`。若这些弦不是 matching，根本没有相应排列项；否则删除它们的端点，余下排列必须完全由森林边构成。
4. 一个森林至多有一个 perfect matching：若有两个，其对称差为非空偶环的并，矛盾。
5. 因而每个弦子集至多贡献一个符号为 `±1` 的排列项，不会发生同一单项累积为大整数系数。共有至多 `2^k` 个弦子集。
6. 正交补基的 minor 展开单位列后变成 `bar X^T` 的 minor，性质相同。

**范围注意。** 上述系数 `0,±1` 的结论分别适用于 primal 标准基和 dual 标准基。原文 block basis 的 minor 可以是两个上述多项式的乘积，系数和变量次数不必仍是 `0,±1`、squarefree。不能将两个声明混同。前轮 shared-oracle 的固定基 minor 比值表示仍可用于衔接自适应限制。

### 4.1 森林分支真正删掉一层

若 `k=0`，全部 minors 都属于 `{0,±1}`，故上述两个标准基全幺模；它们的 entries 已是 `{0,±1}`，且全部非零 minor 的 log 都是 `0`。实现时依据原 entry 的符号直接写出短 bits `0,±1`，不把可能含大公因子的未约分标量 pair 交给 bit-LP。

对于当前 side-feasibility 实例，可以直接在这个短整数基上求

\[
v\in C',\quad v\ge e_i
\]

及其 Farkas 证书，使用普通 bit-polynomial LP 即得到只依赖维数的内部计算量。返回的向量/证书经固定 reciprocal map 映回原尺度。无需任何在线 minor-log oracle，也无需因幅值发现而重启。需要全部侧别时重复短数据 feasibility 或使用同一短数据原流程皆可。

这是当前 homogenized subspace 的结构条件。不能仅因原约束矩阵 `A` 的某种非零图无环，就断言加入 `b,c`、齐次化、primal-dual 组合之后的每个实例都满足它。一般 LP 的后续调用应分别检测。

### 4.2 一条环已经保留真实相消困难

取

\[
\bar X=\begin{pmatrix}1&1\\1&\gamma\end{pmatrix},
\qquad \det\bar X=\gamma-1.
\]

这个图只有一条弦。令 `γ=1+2^{-L}`，所有 entries 都在 `[1,2]`，但非零 minor 的 log 为 `−L`；令 `γ=1−2^{-L}` 又会改变 determinant 符号。任意固定 entry 精度都可能把两者及退化点 `γ=1` 混同。

所以本预处理确实去掉“纯单位尺度”，却不能把一般 determinant 的 log 变成弦 entry logs 的短线性组合。剩余问题是 `log|P(γ)|` 的相消，不能通过把所有 `γ` 截断到固定精度、只保留大小次序、或把 `log(a−b)` 写成 `log a−log b` 解决。

## 5. 失败是否能变成几何进展？一个否定示例和正确条件

取 `C=span(1,T)`，`T>4`。所有坐标都在 positive side，唯一非负 circuit 的支撑一直是 `{1,2}`；`C^⊥=span(−T,1)` 没有非零非负向量。这些侧别、支撑及符号模式对所有 `T>0` 都不变。

原 compressor 从 `J=∅` 开始时没有尺度，`compression.tex:241–248` 的最终 residual 容许量为 `2`。若先请求该 entry 的大 log，则 `log_2 T>2`（留出 proxy 误差后可取 `T≥16`）会失败，使 `J` 增大；但没有产生新的零坐标、维数下降或最小支撑缩小。

与此同时，上述支撑图是星形树，取 `D=diag(1,1/T)` 即把 `C` 化为 `span(1,1)`，完整删除该幅值。这说明 **原 oracle 的失败是“当前数值表示不够”的证据，不是“LP 几何已取得进展”的证据**。在 gauge 预处理后，至少此类失败应消失。

若要使每次残余失败带来几何进展，必须另证一个桥梁定理，例如：

> 在已做 gauge 规范化且固定原侧别语义的实例中，一个不能由当前证书集解释的新 polynomial-log，能产生一个可强多项式验证的对象；该对象使一个与输入位长无关的势函数严格下降，同时保留所有未排除的真实 witness circuits。

当前 dissociation 的 `|J|` 本来就是一种有限表示势函数；把它称为结构进展并不能减少代价。真正的新桥梁必须让旧查询成果可继续使用，或者使搜索维数/有效 circuit 家族缩小。

## 6. 有意义的替代接口：保存证书，而非直接冻结每次 proxy

可以把下一步研究目标写成清楚的三个义务。

### 6.1 语义不变量

设已记录历史 `H={(p^t,z^t)}`。对每条真实非负 circuit `u`，维持非空集合

\[
\mathcal A_H(u)=\{a\in[1,R]^{\operatorname{supp}u}\cap\mathbb Z^{\operatorname{supp}u}:
\text{每次历史查询的所有最大-surplus slots 都有正确标签}\}.
\]

正确接口应保证对 **每条** 真实 witness circuit，这个集合一直非空；未来增加约束时，新集合包含于旧集合。这样即使内部表示或 proxy 改变，仍有一个对整个已存历史一致的固定 demand hypothesis。当前 full-type extension 是保证该不变量的一种充分方式。

### 6.2 证书生成义务

若候选表示无法延拓，应返回一个具体、短的冲突对象：例如 common-lift 差分图的一条负环，或者足够小的一组 circuit/cofactor 约束；而不只是泛称“旧查询可能失效”。

但是该图的边包含从未显式出现的 circuits，故“发现短反例时可验证”不等于“总能在强多项式时间内找到反例”。必须给出 separation 或可替代的局部完备性定理。枚举所有 circuits，或把这一步调用为原任意精度 LP，都没有完成任务。

### 6.3 增量更新义务

冲突修复必须同时满足：

- 所有已经接受的历史仍满足 6.1，或者旧市场/搜索状态有一个被证明正确的可计算迁移；
- 新冲突使一个最多增长 `poly(N)` 次的离散证书集增长；
- 每次增量修复和生成的整数长度均有与原输入位长无关的控制界。

只证明新的 `f` 对新查询正确，没有证明旧标签对新的共同 demand 仍正确，就不能继续复用旧市场。当前 restart 是原文对此问题的完整处理，而不是可以随意删除的控制语句。

## 7. 哪些捷径不成立

1. **直接对原系数/真 minor logs 做普通弱多项式 LP。** 除非先给出其 encoding length 只依赖维数的界，否则把输入位长依赖带回内部次数。
2. **用任意精度 log 运算当一个常数成本 oracle。** 原文没有给这个操作；`compression.tex:305–367` 专门用混合的短 proxy/幂比较保证算术模型和中间高度。仅说“二分直到判定符号”可能有无界精度需求。
3. **存在短 chamber vertex，所以用 LP 找出来。** 隐式约束的 separation 和强多项式构造仍缺失；调用正在证明的通用强多项式 LP 会循环。`stage3_compression.md:46–50` 已指出此点。
4. **一条失败对应一次 rank drop。** 第 5 节给出反例。
5. **把离散 signs/拟阵当成全部数值几何。** 一般表示类有非平凡循环乘积比；`γ−1` 的近相消说明保留零模式及 entry 符号并不控制 minor magnitude。
6. **套用 contraction 定理就去掉压缩。** `contractions.tex:21–32` 的复杂度依赖精度/收缩 gap 的 bit 参数；在 LP 中仍须证明这些参数只依赖维数。其 piecewise-affine exactification 在 `134–144,171–172` 使用短有理数据的 vertex 界和普通 LP，不能直接替换为原长数据。

## 8. 与既有文献的关系

生成森林归一化及用非树边描述缩放等价类，属于表示拟阵的经典方法。Mayhew–Whittle–van Zwam 的论文在 Lemma 2.19 定义/使用 `T`-normalized matrices，并把来源追溯到 Brylawski–Lucas；同一节 Proposition 2.20 讨论固定 basis 下的 scaling equivalence：

- D. Mayhew, G. Whittle, S. H. M. van Zwam, *Stability, fragility, and Rota’s Conjecture*, 2010，Lemma 2.19，PDF 第 7–8 页：<https://homepages.ecs.vuw.ac.nz/~whittle/pubs/preprint-stability-fragility-and-rotas-conjecture.pdf>。

正对角缩放与 circuit ratios 在 LP 中已有更深的现成理论；Dadush–Huiberts–Natura–Végh 用 circuit-ratio digraph 的循环量寻找近最优缩放，并设计 scaling-invariant LP 算法。这与这里“先剔除可换单位的尺度、再研究循环量”的方向一致，但该文的条件数依赖不能直接等同于本次原论文的强多项式保证：

- D. Dadush, S. Huiberts, B. Natura, L. A. Végh, *A scaling-invariant algorithm for linear programming whose running time depends only on the constraint matrix*, Mathematical Programming 204 (2024), 135–206，DOI <https://doi.org/10.1007/s10107-023-01956-2>；作者预印本 <https://arxiv.org/abs/1912.06252>。

本轮应表述为“在正在审计的框架中加入并证明一个经典结构预处理”，而不是“发现此前不存在的规范化定理”。

## 9. 下一项最值得证明的结果

优先目标应是第 6 节的 **历史一致性 + 短冲突证书 + 增量修复**，作用于第 3–4 节已剔除 gauge 的 residual polynomial-log family。可检验的中间问题是：

> 能否仅用基本循环多项式和可强多项式找到的短 cofactor 环证书，维持所有真实 witness circuits 的历史一致性，而不要求原文的完整 bounded-affine type extension？

若答案为是，压缩就由“保证所有未见 affine tests 的万能替身”改成“只保证 LP 语义所需的可分离证书”，有望同时减少表示、重新计价及重启的耦合。若只能重新证明现有 full-type contract，而继续保留原市场重启语义，则主要仍是常数和参数优化。

## 10. 本轮 Lean 实际结果

新增文件 `lp_lean/LPCompression/GaugeNormalization.lean`，没有修改旧聚合或旧证明。实际执行：

```text
lake build LPCompression.GaugeNormalization
lake env lean Stage6GaugeAudit.lean
```

两条命令均返回 `exit code 0`，没有编译 warning。19 个命名定理逐个 `#print axioms`，仅出现 `propext, Classical.choice, Quot.sound`，没有 `sorryAx` 或新增公理。

已形式化内容：

- 正对角缩放保持零点/支撑、非负性、严格正性，正倒数存在且逆缩放恢复原向量；
- 任意向量集合的某坐标正非负 witness 在正缩放前后等价；
- primal/dual 互易缩放的内积与正交关系；
- 树边赋新缩放因子的正性、幅值变为 1，pivot identity entry 保持为 1；
- 四边环乘积比在正行列缩放下不变；
- `(0,1/3)` 内所有一元 coefficient-norm-at-most-4 affine nonnegativity tests 一致；
- 冻结第一答案为 `1/4` 后三个小 affine inequalities 无法同时成立；
- 三个原有理 minor 值的精确乘积不等式；
- 三条差分边组成的负环不可行。

未形式化：`log` 的单调性应用到本例的最后衔接、全局生成森林算法及覆盖性、perfect-matching 展开、全幺模结论、短数据 LP 调用/原实例映回的完整程序以及运行时间定理。相关手证明已给出，但不能把局部模块的编译范围扩张到这些部分。

复现/审计文件：

- `lp_lean/Stage6GaugeAudit.lean`
- `notes/stage6/gauge_normalization_build.log`
- `notes/stage6/gauge_normalization_axioms.log`
- `notes/stage6/gauge_normalization_build.json`（含源码 SHA-256 和 theorem inventory）

## 11. 附：尚未被搜索接口消费的近似 Plücker 结构

本节为后续有边界的探索，不增加 Lean 定理或新的全局算法声明。

### 11.1 原文检索结论

对 `lp_source/*.tex` 检索 `Plucker/Plücker/Grassmann/valuated/matroid`，未找到将 Grassmann–Plücker 关系或 valuated-matroid 交换用于 LP 搜索的论述。`tropical` 出现在 games 的相关工作及 `closing.tex:1–53`，后者通过 mean-payoff game 推出 tropical feasibility，是算法的后果，没有用 maximal-minor 三项关系加强 LP 的 price-search oracle。该结论限于已审阅的此版 TeX，不等于证明作者未考虑过这一方向。

### 11.2 已证小引理：真 log 的三项缺陷至多一

固定 rank-`r` 矩阵的 maximal minors，令 `S` 有 `r−2` 个列标号，`a,b,c,d` 是其外四个不同标号。按固定列顺序，三项 Grassmann–Plücker 恒等式是

\[
\Delta_{Sab}\Delta_{Scd}-\Delta_{Sac}\Delta_{Sbd}
+\Delta_{Sad}\Delta_{Sbc}=0.
\]

设三个乘积均非零，绝对值排序为 `P≥Q≥R>0`。对三个有符号实数和为零，唯一与其余两项异号的项的幅值等于另两者之和，故

\[
P=Q+R\le2Q,
\qquad 0\le\log_2P-\log_2Q\le1.
\]

于是三个 product-log sums

\[
\ell_{Sab}+\ell_{Scd},\quad
\ell_{Sac}+\ell_{Sbd},\quad
\ell_{Sad}+\ell_{Sbc}
\]

的最大值与次大值相差至多 `1`。有一个乘积为零、其余非零时，另外两项幅值严格相等，log sums 也严格相等；有两个乘积为零时第三个也为零。不能给零 minor 取普通实数 log。

此缺陷在正列缩放及可逆行基变换下不变：三个 product-log sums 都加上同一个公共量。这使它适合作为第 3 节 gauge 规范化后的结构不变量。

### 11.3 不能直接当成精确 valuated matroid

精确 tropical Plücker 条件要求极值至少取到两次；取 `log|Δ|` 的最大 convention 时，要求最大值并列。普通实数绝对值只有三角不等式，没有 non-Archimedean 的强三角不等式。

具体反例取

\[
A=\begin{pmatrix}1&0&1&1\\0&1&1&2\end{pmatrix}.
\]

其六个二阶 minors 为

\[
(\Delta_{12},\Delta_{13},\Delta_{14},\Delta_{23},\Delta_{24},\Delta_{34})
=(1,1,2,-1,-1,1).
\]

三个 Plücker product 的幅值是 `1,1,2`，product logs 是 `0,0,1`；最大值唯一，且上一节的常数 `1` 取到等号。因此不能直接把普通实数 minor logs 输入一个只对精确 valuated matroids 正确的算法。此反例也说明“稍近似”的误差不能无证明地丢弃。

### 11.4 一个容易忽略的事实：原 `f` 已保留粗近似 Plücker

**命题。** 在原 compression guarantee `f~_(2^K)g`、`||g−ell||∞≤δ=2^(−K)` 下，若 `K≥3`，对全部三个非零 Plücker products，`f` 的 product-log sums 最大值与次大值之差严格小于 `2`。

**证明。** 每个 product sum 由两个 log 相加，故从 `ell` 换成 `g` 的误差至多 `2δ`。三个数的最大值和次大值分别是 sup-norm-1-Lipschitz 的次序统计量：最大值显然如此；至少两个原数不小于原次大值，所以扰动后的次大值不小于它减去 `2δ`，反向同理。因此 `g` 的最大/次大间隙至多

\[
1+4\delta\le3/2<2.
\]

两 product sums 的差是 coefficient norm 至多 `4` 的整数 homogeneous form，故 `f~_(2^K)g` 保持它们的完整次序及并列。选 `g` 的最大和次大对应项 `G_i,G_j`，仿射形式 `2−(G_i−G_j)` 的 coefficient norm 至多 `6≤2^K`。它在 `g` 上严格为正，所以也在 `f` 上严格为正，证明结论。

**零项限定。** 若恰有一个真实 product 为零，另外两个真实 product sums 相等；相应 `g` sums 相差至多 `4δ≤1/2`。用 coefficient norm 至多 `5` 的两形式 `1±(G_i−G_j)`，可得相应 `f` sums 相差严格小于 `1`。不能据此称 `f` 保留真 log 的精确并列：允许的小扰动 `g` 本来就可能打破等式。零/nonzero 仍由原标量 minor 精确测试决定。

**算法含义。** 新机会不是补上原压缩完全没有的关系，而是让搜索真正利用已经存在的 joint minor 结构。当前 price search 为任意 hidden-demand hypotheses 工作；单条 circuit 的未知 demand 与别的 circuits 共同来自一份 minor-log 向量这一事实，没有成为其搜索状态或进展证明的一部分。需要一个只访问多项式多个局部交换对象、同时维护共同语义的 LP 专用接口。

### 11.5 已有可借理论与不能跳过的桥梁

Nima Anari 与 Thuy-Duong Vuong 的 *An Extension of Plücker Relations with Applications to Subdeterminant Maximization*（APPROX/RANDOM 2020）用扩展 Plücker 恒等式证明 approximate exchange，并让两步局部搜索达到 `k^{O(k)}` 的 subdeterminant approximation。可参见该文 Theorem 11、Lemma 6：

<https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.56>

其 Proposition 7 对任意初始子矩阵给出的步数依赖 `log(maxdet/|det(initial)|)`；论文随后用 Lemma 8 的有保证初始化把这个比值控制为仅依赖维数的量。借用时应连同初始化与算术模型一起审查，不能只引用“每步翻倍所以多项式”，也不能误说该文忘记处理初始化问题。

即便拿到完整的有界步数 volume 搜索，目标仍是 determinant 大小，而 LP 需要定侧或得到原尺度的面/支撑证书。两者之间尚有实质桥梁。

### 11.6 反例：巨大的残余 minor gap 不推出面进展

令

\[
C=\operatorname{rowspan}\begin{pmatrix}
1&0&1&1\\0&1&1&\gamma
\end{pmatrix},\qquad \gamma=1+2^{-L}.
\]

这是已经做过森林规范化、只有一个循环变量的实例。minor `Δ34=γ−1` 的 log 是 `−L`，却有严格正向量

\[
(1,1,2,1+\gamma)\in C.
\]

故不存在非零 `v∈C^⊥∩R^4_+`；否则与此严格正向量的内积既正又为零。也没有任何坐标在全部非负可行向量上被迫为零。所有 `γ>1` 的六个 maximal minor 符号还保持相同。

因此近似 Plücker、任意大的 residual log gap、相同 oriented-matroid signs 三者一起，也不能仅凭幅值推出 forced-zero face。一个正确接口必须允许返回 primal witness，并必须利用 circuit 的方向/正性，不能把每次 volume 改善直接收费为“面下降”。

### 11.7 具体的候选桥梁接口（未证算法）

给定已被证明为零的坐标集 `Z`、活跃子空间 `C_Z=C∩{u_Z=0}`、目标 `i∉Z`，维护一个规范化基、精确 signed fundamental circuits 及已查询的近似 Plücker 数据。希望建立的局部交换子程序在 `poly(N)` 次可计算交换/短冲突修复内返回下面之一：

1. **原尺度 witness：** `u∈C_Z`、`u≥0`、`u_i>0`；目标定侧完成。
2. **原尺度 face certificate：** `v∈C_Z^⊥`，在所有活跃坐标 `j∉Z` 上 `v_j≥0`，并在非空新集合 `S⊆[N]\Z` 上严格为正。若 `i∈S`，目标在另一侧；否则令 `Z←Z∪S`，继续更小的活跃问题。

**返回之后的进展引理已证。** 对任意 `u∈C_Z∩R^N_+`，有 `0=〈u,v〉=Σ_(j∉Z)u_jv_j`；各项非负，故 `u_j=0` 对每个 `j∈S` 成立。因此加入这些零约束不损失任何真实可行向量，且新的活跃坐标至少减少一个；这种进展至多 `N` 次。证书可用原标量线性代数和符号测试核验。

**与可选支撑面的区别。** 这里的 `forced-zero` 证书保存全部非负可行向量；architecture 笔记中的 `FaceStep` 只要求选择的支撑面仍保留至少一个目标 witness，允许舍弃其他可行向量，两者是不同进展契约。如果已求出全部被迫为零的坐标，则非负锥在剩余活跃坐标上有一个全正向量：为每个活跃坐标各取一个在那里为正的非负向量并相加即可。因此不存在新的非平凡 `forced-zero` 证书。第 11.7 节的候选接口此时只能返回 primal witness，不能被当作可保证继续降维的机制；要继续选择更小支撑，需要另证较弱的目标-witness-preserving `FaceStep`。

**缺失的核心。** 尚未证明近似 Plücker 的局部交换能在与输入位长无关的次数内产生上述任一证书，也未证明更新时能维持第 6 节的全部历史 demand 一致性。第 11.6 节表明必须保留两种返回分支。这个接口把下一步任务缩成“近似交换如何产出有方向的证书”，而没有把一个 volume 势函数误报成 LP 的面进展。

## 12. 可运行的有限预处理原型

`notes/stage6/gauge_normalization.py` 仅用 Python 标准库 `Fraction`，实现已给定标准基 `[I|X]` 的确定性森林 BFS 正缩放，输出 `alpha,beta`、规范化 `X`、树/弦列表、正负侧的映回因子。运行 `python notes/stage6/gauge_normalization.py` 已成功，精确结果保存在 `gauge_normalization_checks.json`。

有限检查覆盖 4 个带符号/孤立顶点/有环小矩阵：再次作正行列缩放后，固定森林的规范化结果不变；树边幅值等于 `1`；两个森林实例的 primal/dual 标准基共检查 245 个 square minors，全部属于 `{0,±1}`。另检查 `γ=1−2^(−80),1,1+2^(−80)` 的单环实例，determinant 分别精确为 `−2^(−80),0,2^(−80)`，相消及退化没有被截断掉。

这是预处理实现和有限实例的精确复核，不是完整 LP 实现、普遍图论/行列式定理的机器证明或 Python bit 运行时间独立于输入位长的声明。

