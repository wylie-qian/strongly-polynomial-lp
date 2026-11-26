# 第 7 轮：Plücker 结构、循环不变量与原输入上的共同提升

日期：2026-11-26。

原论文版本固定为 `openai/math@92b516ef8e2abf66c3db7aa31438d3010bc7956f`。本文接续第 6 轮 `compression_structure.md` §11，重点是辨清哪些局部结构能够替代原 common-lift 接口；不声称得到新的全局强多项式算法或新的指数上界。

## 1. 核心区别：三个不能混在一起的要求

给一套新的 minor 数据，有三个不同问题：

1. **内部可实现性。** 它们是否来自某个实矩阵？精确 Plücker 等式，加上必要的非零条件、符号及跨秩相容性，是这类问题的约束。本文的反例直接使用真实矩阵，所以满足所有实际需要的行列式恒等式，不依赖把一条必要条件误当充分条件。
2. **组合语义相同。** 新旧矩阵是否具有相同的 oriented matroid？这已经保留有符号 circuit 支撑，因而保留正 circuit 支撑及相关 LP 侧别。
3. **原证明所需的共同提升。** 对一个查询 (p)，由代理数据给出的全部归一化 cofactor 比较，是否能在**原输入**的一次共同正坐标缩放上近似实现？这同时约束许多行，不能让每行各自选择缩放。

第 2 项不蕴含第 3 项。后文给出真实矩阵的 2×4 反例，甚至允许每个归一化比值有 `1/10` 的绝对误差仍失败。

也不能反过来说原压缩必须精确保留原矩阵的全部 projective 不变量。原 (f) 根本不必是一套实际矩阵的 minor logs，而且原 common lift 使用截断和有限精度。准确要求是：**每个查询所产生的有限精度比较系统，都在原输入的正缩放轨道上可实现。** 精确 diagonal equivalence 是一个更强、便于分析的基准，不是原接口的必要条件。

## 2. 原 common-lift 接口到底要求什么

原文 [calibration.tex](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/calibration.tex) 的 “Cofactors” 和 “The common lift” 两节要求：对每条 cofactor 行 (c)，在代理数据及查询价 (p) 下选最大位置 (t)，令

\[
w_{cs}=\rho_s(f,p)-\rho_t(f,p)\le0.
\]

同一个真实价格向量 (\widehat p) 必须使所有行同时满足

\[
\left|\frac{|(cD(\widehat p))_s|}{|(cD(\widehat p))_t|}
-2^{w_{cs}}\right|\le 8e,
\qquad e=2^{-(P+6)}.
\tag{CL}
\]

接口还包括没有显式查询到的 circuit 行。因为原校准精度 (P\ge1)，有 (8e\le1/16<1/10)。

原文先在 log 空间写网格区间约束：大于截断值的比较落入一个长度 (e) 的网格格子；小于截断值的比较只保留上界。代理全型条件将整个系统的可行性转移到接近真 log 的 (g)，最后得到 `(CL)`。

因此，若一种替代数据虽然严格满足 Plücker、符号和一切内部矩阵关系，却不能在原输入上满足 `(CL)`，它就**不能直接代入现有这条校准证明**。这不排除为它设计另一套只依赖正 circuit 支撑的算法。

## 3. 精确正坐标缩放：循环不变量给出完整判据

### 3.1 固定一个共同基后的定理

设两个秩为 (r) 的矩阵取同一个基列集合，并规范化为

\[
B=[I_r\mid X],\qquad \widehat B=[I_r\mid\widehat X].
\]

假设 (X,\widehat X) 有相同的零模式及非零项符号。建立二部图：左边是基坐标 (i\in[r])，右边是非基坐标 (j\notin[r])，非零 (X_{ij}) 对应一条边。定义

\[
a_{ij}=\log_2\left|\frac{\widehat X_{ij}}{X_{ij}}\right|.
\]

下列条件等价：

- 存在正对角矩阵 (D)，使 (\operatorname{rowspan}\widehat B=\operatorname{rowspan}(BD))。
- 存在实数 (q_k)，对每条边有 (a_{ij}=q_j-q_i)。
- 二部图每个循环的交替 log 和为零。
- 每个循环上的交替乘积比在新旧矩阵中相同。

只需检查任意一棵生成森林所确定的 fundamental cycles。

**证明。** 若 (\widehat B=LBD)，比较基列得

\[
I_r=L D_{[r]},\qquad L=D_{[r]}^{-1}.
\]

故 (\widehat X_{ij}=X_{ij}d_j/d_i)。取 (q_k=\log_2d_k) 得第二条。势差沿循环相消，得到必要性。反之，先在每个连通分量选根，沿生成树累加边标签定义 (q)；所有 fundamental cycle 和为零保证非树边也满足势差等式。再令 (d_k=2^{q_k})。

这是标准的树规范化与循环一致性事实，不应包装成新的矩阵表示理论结果。本轮用途是把它放到**多个 circuit 图表必须使用同一坐标缩放**的接口中。

### 3.2 四项 cross-ratio 不是一般情形的完整判据

当两行共享两列时，

\[
\frac{c_{ri}c_{sj}}{c_{rj}c_{si}}
\]

在独立正行归一化和共同正列缩放下不变。但支撑图可能有无弦 6 环而没有任何 4 环。此时所有 4 环测试都没有内容，6 环乘积仍能区分正缩放轨道。必须允许一般循环，或等价地检查生成森林的所有 fundamental cycles。

单条 circuit 内的坐标比值自身不是正坐标缩放不变量；只有把若干行的比值沿闭环组合起来，坐标缩放才相消。

## 4. 与原 `(CL)` 直接对齐的 2×4 反例

考虑真实矩阵族

\[
B_\gamma=
\begin{pmatrix}
1&0&1&1\\
0&1&1&\gamma
\end{pmatrix},\qquad \gamma>1.
\]

其按列序排列的二阶 minors 是

\[
(\Delta_{12},\Delta_{13},\Delta_{14},\Delta_{23},\Delta_{24},\Delta_{34})
=(1,1,\gamma,-1,-1,\gamma-1).
\]

所有 (\gamma>1) 有相同的 maximal-minor 符号、相同的全部 minor 零模式和符号；并严格满足

\[
\Delta_{12}\Delta_{34}-\Delta_{13}\Delta_{24}
+\Delta_{14}\Delta_{23}=0.
\]

取原输入 (B_4)，而代理数据取 (B_2) 的**真实** minor logs。这不是只满足近似 Plücker 的合成对象；它是一套完全可实现的数据。

两条行

\[
u=(1,0,1,1),\qquad v_\gamma=(0,1,1,\gamma)
\]

都是正 circuit：任何支撑包含在第一行支撑中的行空间向量，其第二个基坐标为零，因而只能是第一行的倍数；第二行同理。它们也直接出现在原文 cofactor 列表中：(j=1) 给出 (u)，(j=2,T=(1)) 给出 (v_\gamma)。

在代理查询 (p=0) 处：

- (u) 的三个非零项全为 1，任何固定 tie rule 都会选其中一个为 pivot；其第 3、4 项相对 pivot 的目标值均为 1。
- (v_2) 的唯一最大项是第 4 项，其第 3 项相对第 4 项的目标值为 (1/2)。

设原输入 (B_4) 存在共同正缩放 (D=\operatorname{diag}(d_1,d_2,d_3,d_4))。记 (\alpha>0) 为第一条行在所选 pivot 上的缩放后幅值；不论 tie rule 选哪里，都有

\[
x=\frac{d_3}{\alpha},\qquad
y=\frac{d_4}{\alpha},\qquad
z=\frac{d_3}{4d_4},\qquad
x=4yz.
\]

若三个目标都允许 `1/10` 误差，则

\[
|x-1|\le\tfrac1{10},\quad
|y-1|\le\tfrac1{10},\quad
|z-\tfrac12|\le\tfrac1{10}.
\]

从而

\[
x\le\frac{11}{10},\qquad
y\ge\frac9{10},\qquad
z\ge\frac25,
\]

但同时

\[
x=4yz\ge4\cdot\frac9{10}\cdot\frac25
=\frac{36}{25}>\frac{11}{10},
\]

矛盾。因此 `(CL)` 的更小容差也不可能成立。

**与 paired-slot 结构的关系。** 将这四个坐标放在四个正槽，负槽放零列，即已满足校准定理允许的一般 paired-slot 子空间输入。正槽上的 (d_i=2^{-\widehat p_i}) 可取任意正数，而负槽缩放由 reciprocal 条件决定；零列不增加约束。若要求采用 LP 主证明的 (W=C\times C^\perp)，也可取 (C=\operatorname{rowspan}B_\gamma)，补入其正交补块。上面的三个必要比较仍包含在全系统内，额外约束不能使原本不相容的三个比较变得相容。

**精确结论。** 近似 Plücker + oriented-matroid 符号不够；即使加强成“来自另一个真实矩阵，符号全部相同”，也不能无条件替代原 full-type extension，继续沿用原 common-lift 证明。这个反例不反驳 oriented matroid 对 LP 侧别的语义充分性，也不反驳另行设计更弱接口的可能性。

## 5. 每两条 circuit 都能对齐，全体仍不能：真实 6 环例子

令

\[
B_\gamma=[I_3\mid X_\gamma],\qquad
X_\gamma=
\begin{pmatrix}
1&1&0\\
0&1&1\\
\gamma&0&1
\end{pmatrix},\qquad \gamma>0.
\]

三行都是正 circuit，证明与上一节的基坐标论证相同。

比较原 (B_\gamma) 与目标 (B_1)。只看非基坐标 4、5、6，分别记其正缩放为 (x,y,z)。将每行整体归一化后，要逐行与 (B_1) 对齐，三条行分别要求

\[
x=y,\qquad y=z,\qquad \gamma x=z.
\tag{6-cycle}
\]

任意两条都有正解：

| 选中的行 | 一组 ((x,y,z)) |
|---|---|
| 第 1、2 行 | ((1,1,1)) |
| 第 1、3 行 | ((1,1,\gamma)) |
| 第 2、3 行 | ((1,\gamma,\gamma)) |

各行的基坐标可分别缩放至相同的行归一化幅值，不产生额外冲突。但三条一起要求 ((\gamma-1)x=0)，在 (\gamma\ne1,x>0) 时不可能。

这仍是“真实矩阵 + 完全相同的 minor 符号”的反例。因为 (X_\gamma) 的支撑是无弦 6 环，任何 2×2 子图都没有循环，每个二阶 minor 至多含一个非零 matching 项；完整行列式为 (1+\gamma>0)。所以所有正 (\gamma) 的所有 square-minor 符号相同。

### 5.1 局部检查范围必须随维数增长

对任意奇数 (r\ge3)，取 (X_\gamma=I_r+P_\gamma)，其中 (P_\gamma) 是沿一个 (r)-循环的加权置换矩阵，只有一条循环边权为 (\gamma>0)，其余为 1；再取 (B_\gamma=[I_r\mid X_\gamma])。

非基支撑图是无弦 (2r) 环。任意 proper square submatrix 的支撑是森林，因而最多有一个非零 perfect matching；完整行列式是

\[
\det X_\gamma=1+\gamma>0.
\]

所以所有 (\gamma>0) 仍有同一 minor 符号模式。任意真子集的 fundamental row charts 删除了至少一个环节点，支撑变成森林，均可同时对齐；全部 (r) 个 charts 则要求循环乘积一致，迫使 (\gamma=1)。

这说明不存在一个与维数无关的常数 (k)，使“任意至多 (k) 条 circuit charts 分别可共同对齐”就能保证全局对齐。这里没有否定长度随顶点数增长的循环判据；下一节恰好给出这个正确判据。

## 6. 最小共同拟合误差恰等于最大绝对环均值

这是经典 difference constraints 和 cycle-mean 理论的应用；本轮价值在于给 common-lift 设计一个可定量审查的局部接口，而非声称发明新的图算法。环均值的经典原始出处见 [Karp, 1977 技术报告／1978 论文](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1977/Archive/ERL-m-77-47.pdf)。

### 6.1 完整有限图定理

设有限有向图中每条比较边 (e:u\to v) 都有反向比较边 (\bar e:v\to u)，且

\[
a_{\bar e}=-a_e.
\]

允许平行边。给定 (\varepsilon\ge0)，下列两项等价：

\[
\exists q\in\mathbb R^V\quad
|q_v-q_u-a_e|\le\varepsilon\quad\text{对所有边 }e;
\tag{Fit}
\]

\[
\left|\sum_{e\in C}a_e\right|
\le |C|\varepsilon\quad\text{对所有非空有向简单环 }C.
\tag{Cycle}
\]

这里 2 环以及由不同平行边及其反向边构成的环都必须包括；不能只检查底层简单无向图的一组无标签环。等价地可检查所有长度不超过 (|V|) 的闭游走。

**必要性。** 沿闭环相加，势差望远镜相消，再用三角不等式。

**充分性。** 将 `(Fit)` 写成差分约束

\[
q_v-q_u\le a_e+\varepsilon.
\]

反向边同时给出所需下界。`(Cycle)` 保证每个简单环的总约束权重非负；闭游走可分解为简单环，所以不存在负环。加一个到所有顶点的零权超级源，取最短路距离作为 (q)，即满足所有差分约束。

反向闭环的标签和恰为原环的相反数，因此只保留一个方向时不能丢掉绝对值。

设没有非空环时最大值按 0 解释，则

\[
\boxed{
\varepsilon_*:=\min_q\max_{e:u\to v}|q_v-q_u-a_e|
=\max_C\frac{\left|\sum_{e\in C}a_e\right|}{|C|}.
}
\tag{Defect}
\]

最小值确实取到：右边是有限个简单环均值的最大值，取此容差后，充分性直接构造可行势。对反向闭合的标签体系，右边也等于负的最小有向环均值。显式图上的数值可用经典 (O(|V||E|)) 算术操作的环均值算法计算；这只是显式图成本，不包括找出图中所有隐藏 cofactor 边的成本。

这里还假定边标签 (a_e) 已经是该图算法可用的显式数值输入。若把 (a_e) 定义成精确子式比值的对数，不能因此把精确 logarithm 视为原标量模型的一次免费操作；仍须处理其表示、近似区间及比较。循环公式首先是数学刻画，不自动给出原输入上可执行的强多项式对数计算器。

### 6.2 6 环例子的精确误差阈值

把 `(6-cycle)` 改写成三个 log-ratio 比较：4→5 的目标势差为 0，5→6 为 0，6→4 为 (-\log_2\gamma)。该三边环的缺陷是 (-\log_2\gamma)，所以最小统一 log-ratio 容差恰为

\[
\frac{|\log_2\gamma|}{3}.
\]

例如 (\gamma=2) 时为 (1/3)。取 (q_4=0,q_5=1/3,q_6=2/3) 达到这个下界。这里的误差定义是每个**坐标比值**的 log 误差；若改成二部 incidence 图的逐条 entry-log 误差，环有 6 条边，分母会变成 6，不能混用。

### 6.3 与原 common lift 的差别和机会

原比较系统包含非对称网格区间和截断后的单边约束，故不能直接把 `(Defect)` 的对称统一容差公式照搬过去。它的正确推广仍是“对应差分约束图无负环”。

有希望削弱 full-type guarantee 的对象因此是：**原查询可能产生的短循环投影不等式**，而不是所有小系数 affine forms。但这里尚有两个缺口：

- 图包含所有 cofactor 行，数量可能指数级；目前没有给出针对未见边、未见负环的强多项式 separation oracle。
- 每次查询会改变 pivots、截断区间和网格端点；只维护当前显式图相容，不保证下一次查询及所有 unseen circuits 相容。

第 3 轮 `GraphPotential.lean` / `CommonLift.lean` 已经证明短闭游走、平行边及 signed-price 的一般可行性转移。本轮不是重复宣称这一结果，而是把兼容性障碍提炼为可测量的 cycle defect，并给出满足 Plücker 的真实矩阵反例。

## 7. 一个容易产生假进展的 basis-graph 检验

若在基图的顶点上直接给定一个标量函数 (h(B))，再把交换边的权定义为

\[
h(B')-h(B),
\]

则任何闭环的边权和都自动为零。这只说明它是一个顶点势的梯度，完全没有证明它来自**地面坐标**上的共同缩放。

真正的 diagonal action 要求更强的形式

\[
h(B)=c+\sum_{i\in B}q_i.
\tag{Base-affine}
\]

例如 (U_{2,4}) 的三个成对补基组合有相同的总 incidence vector，故 `(Base-affine)` 必须满足

\[
h(12)+h(34)=h(13)+h(24)=h(14)+h(23).
\]

对上一节真实的 (B_4\to B_2) maximal-minor log 差，三者分别是 (-\log_2 3,0,-1)，显然不满足，尽管基图上按顶点差定义的每个闭环和仍自动等于零。

因此，若下一步使用“局部 basis exchange + 环一致性”，必须明确环是在什么空间上、边标签是什么、是否检验了交换方向跨上下文的一致性。不能拿任何标量函数都满足的望远镜恒等式充当 global common-lift 证书。

## 8. 本轮 Lean 覆盖与未覆盖部分

新增 `lp_lean/LPCompression/ProjectiveInvariant.lean`，11 个具名定理，实际单模块编译退出码为 0、无错误或警告输出。没有修改 aggregate 文件，没有使用 `sorry`、`admit` 或新增公理。

已由 Lean 检查：

- 任意共同势对闭游走缺陷的上界；
- 有限双向、反对称标签的**简单有向图**上，短闭游走绝对缺陷判据与共同势存在性的充要性；
- 零缺陷的精确势特例；
- (\gamma=4\) 输入、(\gamma=2\) 目标的 `1/10` 归一化比值不相容，包括正缩放后的恒等式 (x=4yz)；
- rank-2 家族的 Plücker 多项式等式；
- 3-chart 系统任意两条可满足、三条不能同时满足的代数核心。

纸笔证明、未在新模块中完整 formalize：矩阵所有 minor 符号的描述、这些行为 circuits 的矩阵空间论证、任意奇数 (r) 的长环族、平行边版本的 `(Defect)` 及最大值取得。平行边 feasibility 已在原有 `CommonLift.lean` 通过每对顶点选最紧边处理；新模块没有冒充重新形式化全部 multigraph path 结构。

## 9. 对后续研究的明确约束

这一轮支持把问题重新表述成：**怎样用较少的、可分离的、查询相关的循环约束，保证原输入上的有限精度共同几何，而不要求构造另一个完整短矩阵？**

目前已经排除两条过于直接的替代：

1. “有近似 Plücker 和符号，所以可以继续用原 common-lift 证明”；2×4 反例否定。
2. “每个固定大小的 circuit 集都能独立对齐，所以全体能对齐”；任意长无弦循环族否定。

仍然开放的是如何利用 Plücker、circuit elimination 或输入结构，从少量可见数据中**推出未见比较边的循环约束**，并以强多项式成本找到违反约束的证据。这里才有机会减去原来的全型压缩机制；当前还没有完成这一步。
