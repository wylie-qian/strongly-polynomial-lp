# Stage 7：市场下降的精确残差、带符号层分解与步法边界

日期：2026-11-26。研究对象是原稿 `prices.tex` 中**一次固定 wealth、固定 expert records 的求价子问题**。本文不把一个子问题中的势函数变化，跨外层查询后的 wealth 更新累加；也不宣布新的整体 LP 时间指数。

原稿固定版本：`openai/math` commit `92b516ef8e2abf66c3db7aa31438d3010bc7956f`，目录 `preprints/Strongly-polynomial-linear-programming-November-24-2026/build`。原文市场和最小 payoff 定义见 [prices.tex](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/prices.tex)。

## 1. 本轮最关键的三个结论

1. Stage 6 的流缺口不只是一个非最优证据。它**精确等于**当前市场的最小一范数次梯度残差，也精确等于单位无穷范数内的最大瞬时下降率。一次 max-flow 同时给出最陡方向和达到最小残差的 allocation。
2. 对任意实方向，有一个精确的带符号层分解。它解释了为何三值方向 `{-1,0,1}^N` 足够，并使负 gain 成为真正的 bisubmodular 函数。这里的离散凸性是**当前价格的方向导数结构**，不能直接升级成整个价格问题满足某个现成 L-natural 凸算法的全部假设。
3. 走到第一个新 tie 会保持残差不增；但整条射线精确最小化会破坏这个性质，甚至让唯一最陡方向重复出现。下面给出只有三位专家、两个价格的精确反例。因此后续应研究“残差平台上的支持面如何更新”，而不应凭最陡方向有限就声称步数多项式。

## 2. 模型与符号

每个专家 e 有财富 `w_e>0`，一个 outside option（向量 0，效用 0），以及若干选项 `(b,q)`，其中 `q∈{±e_i}`、效用为 `b−q·y`。设

\[
 U_e(y)=\max(0,\max_{(b,q)\in e}(b-q\cdot y)),\qquad
 \Phi(y)=\sum_e w_eU_e(y).
\]

在当前价格 y，令 `A_e` 为活跃选项的 payoff 向量集合，outside 若活跃则包含 0。记

\[
 g_e(d)=\min_{q\in A_e}q\cdot d,\quad
 G_y(d)=\sum_e w_eg_e(d)=-\Phi'(y;d),\quad W=\sum_e w_e.
\]

相同 active set 可以合并为一个 group 并加总财富。给每组财富在活跃选项上分配，所得总 payoff 向量为 `p`；`−p` 是次梯度。所有次梯度恰由这些 allocation 得到，因为有限个仿射函数的 max 的次梯度是活跃斜率的凸包，而有限正权和对应 Minkowski 和。

以下所有构造允许任意有限数目的活跃选项。原实现每位专家只有常数多个 slots，稀疏图因此为线性大小（相对于当前显式 group 数）。

## 3. 定理 A：一个缺口，三种完全相同的含义

沿用 Stage 6 的兼容关系：两个 active groups 有相反 signed slots 时相容；某组含活跃 outside 时允许自相容。建立左右两份 group 的网络，source→left 和 right→sink 的容量为 group wealth，相容弧容量为 W。令最大流值为 F，定义 `Δ=W−F`。则

\[
\boxed{
\Delta
=\min_{s\in\partial\Phi(y)}\|s\|_1
=\max_{\|d\|_\infty\le1}G_y(d)
=\max_{d\in\{-1,0,1\}^N}G_y(d).
}
\]

特别地 `Δ=0` 当且仅当当前 y 是这个固定市场的全局最优价格。

### 3.1 部分流给出 `min residual ≤ Δ`

对每条相容弧的流量 f，在两端选取一对相反活跃 slots，分别放入 f/2 的财富。outside 自环则两半都分到该组的 outside。这样每组已分配的财富为其流入、流出之和的一半，不超过原财富；所有坐标已经平衡；总已分配财富为 F。

每组剩余财富随意分配到该组一个活跃选项，总剩余财富恰为 Δ。每个选项向量一范数至多 1，所以完成后的总 imbalance p 满足 `||p||₁≤Δ`。因此存在次梯度 `s=−p`，范数至多 Δ。

### 3.2 最小割给出一个三值方向，gain 至少 Δ

若 Δ>0，最小割容量严格小于 W，不会割断容量 W 的兼容弧。取割中 source 侧的 left groups 集合 A，令 Γ(A) 为其全部相容 neighbors。最小割表达式给出

\[
 w(A)-w(\Gamma(A))=W-F=\Delta.
\]

收集 A 中所有活跃 signed slots。一个坐标只出现正号时令 `d_i=1`，只出现负号时令 `d_i=−1`，两者都出现或都未出现时令 `d_i=0`。

- `e∈A\Γ(A)`：没有活跃 outside，且每个活跃 slot 都有 payoff 1。否则相反 slot 也在 A 中，会使 e 成为 neighbor。
- `e∈Γ(A)\A`：least payoff 至少 −1。
- `e∈A∩Γ(A)`：活跃 slots 已在 A 的集合中，其 payoff 只能是 0 或 1；outside 也为 0。
- `e∉A∪Γ(A)`：其活跃 slots 的相反号未出现在 A，故 payoff 不会是 −1。

于是 `G_y(d)≥w(A)−w(Γ(A))=Δ`。若 Δ=0，取 d=0。

### 3.3 一个配对不等式把上下界闭合

任意完整 active allocation p 和任意 `||d||∞≤1` 都满足

\[
 G_y(d)\le p\cdot d\le\|p\|_1.
\]

第一步是 least payoff 不超过该 allocation 的平均 payoff；第二步是范数配对。结合前两段，得到

\[
 \Delta\le G_y(d_{cut})\le\|p_{flow}\|_1\le\Delta.
\]

全部取等。故 cut direction 是**精确最陡方向**，流完成得到的是**精确最小一范数残差**。这不需要把一个抽象 minimax 定理当作算法；具体 primal/dual 证书已经给齐。

## 4. 定理 B：带符号层分解，解释为什么实方向可离散化

令 d 的互异正坐标幅度为 `0=t₀<t₁<…<t_k=M=||d||∞`。定义

\[
 v_i^j=\begin{cases}\operatorname{sign}(d_i),&|d_i|\ge t_j,\\0,&|d_i|<t_j.\end{cases}
\]

则

\[
 d=\sum_{j=1}^k(t_j-t_{j-1})v^j,
 \qquad
 \boxed{G_y(d)=\sum_{j=1}^k(t_j-t_{j-1})G_y(v^j).}
\]

第二式不来自任意 min 与 sum 可交换。关键是这一组特定层有**共同最小选项**：对标量 a，带符号阈值函数 `T_t(a)=sign(a)·1{|a|≥t}` 单调不减；对 signed unit option，`q·v^j=T_{t_j}(q·d)`。因此在原方向 d 下最小的同一个 q，在每个层 j 下仍最小。

当 `M≤1`，把缺失质量 `1−M` 放到零方向，上式把 G(d) 表为一个 ternary chain 上的凸组合。因此最大 unit-cube gain 必在 ternary direction 处达到。如果任意实方向有正 gain，则它的至少一个 ternary layer 也有正 gain。方向个数仍然可能指数多，流算法避免了枚举。

### 4.1 bisubmodularity 是实际命题，而非相似性类比

记 `H(d)=−G_y(d)=Φ'(y;d)`。它是凸、正齐次函数，而且由上面的 signed-order chain 唯一插值出来。对 ternary x,y，定义

- meet：两坐标相等则保留该值，否则置 0；
- join：一致的非零值保留；一个为 0 时取另一个；正负冲突时置 0。

中点 `(x+y)/2` 的两个阈值层恰为 join 和 meet，所以

\[
 H((x+y)/2)=\tfrac12 H(x\sqcup y)+\tfrac12H(x\sqcap y).
\]

再用凸性，得到

\[
 H(x\sqcup y)+H(x\sqcap y)\le H(x)+H(y).
\]

这就是 bisubmodularity。当前 H 恰为其 ternary restriction 的 Lovász extension。术语和一般表征可对照 Kolmogorov, *Generalized roof duality and bisubmodular functions*, NIPS 2010，Section 2、Theorem 5：[作者论文](https://proceedings.neurips.cc/paper_files/paper/2010/file/093f65e080a295f8076b1c5722a46aa2-Paper.pdf)。上面给出了本市场所需的独立短证明。

**适用边界：** 这识别的是每个 y 的局部方向函数。当前市场的特殊 bisubmodular 函数可以用第 3 节的流解决；一般 bisubmodular 函数不能据此断言一轮普通 min-cut 即可解决。我们也没有证明价格函数 Φ 本身在所需离散格上满足 L-natural 凸性或某个现成强多项式下降定理。

## 5. 定理 C：全局 gap 的精确残差证书，以及可显式给出的价盒

取最小范数次梯度 s，`||s||₁=Δ`。对任意全局最优价格 y*，次梯度不等式给出

\[
 0\le\Phi(y)-\Phi(y^*)
 \le s\cdot(y-y^*)
 \le\|y-y^*\|_\infty\Delta.
\]

所以 `gap≤dist∞(y,Opt)·Δ`。若当前价格和某个最优价格均在 `[-P,P]^N` 中，则 `gap≤2PΔ`。

### 5.1 不必凭空假设最优点在盒内

若所有 bids 满足 `b≤B`，且 `B≥0`，逐坐标截断 `C_B(y)` 到 `[-B,B]` 不会增加任何专家的 utility。

对 signed coordinate 值 t，`C_B` 是奇函数，且

\[
 b-C_B(t)\le\max(0,b-t).
\]

证明分三段：t 在盒内时不变；`t>B` 时截断后的 utility `b−B≤0`，被 outside option 吸收；`t<−B` 时截断只让该 utility 下降。每个专家取 max，便有 `U_e(C_B(y))≤U_e(y)`。

因此连续函数 Φ 在紧盒上的极小点也是全空间极小点。这里**只需要 bid 的上界**，不需要 bid 的绝对值，也不需要最小 wealth 的下界。对任意 y，可直接使用

\[
 \Phi(y)-\Phi^*\le(B+\|y\|_\infty)\Delta;
\]

若先截断再求残差，则为 `2BΔ`。原隐式专家的 bids 由有界猜测和记录中的 threshold 决定，能从这些数据给出 B；本文没有把 B 当成维数的常数。

**这是一条误差证书，不是强多项式迭代次数界。** B 的数值本身可能很大；原框架维持的半整数价格、记录长度和唯一 tie 规则，也不能自动由上述截断替代。

## 6. 定理 D：第一段最陡步保留同一个次梯度

设 d 是精确 unit-cube 最陡方向，`G_y(d)=Δ`。令 s 是任一满足 `||s||₁=Δ` 的次梯度。由配对下界和方向导数上界，

\[
 -\Delta\le s\cdot d\le\Phi'(y;d)=-\Delta,
\]

故 `s·d=−Δ`。

现在沿 d 只走到第一段仿射区间内，包括第一个 inactive option 成为新 tie 的端点，即

\[
 \Phi(y+td)=\Phi(y)-t\Delta\quad(0\le t\le t_0).
\]

同一个支持平面在新点 z=y+td 继续取等：`Φ(z)=Φ(y)+s·(z−y)`。对任意 x，原支持不等式改写成

\[
 \Phi(x)\ge\Phi(z)+s\cdot(x-z).
\]

因此 s 仍是 z 处次梯度，从而

\[
 \boxed{\Delta(z)\le\Delta(y).}
\]

这是**所有**最小范数次梯度都保留，而非只存在一个新的较小次梯度。第一段的步长可以按每个 inactive utility 与当前最小 payoff 活跃斜率的交点精确确定；Stage 6 已给该构造。

### 6.1 残差平台上的共同支持面

若连续若干个“第一段最陡步”的端点残差都等于 δ，那么阶段起点的任何最小范数次梯度 s₀ 会一直保留。归纳应用上面的证明可得，整段平台都在同一个全局支持面上：

\[
 \Phi(z)=\Phi(y_0)+s_0\cdot(z-y_0).
\]

若固定一个实现 s₀ 的初始 active allocation `a_es`，每个选项的 slack 在新点非负，且

\[
 \sum_{e,s}a_{es}\bigl(U_e(z)-(b_{es}-q_{es}\cdot z)\bigr)=0.
\]

因此每个 `a_es>0` 的选项在所有平台端点都仍活跃（outside 同理）。这给出更具体的研究目标：追踪平台内这份 allocation、其支持图和可交换匹配。仍不能由此宣布平台长度多项式，因为未分配正质量的选项可以进入或离开 ties。

即使只有一维，第一段算法也会重复方向。例如 `max(0,1−x)+max(0,2−x)` 从 x=0 出发，依次在 x=1、x=2 停下；两步方向均为 +1，残差为 2→1→0。

## 7. 精确反例：整条射线最小化既可增大 Δ，也可重复唯一最陡方向

考虑

\[
 \Phi(x,y)=3\max(0,1+x,4-y)
 +3\max(0,x,y-1)
 +\max(0,3-x,x).
\]

这是三位专家，每位只有两个 signed slots，加上 outside option。所有 bids 和 weights 均为整数。它属于本节抽象市场类；没有宣称它恰好等于原算法某个隐式 expert pool 的完整组成。

从 `(-1,-2)` 出发，每轮在整个 `[-1,1]^2` 中选取唯一最陡方向，再在正向整条射线上精确最小化。每一条射线的最小点也唯一：

| 当前价格 | Φ | Δ | 唯一最陡 d | 唯一线最小步长 t |
|---|---:|---:|---|---:|
| `(-1,-2)` | 22 | 4 | `(1,1)` | 5/2 |
| `(3/2,1/2)` | 33/2 | 5 | `(-1,1)` | 1 |
| `(1/2,3/2)` | 23/2 | 1 | `(1,1)` | 1/2 |
| `(1,2)` | 11 | 0 | `(0,0)` | — |

### 7.1 方向唯一性的手工核对

在前三个点，令方向为 `(u,v)∈[-1,1]^2`。相应 gain 为

\[
 G_0= u+3v,\quad
 G_1=3v-3u-|u|,\quad
 G_2=u+3v-3\max(u,v).
\]

第一式唯一最大于 `(1,1)`，值 4。第二式唯一最大于 `(-1,1)`，值 5。第三式在 `v≥u` 时为 u，在 `v<u` 时严格小于 u，因此唯一最大值 1 仅在 `(1,1)` 达到。

### 7.2 每条射线的完整斜率表

沿第一条射线 `(-1+t,-2+t)`，Φ 为

\[
 \begin{cases}
 22-4t,&0\le t\le1,\\
 19-t,&1\le t\le5/2,\\
 14+t,&5/2\le t\le3,\\
 7t-4,&t\ge3.
 \end{cases}
\]

故最小点唯一为 `t=5/2`，Φ 从 22 降至 `33/2`，下降 `11/2`；同时 Δ 从 4 增至 5。它越过了第一个 tie `t=1`，所以不违反定理 D。

沿第二条射线 `(3/2−t,1/2+t)`，Φ 为

\[
 \begin{cases}
 33/2-5t,&0\le t\le1,\\
 21/2+t,&1\le t\le7/2,\\
 4t,&t\ge7/2.
 \end{cases}
\]

最小点唯一为 t=1。沿第三条射线 `(1/2+t,3/2+t)`，Φ 为

\[
 \begin{cases}
 23/2-t,&0\le t\le1/2,\\
 17/2+5t,&1/2\le t\le1,\\
 13/2+7t,&t\ge1.
 \end{cases}
\]

最小点唯一为 `t=1/2`。终点的 balanced allocation 可直接给出：第一、第二专家各分 1/2 到 `−x`，其余各 5/2 分别到 `+y`、`−y`；第三专家全部 1 分到 `+x`。各坐标平衡，故 Δ=0 且全局最优。

**反例排除了：** “精确最陡方向＋整条射线精确最小化会使残差单调”以及“唯一最陡方向不会重复”。这不证明算法需要指数步；它只精确指出两条很诱人但错误的进度证明路线。

## 7.3 局部流证书与下一事件，需要不同的输入接口

当前 Δ、cut direction 和最小残差 allocation，只需要当前 active profiles 及其总财富。**下一个 inactive tie 的位置不由这些 profiles 决定。** 最简单的例子是 `max(0,1−x)` 与 `max(0,2−x)` 在 x=0：两者具有完全相同的 active set、wealth、最陡方向和 Δ，但第一个新 tie 分别在步长 1 与 2。

对非活跃选项 q，其当前 utility 缺口记为 `gap=U_e(y)−u_eq(y)>0`，相对追赶速率为 `g_e(d)−q·d`。第一个 tie 需要在所有正追赶速率的非活跃选项中取

\[
 t_0=\min\frac{U_e(y)-u_{eq}(y)}{g_e(d)-q\cdot d}.
\]

因此隐式版本还需一个能够读取**未活跃 bid/slack 数据**的 next-event oracle；整条射线最小化所需的信息更多。原稿的 cell counting engine 也许可以扩展到这一类极值查询，但本轮没有实现或证明它的成本。即使 phase count 将来得到界，也还须计入这个接口，不能拿固定价格 active-profile flow 的成本代替整个更新成本。

## 8. 计算与 Lean 的确切边界

可复算脚本 `market_directions_checks.py` 全程用 Python `Fraction`。本轮检查包括 100 个有限显式随机市场：流缺口=构造 allocation 的一范数=穷举 ternary 的最陡 gain；100 次 signed coarea；1000 对 bisubmodularity；98 次非最优点的第一段残差不增；100 次价盒截断。另独立核对上面的精确反例和一维重复方向例。结果在 `market_directions_checks.json`。这些有限测试不是一般定理的证明。

Lean 文件 `lp_lean/LPCompression/MarketDirections.lean` 形式化的是以下实际接口：

- 剩余财富的一范数预算；
- cut lower bound 与 allocation upper bound 的精确闭合；
- cut direction 给所有其他 allocation 的残差下界；
- 共同最小选项的非负层组合、层 gain 上界、正层存在性；
- 支持平面转移、global gap 界、first-affine-step 残差不增；
- scalar clipping 不增 utility、同盒距离界；
- 平台上正质量选项的零 slack 推论。

没有把 max-flow/min-cut、原稿隐式专家精确计数、signed threshold sorting、whole LP correctness 或全局迭代次数当成已经形式化。图定理和 coarea 的完整证明在本文；Lean 文件的 cut、support、layer 等假设全部显式列出。

## 9. 这一轮对研究方向的改变

局部求价 oracle 已从“找到某个下降方向”推进为“最优下降率＋最小残差＋误差证书”。这揭示了一个相对明确的分工：

1. **固定价格的组合优化**：结构已很强，适合用 signed-port max-flow 和 active group 的精确计数。
2. **一次固定市场的全局求价**：缺少的是第一段更新的强多项式全局进度定理，尤其是残差平台上的匹配/支持面变化，以及隐式专家下 next-tie 提取的可证明实现成本。
3. **原递归外层**：每次查询还会改变财富，记录和 expert 语境也可能改变；前两项的固定 Φ 结论不能直接跨这些更新累加。

一个有实质内容的下一目标是：在平台共同支持面内，能否用某个增广/收缩操作一次消去整批未来 ties，并证明这种操作只发生维数多项式次？在建立这样的不变量之前，应继续保留原稿的全局求价实现作为正确性后备，不把一组局部改善宣布成完整的强多项式市场替代器。
