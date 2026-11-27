# 一次失败报价内完成母压缩器重建

取 $N$ 为齐次系统的坐标数。从空历史开始的任一搜索中，导致母集合 $J$ 增大的报价，可以在同一次报价内同步重建校准器。沿用第二十一轮原系数的精确标量计费，显式整数按位计费，**单次完整重建为 $\widetilde O(N^{81/4})$，共享母矩阵的全程重建为 $\widetilde O(N^{89/4})$**。成功或报告失败前的校准各为 $\widetilde O(N^{13})$。因此包括失败报价的整轮能否达到 $N^{23}$，取决于市场的选价、结算及历史索引。以下重建费用独立于市场提案数。[原重建的输入、调用次数和报价预算](../stage21/calibration-audit.md#共享重建与分块市场)

## 保持原代理使用的矩形图格

第十七轮每一步重编码约简整格基 $A$，其列在重排坐标后为 $a_j=(w_j,T e_j)$，其中 $w\in\mathbb Z^d$，$T\ge1$ 是整数。最近平面预处理同样具有这个形式。重编码需要相邻 Gram–Schmidt 平方长度至多下降两倍，还需要所有非对角 Gram–Schmidt 系数的绝对值小于一。Novocin、Stehlé、Villard 的 $\widetilde L^1$ 接收非奇异整方阵，返回其整格的基。用普通矩阵乘法 $\omega=3$，其位复杂度对任意固定 $\varepsilon>0$ 为

$$O(D^{5+\varepsilon}\beta+D^{4+\varepsilon}\beta^{1+\varepsilon}),\qquad
\beta=\max(1,\lceil\log_2\max_i\|b_i^{\rm in}\|\rceil).$$

取归约参数 $(\delta,\eta,\theta)=(9/10,51/100,1/100)$。文献定理 1 给出的常数 $\alpha$ 是多项式 $(\delta-\eta^2)x^2-2\eta\theta x-(1+\theta^2)$ 的正根。在 $x=4/3$ 处代入正数，在零处代入负数，故 $\alpha<4/3<\sqrt2$。设输出的第 $i$ 个 Gram–Schmidt 长度为 $h_i$，第 $i$ 个逐次极小值为 $\lambda_i$。定理 1 给 $h_i\le\alpha h_{i+1}$、$\|b_i\|\le\alpha^i h_i$ 与 $h_i\le\alpha^{D-i}\lambda_i$。这些结论对下列方阵适用。[论文主结果、定义 1 与定理 1，第 404 页](https://perso.ens-lyon.fr/gilles.villard/BIBLIOGRAPHIE/PDF/stoc2011.pdf#page=2)

令 $D=d+1$、$L=1+T+\sum_j|w_j|$、$P=4^D L^2$。把列 $(P,0)$ 放在 $A$ 之前，得到

$$H=\begin{pmatrix} P&w^\top\\0&T I_d\end{pmatrix}.$$

其非对角项满足 $|w_j|<P/2$，已经是论文图 2 规定的中心 Hermite 正规形。可以从该图的第二步开始其确定性递归。设 $V=\operatorname{span}_{\mathbb R} A$，其法向量为 $n=(T,-w)$，$\|n\|<L$。新格的每个点写成 $Au+k(P,0)$，$u\in\mathbb Z^d,k\in\mathbb Z$。凡 $k\ne0$，它到 $V$ 的垂直距离为 $|k|PT/\|n\|>P/L$。另一方面，原图有 $d$ 根独立的长度小于 $L$ 的向量，故 $i\le d$ 时 $\lambda_i\le L$，从而

$$\|b_i\|\le\alpha^D L<(4/3)^D L<P/L.$$

因此前 $d$ 根均在原图格内。它们张成 $V$，而方阵的最后一根基向量位于 $V$ 外。任一原图格点在整个输出基中的最后一个整数系数必为零，故这 $d$ 根生成原图的**全部整格**。该结论保留了提取整数系数和 Babai 舍入的前提。若输入条目的位宽为 $b$，补列后的 $\beta=O(b+d+\log(2d))$。空的最近平面基直接返回空向量。[论文图 2 及其整格保持，405–406 页](https://perso.ens-lyon.fr/gilles.villard/BIBLIOGRAPHIE/PDF/stoc2011.pdf#page=4) · [原两类图格的用途](../stage17/compression-audit.md)

## 恢复精确的大小约简条件

取上述输出前缀，按 $j=1,\ldots,d$，对 $i=j-1,\ldots,1$ 把 $b_j$ 改为 $b_j-\operatorname{round}(\mu_{ji}) b_i$。每步均为整数单位三角换基。前缀张成空间和各正交分量 $b_i^*$ 全部保留，第 $i$ 个系数进入 $[-1/2,1/2]$，已处理的更高层系数保持原值。这样同时得到 $|\mu_{ji}|\le1/2$ 和 $h_{i+1}^2\ge h_i^2/2$。后续步骤沿用第十七轮的前缀、符号和最近平面保证。[短权重构造和每次代理转换](../stage17/compression-audit.md#广义门槛压缩与跨多位缩小)

前缀坐标位宽为 $O(b+d+\log(2d))$。先用无分数消元计算 Gram–Schmidt 表，对第 $i$ 个方向以 Gram 前缀行列式 $\Delta_i$ 作公分母。Gram 子式的 Hadamard 界给各初始分子、分母 $O(d(b+d+\log(2d)))$ 位。处理第 $j$ 列时，如果舍入系数为 $k$，对 $s<i$ 作 $\mu_{js}\gets\mu_{js}-k\mu_{is}$，同一方向的分母相同。第 $i$ 列已经处理，故 $|\mu_{is}|\le1/2$。每一步中尚未处理系数的最大绝对值加一至多翻倍，整列至多 $d$ 次。中途的系数、整数倍及分子只多 $O(d)$ 位。已处理的基列由有界的 $h_i$ 和大小至多 $1/2$ 的系数重构，坐标仍为 $O(b+d+\log(2d))$ 位，因此显式列更新的中间整数也在上述位宽内。包括消元共 $O(d^3)$ 次准线性整数运算，位成本为 $\widetilde O(d^4(b+d))$。[原消元和共分母界](../stage17/compression-audit.md#每次报价的位工作)

## 一次及全程的费用

沿用 $d=\widetilde O(N^2)$、$b=\widetilde O(N^6)$。固定 $\varepsilon=1/8$，方阵定理两项的指数分别为 $2(5+1/8)+6=65/4$ 和 $2(4+1/8)+6(1+1/8)=15$。其后的精确约简、Gram 系统、求核及批量右端消元各在每单位 $\widetilde O(N^{14})$ 内。第十七轮至多有 $O(d\log(2+b+\log d))$ 次跨位缩小，每次至多调用 $d+1$ 个图格，再加一个最近平面预处理。于是重编码全部耗 $\widetilde O(N^{4+65/4})$ 位操作。旧代理的尺度剥离、原输入测试、生成已学母子式代理仍可用第二十一轮的 $\widetilde O(N^{18})$。两部分相加给单次 $\widetilde O(N^{81/4})$。所有母矩阵时期的重建次数共 $\widetilde O(N^2)$，包括初建、每次失败与换母矩阵，总费用 $\widetilde O(N^{89/4})$。选更小的固定 $\varepsilon$，对任意 $\xi>0$ 还可分别写成 $O(N^{20+\xi})$ 和 $O(N^{22+\xi})$。[旧尺度剥离、提取及母子式价格](../stage21/calibration-audit.md) · [跨位缩小的轮数界](../stage17/compression-audit.md#整个重建与定价账本)

一次报价的最后一个母子式可能失败，这一请求算入该报价的 $\widetilde O(N^{13})$ 校准。将失败项加入 $J$ 后立即执行上述重建。重新询问已学 $J$ 形成短权重时直接使用已学代理的单位坐标和零余项。新校准时期从空报价历史开始，下一次新失败要等另一次真实报价。可将已弃市场记录以时期号隔离，下一次创建只写当前所需记录。全程记录数不超过已经计费的总写入数，地址长度为 $O(\log N)$，故重启时无需逐条清除旧财富。这个费用账允许同步执行全部格计算。[母共享、可中断的成功前缀](../stage17/ledger.md#在坐标试删之间共享母矩阵)

返回子报价的坐标中位数可以流式维护。每个未完成的递归节点在每个坐标设两个堆，使左堆元素个数与右堆相等或多一，并保持左堆的最大值不超过右堆的最小值。每次插入一个子报价各需 $O(\log(2+r))$ 次价格比较，收满奇数 $r$ 个孩子后读取左堆堆顶。全维成本至多 $\widetilde O(NB)$，其中 $B=\widetilde O(N^4)$ 是每个报价坐标的位数。原递归在每个子返回后先查询该价格的真实标签、再走向下一探测，两次实际询价之间至多首次下降树深 $O(\log N)$ 层。可将途中开市场、提出价格及回收父反馈的最坏开销按这同一深度倍数计入。[原稿的探测和取中位数](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/prices.tex#L105-L126)

切换试删和最终恢复只涉及常数个宽高 $O(N)$ 的矩阵系统。为选列可在当前可逆主块上试添一列、逐一尝试尚未选的行，非零的扩展子式给出新块。如果全为零，该列属于原来的列张成空间。一次扫描最多 $O(N^2)$ 个子式，右端回代用 Cramer。每个行列式由原稿 Newton 递推在 $O(N^4)$ 原标量操作内完成。直接从母数据计算各时期基、限制基和一维电路，然后归一化并映回原证书，算式嵌套层数固定。即便将全部 $O(N)$ 次试删有关的小规模线性代数一并记在一次过渡中，也只需 $\widetilde O(N^7)$。有理原输入的中间高度沿用原稿的固定层数子式保证。当前指数采用可寻址的混合计费模型，任意长原始有理数的逐位总时间另与输入位数有关。[坐标试删和输出恢复](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L160-L230) · [行列式计算与固定层数](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L272-L321)

运行 `python3 lean/verify.py LPBounds.GraphRebuild22`，Lean 4.34.1 编译成功，内核重放并审计了八个公开定理，只使用 `propext`、`Quot.sound`、`Classical.choice`。形式化包括整数法向量恢复补列系数、NSV 参数界、具体补列间距、短列回到原图格、整个前缀整系数生成和成本乘账。平方格约简的运行时间调用文献主定理，精确大小约简及恢复的位成本由上文逐项推导。[Lean 模块](../../lean/LPBounds/GraphRebuild22.lean)

运行 `python3 -B research/stage22/rebuild.py`，131 个整数图格的方阵补全经小维精确 LLL 都还原了原图格，前缀坐标变换的行列式绝对值逐一等于一。另一个具有大非对角系数的三维例子逐项核对了后处理前后的正交向量。程序同时用有理数核对参数不等式和三个成本指数。样例调用仓库已有的小维精确算法。[精确复算](rebuild.py)
