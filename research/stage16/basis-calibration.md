# 通用 LP 的基本行基与对数精度校准

LP 标签所需的校准精度可以取 $P=O(\log(2N))$。构造返回一个在指定枢轴列上恰为单位阵的短行基近似。归一化向量的展开系数就是这几个枢轴坐标，绝对值至多一。一次报价需要 $O(N^3\log(2N))$ 次子式代理请求。这个结论使用原文在线压缩器以及共同提升的保证，对 LP 矩阵不加结构假设。原文还以固定行序处理二次规划，本轮结果只用于 LP。[原文 LP 标签和证书](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L81-L158) · [共同提升与归一误差](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/calibration.tex#L142-L225)

## 从原消元开始

设 $B_0$ 在 $2N$ 个槽上有 $r$ 个线性无关行。用于 LP 的 $W=C\times C^\perp$ 有 $r=N$。以下估计统一允许 $1\le r\le 2N$。取

$$
  \epsilon=1/(1000N),\qquad
  P=\lceil\log_2(4\cdot10^6 N^3)\rceil,\qquad
  E=P+8,\quad e=2^{-E}.
$$

对一次报价 $p$，先执行原稿逐行选择代理最大槽的消元，保留由此得到的列基 $T_0$。在任何尚未重启的成功请求前缀上，取原文所保证的一次全子式延拓 $f$ 及本价的一次真实缩放 $D$。原稿证明 $B_0 D$ 有等价行基 $A_*$，其元素绝对值至多二，在 $T_0$ 上呈单位对角的三角形态（枢轴可取符号，行列式绝对值为一）。所以任一列基 $U$ 满足

$$
 \frac{|\det (B_0D)_U|}{|\det (B_0D)_{T_0}|}
 =\frac{|\det(A_*)_U|}{|\det(A_*)_{T_0}|}
 \le (2\sqrt r)^r.
$$

最后一步是 Hadamard 不等式。仅做原始三角消元时，各展开系数已由原稿界为 $3^{r-1}$，把原标签盒的 $H$ 取为 $2^{4(N+1)}$ 即足以把原 $P=10000N^2$ 减到 $400(N+1)$。下面的换列消去剩余的线性精度需求。[原稿的逐行残差界](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/calibration.tex#L226-L246)

## 一次只换入所在行的最大槽

对当前列基 $T$ 的每个槽 $i$，取 $r-1$ 个固定列 $T\setminus\{i\}$，读取相应的完整余因子行。每个非零选项 $s$ 的代理分数是

$$
 F_s=f_{u(s)}-h_s p_{k(s)},\qquad
 u(s)=([r],(T\setminus\{i\})\cup\{s\}),
$$

其中 $s=(k(s),h_s)$。选一个最大者 $j$。若 $F_j-F_i>1$，就将 $i$ 换为 $j$ 并重新扫描。若每个 $i$ 均通过检查，停止。零子式没有选项，$i$ 本身始终是非零选项。这里需要选全行最大槽，因为原始共同提升只保证相对于行顶的归一量。

以 $j$ 为该行的代理行顶，记 $w_s=F_s-F_j\le0$，真实幅值相对 $j$ 为 $A_s=|(cD)_s|/|(cD)_j|$。原共同提升给出

$$
  |\log_2 A_s-w_s|\le3e \quad (w_s\ge-E),\qquad
  \log_2 A_s\le-E+2e \quad (w_s<-E).
$$

换列时 $w_i<-1$，故换列使真实绝对行列式至少乘 $2^{1-3e}>1$。结合初始体积上界，成功换列次数至多

$$
    \frac{r\log_2(2\sqrt r)}{1-3e}.
$$

该证明也覆盖以重启结束的报价。对任意已成功完成的换列前缀，固定适用于此前所有代理的一次延拓和缩放，初始基与该前缀各步的倍率可以在同一缩放中相乘。后续一次失败扫描额外收费一遍。每遍检查 $O(N^2)$ 个代理，共计 $O(N^3\log(2N))$ 次请求。额外请求仍是原输入矩阵的子式。在共享压缩的实现中，它们也必须经过同一母矩阵接口。

## 写出短基本行与标签

终态每一行都有 $w_i\ge-1$。用现有的幂近似把 $2^{w_s}$ 写成非负短有理数 $b_s$，在截断线以下写零，令误差至多 $e$。行顶直接写一。原稿给出 $|A_s-2^{w_s}|\le8e$，故 $|A_s-b_s|\le9e$。同时 $A_i\ge1/2-8e\ge3/8$、$b_i\ge1/2-e\ge31/64$，且 $A_s/A_i\le (1+8e)/(1/2-8e)\le3$（这里 $e\le1/64$）。于是

$$
 \left|\frac{b_s}{b_i}-\frac{A_s}{A_i}\right|
 \le \frac{|b_s-A_s|+(A_s/A_i)|A_i-b_i|}{b_i}
 <75e<2^{-P}.
$$

按精确有符号余因子之比恢复符号，在基列直接写单位阵。得到的短矩阵 $B$ 逐项逼近 $B_*=[(B_0D)_T]^{-1}B_0D$，误差至多 $2^{-P}$。余因子符号使用固定列序下替换 $i$ 的有序行列式。代理只用绝对值。写 $b_s/b_i$ 的编码长仍是 $O(P)$ 位，例如分子近似可统一取 $e$ 的整数倍。若标签 LP 喜用公共二进制分母，可再舍入至 $2^{-(P+2)}$ 网格，误差 $75e+2^{-(P+2)}<2^{-P}$。

标签测试用

$$
   \mathcal B=\{y=\xi B:\|\xi\|_\infty\le1,\ -\epsilon\le y_s\le2\}.
$$

令 $\delta=2N2^{-P}\le1/(2\cdot10^6N^2)$。对每个候选 $y$，同系数的 $y_*=\xi B_*$ 距它至多 $\delta$。由 $Q(y_*)=\sum_i(y_*)_{i+}(y_*)_{i-}=0$ 和 $|y_s|\le2$，有 $Q(y)\le N(4\delta+\delta^2)\le 5N\delta$。若一对正负槽都能分别达到 $1/4$，两见证的中点在两槽各至少 $1/10$，故 $Q\ge1/100-2N\epsilon=0.008>5N\delta$，矛盾。另一方面，每个归一化非负真实电路在每个代理需求最大槽的坐标至少 $1/3$。它在基本行中的系数为其在 $T$ 的各坐标，属于 $[0,1]$。对应近似向量落在盒内，且该坐标超过 $1/4$。由此，原正槽可行性测试返回每个真实需求最大槽的正确侧别，包括并列和最大剩余为负的情形。[固定稿对所有并列最大槽的可见性](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/calibration.tex#L248-L267)

## 半径与四槽账本

原稿通用投影取 $2^K\ge(N+1)((E+5)2^E)^{N+1}$。对 LP 的共同提升，清除网格分母并令未知量 $x_i=2^E\widehat p_i$，每条约束只含两个系数为 $\pm1$ 的价格项，允许同一坐标重复。提升到 $2N$ 个有向图顶点后，判定可行性的简单环至多 $2N$ 条边，总参数系数范数至多 $2N(E+5)2^E$。取 $K=\lceil\log_2(2N(E+5)2^E)\rceil=O(\log(2N))$ 即可。公共平移的常数项也计入范数。图投影的全部约束为弱不等式，截断分支由已知报价选择。[归档的共同提升定理](../../assets/stage7/lean/LPCompression/CommonLift.lean#L91-L108)

写 $d=O(N)$ 为双槽矩阵的列数，$D_0=\widetilde O(N^2)$ 为压缩中的 dissociation 阈值。原稿取 $(d+1)^6$ 作简易阈值，其计数证明已将独立规模界为 $(7d^2+8)\log_2(d+1)$。先排除有 $(d+1)^6$ 个元素的集合，再把该上界代入任意可出现规模的两次对数不等式。取后一上界的整数上取整加一，并据此选 $\eta^{-1}\ge4D_0 2^K$，同一反证只需排除一个大小恰为 $D_0\le(d+1)^6$ 的子集。其真对数间距仍大于一。[原稿的计数证明](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L17-L69) · [阈值的本地代数证明](../../assets/stage7/lean/LPCompression/Compression.lean#L19-L47)

为清楚区分未见子式与已回答子式，按原压缩公式重算。下表的对数均取上界，省略固定对数因子。

| 量 | 原因 | 本轮上界 |
|---|---|---:|
| $\log A_c$ | $A_c=2^K(D_0+4)/\eta$ | $O(\log(2N))$ |
| $\log M$ | $M=(D_0+1)A_c^{D_0+1}$ | $\widetilde O(N^2)$ |
| $\log C$ | $m<D_0,\ \varepsilon_c^{-1}=100(m+1)M,\ C=2^{m(m+1)}(2/\varepsilon_c)^{m+1}$ | $\widetilde O(N^4)$ |
| $\log U$ | 最多 $m$ 个数位，基数 $10M(mH_c+3)$，$H_c=100MC$，公共网格 $\eta$ | $\widetilde O(N^6)$ |

已答值公共分母与绝对分子都可取小于 $U$。原稿在延拓未见值时将 $U$ 粗略地提升到 $D_0+1$ 次方。在此应用可把 $U$ 的位长只计一次到每个行列式。将已答参数写为 $f_S=n/q$，$q,\|n\|_\infty\le U$。延拓系统的每行是 $a\cdot x\le b(f_S)$（或严格不等式），其中 $a$ 是整数、范数至多 $A_c$，且 $|q b(f_S)|\le A_c U$。为严格约束增加一列公共松弛量，约束 $0\le\delta\le1$，再进入一个包含严格可行点的闭正交象限。该有尖多面体有一个最大化公共松弛量的顶点，若有严格约束，其最优松弛为正。至多 $k\le D_0+1$ 个顶点未知量共用一个分母 $q|\det L|$，其中系数阵 $L$ 的每行范数至多 $A_c+2$。在每个替换分子行列式中，仅一列含 $q b(f_S)$。按这一列展开，绝对值至多 $k A_c U(A_c+2)^{k-1}$。其余列都与 $U$ 无关。未见代理再施加原稿的网格仿射映射，至多额外乘 $\eta^{-1}(D_0+3)$。所得公共分母是 $q$ 的倍数，兼容已答值。因此

$$
  \log_2 F=O\bigl(\log U + D_0\log(A_c+2)+\log(1/\eta)+\log(D_0+2)\bigr)
           =\widetilde O(N^6).
$$

可在初始化时直接返回由上述不等式构成的统一整数 $F$，再取 $R=4F$。若共享母子式，引入的至多四项带符号和及精度位常数平移不改变这些次数。[原稿延拓系统与已答代理构造](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L76-L125) · [尺度与进制](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L224-L304) · [共享子式代换](../../assets/stage7/lean/LPCompression/SharedCompression.lean)

这从明示的构造恢复了旧账本所用的 `b=6` 半径。现有尺度公式自身含 $\log C\ge m(m+1)$，已答值上界按最多 $m$ 层分配位数。即使把报价精度再变小，照此公式仍须预算 $\widetilde O(D_0^3)$。实际代理可以短得多。要改低四槽主导项需要更短、可在线维护的统一表示，或直接改动定价工作。本轮降低精度本身没有给出四槽总次数的下降。[旧账本与新接口的换算](complexity.md)
