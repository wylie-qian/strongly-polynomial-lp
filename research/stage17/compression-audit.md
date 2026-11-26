# 在线短代理的独立复核与重建成本

对第十六轮的通用 LP 校准，每个已答子式可以在线写成共分母、分子分母各 $\widetilde O(N^4)$ 位的有理数。每段可从空报价历史开始。任一成功前缀都能延拓到全部子式，失败仍能增加同一个 dissociated 集合。采用以下按输入位长选缩小比例的算法，整个共享恢复过程的**新增重建**在学校整数乘法下至多 $\widetilde O(N^{28})$ 位操作。每次报价的**新增代理换算**至多 $\widetilde O(N^{19})$。原有逐价校准另计 $\widetilde O(N^{23})$。本文记 $\log=\log_2$。[第十六轮的参数、恢复和操作模型](../stage16/complexity.md) · [在线短代理构造](compression.md)

## 新的拒绝是否可以重启

固定本段 $J$，$m=|J|< D=\widetilde O(N^2)$。原稿令 $q=1/\eta$，并用同一套尺度与进位基数生成 $f^0_J$ 和每个成功请求的 $f^0_u$。它们都在 $q^{-1}\mathbb Z$，编码长 $b_0=\widetilde O(N^6)$。若 $v_u$ 到 $v_J$ 的某个有符号子集和的距离至多二，设其系数为 $s\in\{-1,0,1\}^m$。原稿对每一位证明了这个子集和的该位数码通过请求测试，且给定前缀数码后合格数码唯一。故 $u$ 的每一位就是 $J$ 上相应位的 $s$ 线性组合。替换成共同的进位基数时这些数码全部抵消；真实余项的差有界于二，$m+1$ 次取网格点增加至多 $(m+1)\eta$。因此

$$|f^0_u-s\cdot f^0_J|\le 2+(m+1)\eta\le3.$$

预先约简秩 $m$ 的格 $\{(c,c\cdot f^0_J):c\in\mathbb Z^m\}$，每次对目标 $(0,f^0_u)$ 做 Babai 最近平面。可以先把格和目标都乘 $q$。上述 $s$ 对应一根距离至多 $\sqrt{m+9}$ 的格向量。若相邻 Gram–Schmidt 长度的平方最多下降两倍，最近平面返回距离至多 $2^m$ 倍最优值。具体地，在逆序第一次与最近点选不同整数的层 $j$，最优剩余距离至少是第 $j$ 根正交向量长度的一半。最近平面在此层及其下层的误差平方和至多 $\sum_{i\le j}\|b_i^*\|^2/4\le 2^j\|b_j^*\|^2/4$。高层和格张成空间外的误差对两点相同。[原稿的逐位唯一性及其子集和证书](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L204-L249) · [Babai 的最近平面算法](https://doi.org/10.1007/BF02579403)

取 $V=2^{2m+8}(m+1)$。原请求失败或最近平面所得的某个 $|c_i|, |r|$ 超过 $V$ 时，$J\cup\{u\}$ 就是更大的 dissociated 集合，其中 $r=f^0_u-c\cdot f^0_J$。通过时只使用可直接核算的等式 $f^0_u=c\cdot f^0_J+r$ 和 $qr\in\mathbb Z$。算法允许 $c$ 超出 $\{-1,0,1\}^m$。$m=0$ 时取空向量和 $r=f^0_u$。对 $u\in J$ 可直接取相应单位向量及零余项。各次舍入的并列按固定方式处理，所以重复请求有同一答复。

## 所有已答请求是否有同一次延拓

阶段开始时令 $w=(qf^0_J,q)\in\mathbb Z^{m+1}$，选择

$$L=\left\lceil qM\big(1+2(m+1)V\big)\right\rceil,$$

其中 $M=(D+1)A^{D+1}$，第十六轮给出 $\log A=O(\log(2N))$。用下一节算法求 $w'$，对所有 $\|x\|_1\le L$ 的整数向量保持正、负、零三种符号。最后一坐标 $z=w'_{m+1}$ 为正。对每个通过的请求输出 $f'_u=c\cdot w'_{1:m}/z+r$。整个阶段只用这一个 $w'$。

任取当前成功前缀 $S$ 及系数范数至多 $M$ 的整数仿射式 $a_0+\sum a_u X_u$。代入全部已知表达式，得到整数向量

$$x=\left(q\sum a_u c_u,\ q\Big(a_0+\sum a_u r_u\Big)\right),\qquad \|x\|_1\le L.$$

同一向量在 $w,w'$ 上的点积分别为原仿射式作用在 $f^0_S,f'_S$ 上的 $q^2,qz$ 倍。两因子都为正。因此 $f'_S\sim_M f^0_S\sim_M g^0_S$，且 $\|v_S-g^0_S\|_\infty\le\eta$。所有 $f'_u$ 共用分母 $qz$，分子绝对值最多 $q(m+1)V\|w'\|_\infty$。这一推导只用当段 $J$ 和实际请求，不依赖预知未来选价。失败报价中，在最后一个失败请求以前已经返回的每个前缀也满足同一结论。[原稿延拓引理及失效时的重启](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L73-L113)

取 $d=m+1$。下节证明 $w'$ 每坐标的位长是 $O(d^2+d\log(L+1))=\widetilde O(N^4)$。上面的分子和公共分母也仅需 $\widetilde O(N^4)$ 位。延拓的线性系统中，已答数值只出现在一个右端列，顶点未知量的分母为 $qz$ 乘一个绝对值至多 $(A+2)^{D+1}$ 的行列式。替换列的分子按同一列展开，只用到一个含已答数值的因子。于是 $\log R=\widetilde O(N^4)$，可在初始化时一律按 $m<D$ 的上界确定 $R$。[单列右端的 Cramer 界](../stage16/basis-calibration.md)

## 广义门槛压缩与跨多位缩小

Håstad 给出了布尔立方体上线性门槛的多项式时间短权重算法。这里允许所有 $\ell_1$ 范数至多 $L$ 的整数法向量，包括内积为零的约束。以下给出适用于该域的构造和位宽。[Håstad 的原问题、定义与保留子空间的思路](https://www.csc.kth.se/~johanh/effltf26.pdf)

设 $w\in\mathbb Z^d$，$d,L\ge1$。置

$$B=2^{d+3}(d+1)(L+1),\quad R_0=(4d(B+1))^{d+2},\quad H_0=(R_0+1)(32dLB)^d.$$

$w=0$ 时直接返回。令 $h=\lceil\log H_0\rceil+3$。每轮计算 $k=\lceil\log\|w\|_2\rceil$ 和 $t=k-h$，可用整数平方的比较完成。如果 $t\le8(d+1)$ 则返回，此时每个坐标的编码长满足上述界。其余情况取 $s=\lfloor t/[2(d+1)]\rfloor$, $S_0=2^s$，并执行以下步骤。

1. 令 $W=0$。每次以 $H=\lceil1+R_0+\|P_Ww\|_1\rceil$ 和 $T=4S_0LH$ 构造格 $\{(u,u\cdot w/T):u\in\mathbb Z^d\}$。在约简基中找 Gram–Schmidt 长度至多 $2L$ 的最后一项，取到该项为止的整个前缀。没有合格项时取空前缀。任意长度至多 $2L$ 的格向量都在这个前缀的实张成空间，否则它的最后一个非零整数系数产生的正交分量已超过 $2L$。由约简条件 $\|b_j^*\|^2\ge\|b_{j-1}^*\|^2/2$ 和 $|\mu_{ij}|<1$，前缀里的每行长度均至多 $B$。算法在整数基 $(TI,w)$ 上执行，长度判据也乘 $T$。
2. 若前缀有一行的前 $d$ 坐标 $u$ 不在 $W$ 中，将其加入 $W$ 后重做步骤 1。令 $\gamma=\operatorname{dist}(u,W)>0$，则 $\gamma\le B$ 且 $|w\cdot u|\le BT$。新增的投影分量有欧氏长度至多 $(BT+B\|P_Ww\|_2)/\gamma$。从而 $H_{\rm new}\le (32dS_0 LB/\gamma)H$。每个已经选出的整数行前缀 $U$ 均线性无关，所经历的 $\gamma$ 的乘积为 $\sqrt{\det(UU^\mathsf{T})}\ge1$。至多增加 $d$ 次，故所有 $H\le H_0 S_0^d$。
3. 若前缀投影皆在 $W$ 中就停止加行。对 $x\in\mathbb Z^d$，$\|x\|_1\le L$ 且 $|x\cdot w|\le T$ 会给出长度至多 $\sqrt{L^2+1}\le2L$ 的格向量，所以 $x\in W$。因此每个 $W$ 外的被查询整数向量都满足 $|x\cdot w|>T$。
4. 在 $W^\perp$ 中找整数 $y$ 与 $(1-1/S_0)P_{W^\perp}w$ 的欧氏距离至多 $R_0$。具体做法是从 $r$ 个独立整数行中选一个非奇异 $r$ 列枢轴子矩阵，行列式为 $\Delta$。每个非枢轴列给一根核向量，将该自由坐标置为 $\Delta$，枢轴坐标由负伴随矩阵乘该列得到。所得 $d-r$ 根向量独立，由 Hadamard 不等式，各自长度至多 $\sqrt d(dB)^{d+1}$。把目标在这组基底上的系数分别舍入到最近整数，总误差至多这些长度和的一半，小于 $R_0$。$r=0,d$ 时分别使用标准基和空基。
5. 以 $w_{\rm new}=w-y$ 开始下一轮。$W$ 内的点积完全相等。对 $W$ 外的 $\|x\|_1\le L$，有 $|x\cdot(w_{\rm new}-w/S_0)|\le L(\|P_Ww\|_2+R_0)<T/S_0$，故符号不变。又因 $(d+1)s\le k-h$，有 $H_0S_0^d\le2^{k-s-3}$，所以 $\|w_{\rm new}\|_2\le 2^{k-s}+H_0 S_0^d<2^{k-s+1}$。本轮 $t>8(d+1)$ 给出 $s-1\ge t/(4(d+1))$。下一轮的超额位数至多 $(1-1/(4(d+1)))t$。

若起始权重坐标至多 $b_0$ 位，以上过程至多做 $O(d\log(2+b_0+\log d))$ 次外轮，每轮至多 $d+1$ 次格约简。更具体地，令初始超额为 $t_0>0$，在停止以后把它记为零，至多 $4(d+1)(1+\lfloor\log t_0\rfloor)$ 次外轮即可。全过程只计算短整数的有理投影、整数位长及大小比较。取理想正交目标的核坐标时，其自由坐标除以 $\Delta$ 即给出展开系数。[Lean 对跨步位界、停止轮数和重建乘账的证明](../../lean/LPBounds/RebuildBudget.lean)

## 每次报价的位工作

固定 $J$ 后一次性预计算整数格基 $q(e_i,f^0_{J_i})$ 的约简行 $b_i$，及其 Gram–Schmidt 表。令 $\Delta_j$ 为前 $j$ 根约简行的 Gram 行列式。整数幺模换基保持整体积，给出秩一公式

$$\Delta_m=q^{2m}\left(1+\sum_i(f^0_{J_i})^2\right).$$

每个非零格向量长度至少为 $q$，特别是 $\|b_1\|\ge q$，故 $\|b_j^*\|\ge q2^{-(j-1)/2}$。逐个除去最后的 Gram–Schmidt 平方长度可得 $1\le \Delta_j\le \Delta_m 2^{m^2}$。于是所有 $\Delta_j$ 仅有 $O(b_0+m\log(2q)+m^2)=:\beta=\widetilde O(N^6)$ 位。每个约简行的坐标也有 $O(\beta)$ 位，因为 $\|b_j^*\|^2=\Delta_j/\Delta_{j-1}$ 且 $|\mu_{ij}|<1$。

对任意整数向量 $v$，投影系数 $\langle v,b_j^*\rangle/\|b_j^*\|^2$ 是 $v$ 在前 $j$ 行张成空间的正交投影中、第 $j$ 根原基行的系数。由 Gram 系统的 Cramer 公式，它的分母整除 $\Delta_j$。因此 $\nu_j=\langle e_{m+1},b_j^*\rangle/\|b_j^*\|^2$ 与所有 $\mu_{ij}$（$i>j$）可共用此分母。$|\nu_j|\le 2^{m/2}/q$。

收到 $t_u=qf^0_u$ 后，在第 $j$ 层计算 $n_j=\operatorname{round}(t_u\nu_j-\sum_{i>j}n_i\mu_{ij})$。由 $|\mu_{ij}|<1$ 得 $|n_j|\le (1+2^{m/2}|t_u|)2^m$。每层用同一整数分母累加，然后只舍入一次。解出 $c$ 和 $r$ 后再按既定公式输出，所有中间整数均有 $O(\beta)$ 位。按列顺序存放三角表，存储及每次通读的成本也包括在内。每次请求 $O(m^2)$ 个学校乘加、除法，合计 $\widetilde O(N^{16})$ 位操作。一次报价的 $\widetilde O(N^3)$ 个子式请求合计 $\widetilde O(N^{19})$，覆盖新触发重启的最后一个请求。

## 整个重建与定价账本

整数约简输入的行范数位长 $b=\widetilde O(N^6)$。事实上 $\log T\le k+\log L+O(1)$，其余数据直接来自内部代理。采用 Nguyen–Stehlé 定理 2 的 $L^2$，取固定 $\delta=0.9$, $\eta_{\rm LLL}=0.51$。其输出满足上文全部约简条件，因为 $\delta-\eta_{\rm LLL}^2>1/2$。设秩为 $d$、环境维数 $n=d+1$，位成本为 $O(d^2n(d+b)b\,\mathcal M(d))$。学校乘法给每格 $\widetilde O(N^{22})$。按多带位机准线性整数乘法计则为 $\widetilde O(N^{20})$。[格约简的定理 2（第 887 页）](https://perso.ens-lyon.fr/damien.stehle/downloads/fpLLL_journal.pdf#page=14) · [Harvey–van der Hoeven 的整数乘法](https://annals.math.princeton.edu/2021/193-2/p04)

判断前缀的 Gram 行列式、找枢轴和计算 $P_Ww$，可用整系数无分数消元。对 $d$ 维矩阵和成批右端，总共 $O(d^3)$ 次运算。原始整数基 $(Te_i,w_i)$ 的 $d$ 个独立向量行长至多 $2^{b+1}$。对约简基的前 $j-1$ 行，总能从原始基中选一根不在其张成空间内的向量。它最后一个非零格系数的下标 $i\ge j$，故其长度至少为 $\|b_i^*\|\ge2^{-(d-j)/2}\|b_j^*\|$。再用 $|\mu|<1$ 得约简行的编码长 $O(b+d+\log d)$。由 Hadamard 不等式，Gram 行列式及中间子式位宽为 $O(d(b+d+\log d))$，消元的学校位成本至多 $\widetilde O(N^{22})$。求核中所有整数向量可在同一次消元中处理全部非枢轴列。预计算最近平面的共分母表也可在增广 Gram 矩阵的同一次无分数消元中完成。

每次重建至多 $O(d^2\log(2+b_0+\log d))$ 个上述费用单位。共享母矩阵时至多 $O(D)$ 次重建，三者相乘分别给 $\widetilde O(N^{28})$（学校乘法）和 $\widetilde O(N^{26})$（快速乘法）。沿用上轮共享恢复及校准条件，设 $W$ 为一次报价的选择和历史维护成本，总代价条件式成为

$$\widetilde O\!\left(N^3\log R\,(W+N^{23})+N^{28}\right)=\widetilde O\!\left(N^7 W+N^{30}\right).$$

这个式子给直接选价的研究目标保留了独立的 $W$。通用 LP 上已证的具体总次数需要回到现有可执行的递归选价及其成本模型核算。
