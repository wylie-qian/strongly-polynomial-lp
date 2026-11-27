# 用确定性短模解码母子式

通用 LP 的正常校准以及失败后重建前的校准均可取 $\widetilde O(N^8)$。在每个时期预处理一个 $\widetilde O(N^4)$ 位的整数模数。同一模数同时覆盖此时期任意自适应请求。每个旧网格目标用 $\widetilde O(N^6)$ 步产生短证书并即时验算真残差。结合第 26 阶段的精确标量换基，每价只需三角起步的 $O(N^2)$ 份母子式请求。同期的尺度和短权重重建仍以 $\widetilde O(N^{81/4})$ 计，所有重建合计 $\widetilde O(N^{89/4})$。原始 LP 系数沿用固定稿的精确标量计费，其余整数按位计费。[旧网格目标的生成](../stage25/calibration.md#先以准线性时间生成旧网格目标) · [只在三角起步请求母子式](../stage26/basis.md#计费跨价复用与排程) · [原数标量和有理高度模型](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L227-L259)

固定一个学习集 $J$，记 $m=|J|=\widetilde O(N^2)$、$n=m+1$、$q=1/\eta$。第 25 阶段产生旧学习权重 $w=qf_J^0\in\mathbb Z^m$ 和旧请求目标 $t=qf_u^0\in\mathbb Z$。每个条目至多 $\widetilde O(N^6)$ 位，且当原代理 $v_u$ 距一个已学有符号子集和至多二时，旧目标生成成功，并有 $s\in\{-1,0,1\}^m$ 满足 $|t-w\cdot s|\le3q$。大对数路径使用下文的放大剥离参数，仍有同样的保证。设

$$
 W=2^{2n+12}(n+1)(q+1),\qquad L=2nW,\qquad a=(w,1).
$$

所求证书是一对整数 $(c,d)$，满足 $t=w\cdot c+d$，$|c_i|,|d|\le W$。这里 $d$ 是网格分子，返回的残差为 $d/q$。[有符号子集和的旧目标](../stage17/compression-audit.md#新的拒绝是否可以重启) · [全小分支的就地网格化](../stage25/calibration.md#先以准线性时间生成旧网格目标)

## 逐次增添素因子并保留短关系

对整行 $a\in\mathbb Z^n$ 和整数 $L\ge1$，构造一个正整数 $P$，使得

$$
 a\cdot x\equiv0\pmod P,\qquad x\in\mathbb Z^n,\quad\|x\|_2\le L
 \quad\Longrightarrow\quad a\cdot x=0. \tag{1}
$$

记 $K_P=\{x\in\mathbb Z^n:P\mid a\cdot x\}$。状态保存 $P$、一个实子空间 $S$ 及 $\Lambda=K_P\cap S$ 的整数基。维持 $K_P$ 中长度至多 $L$ 的向量都在 $S$ 内。初始取 $P=1$、$S=\mathbb R^n$、$\Lambda=\mathbb Z^n$。每轮执行以下操作。

1. 在原欧氏度量下约简 $\Lambda$，令 $b_i$ 为约简基，$h_i$ 为对应 Gram–Schmidt 长度。取最后一个满足 $h_i\le L$ 的索引 $k$，若没有则取 $k=0$。将 $S$ 缩为前 $k$ 根的实张成并保留这段基。任一格向量的最后一个非零整数系数若出现在第 $i$ 根，其在第 $i$ 个正交方向的幅值至少 $h_i$。所以一步舍弃仍保留所有长度至多 $L$ 的向量。该前缀整数生成 $\Lambda\cap S$，因为在该实张成空间内，后缀坐标已全为零。
2. 对前缀基计算整数 $g_i=(a\cdot b_i)/P$。若全为零，输出 $P$。否则取首个非零 $g_s$，在按数值排序的素数池中取首个满足 $p\nmid g_s$ 的素数 $p$。更新 $P\leftarrow Pp$，并以 $p b_s$ 和各 $b_i-(g_i g_s^{-1}\bmod p)b_s$（$i\ne s$）作为新基，其中模代表取 $[0,p-1]$。这份基整数生成原 $\Lambda$ 中满足 $\sum_i g_i z_i\equiv0\pmod p$ 的整数组合，因此得到新 $K_P\cap S$。指标恰好是 $p$。同一素数可以再次使用，因为检验的是当前商 $g_s$。

状态更新只从 $K_P$ 删去向量，所以第 1 步的不变量传到下一轮。结束时所有保留下来的基向量均被 $a$ 消去，由此得到 (1)。[约简基的长度界和连续正交长度，定理 1](https://perso.ens-lyon.fr/gilles.villard/BIBLIOGRAPHIE/PDF/stoc2011.pdf#page=2)

### 模数位宽与迭代次数

用第 22 阶段的约简参数，可取 $h_i\le\alpha h_{i+1}$、$\|b_i\|_2\le\alpha^i h_i$，以及 $h_i\le\alpha^{n-i}\lambda_i$，其中 $\lambda_i$ 是第 $i$ 个逐次极小值，$\alpha<\sqrt2$。矩形基用下节的方阵补全获得相同上界。任何保留的基列都满足 $\|b_i\|_2\le 2^n L$，由 $h_i\le \alpha^{k-i}h_k$ 得到。加入素数 $p$ 后的新格包含旧格的 $p$ 倍。因此下一轮约简的任一正交长度至多 $p\,2^{2n}L$，因为旧前缀的全部基列各自乘 $p$ 仍然线性无关。首轮的上界也成立，因为初始格的逐次极小值都是一。

设 $p_{\max}$ 为素数池最大值，$U=p_{\max}2^{2n}L$。加一个素因子时，当前格的余体积乘以 $p$。截断时，余体积除以全部被舍正交长度的积。故每次截断后都有恒等式

$$
 P=\det(\Lambda)\prod_{\text{此前各轮舍弃的 }h}h,
$$

其中 $\det(\Lambda)$ 取格在其实张成内的余体积，零秩时取一。舍弃的正交长度总数与当前秩相加恰等于 $n$。每个舍弃长度和当前余体积的各个正交因子均不超过 $U$。所以整个过程任意前缀都满足 $P\le U^n$。每次加素因子使 $P$ 至少翻倍，因而操作在 $O(n(\log(2L)+n+\log p_{\max}))$ 次内结束。[约简的固定参数](../stage22/rebuild.md#保持原代理使用的矩形图格)

令 $\beta=\max_i\lceil\log_2(2+|a_i|)\rceil$。保留前缀有 $|g_i|\le n\,2^\beta 2^n L$。所以前 $B_0=\beta+\lceil\log_2(2nL)\rceil+n+2$ 个素数中必有一个不除非零 $g_i$。这些素数的最大值为 $O(B_0\log(2B_0))$。具体地，$\binom{2h}{h}\ge 4^h/(2h+1)$，每个素数 $p$ 在该系数中的指数至多 $\lfloor\log_p(2h)\rfloor$。于是 $\pi(2h)\log_2(2h)\ge2h-\log_2(2h+1)$。倍增筛的总位成本为 $\widetilde O(B_0)$。此处 $\beta=\widetilde O(N^6)$、$\log(2L)=\widetilde O(N^2)$，给出 $\log(2P)=\widetilde O(N^4)$ 与 $\widetilde O(N^4)$ 轮。

### 矩形格约简和同步预处理成本

设一轮的输入有 $k$ 根独立整数基列 $v_i\in\mathbb Z^n$，每根范数至多 $C_0\ge1$。任选 $k$ 个坐标，使这些列在该坐标子阵可逆。把其余坐标的标准向量各乘整数 $C_1>2^n C_0^{k+1}$，补成一个 $n$ 维方阵。任一整数向量 $z$ 位于原张成外时，$[v_1\ \cdots\ v_k\ z]$ 的非零整数子式给出其平行多面体体积至少一。因此 $\operatorname{dist}(z,S)\ge C_0^{-k}$。任一增广格点位于原张成外，必含非零补列组合，距原张成超过 $2^n C_0$。增广格的前 $k$ 个逐次极小值至多 $C_0$，故约简输出的前 $k$ 根基列的范数至多 $\alpha^n C_0<2^n C_0$，均位于原张成。它们整数生成原格，因为尾列商坐标全为零。取其前缀即可恢复所求秩 $k$ 格。秩零直接结束。

在素数更新后可取 $C_0=1+n p_{\max}2^n L$。用无分数消元选坐标子阵，补全输入位宽为 $O(n(\log(2L)+n+\log p_{\max}))=\widetilde O(N^4)$。采用 Novocin–Stehlé–Villard 的方阵约简，$\omega=3$、$\varepsilon=1/8$ 时每轮为 $\widetilde O(N^{57/4})$ 位操作。它的起始中心 Hermite 正规形可由 Storjohann–Labahn 的确定性整数算法取得。精确正交长度比较用 Gram 前缀行列式，由无分数消元在 $\widetilde O(N^{10})$ 位内得到。这里从恢复的原格基算 Gram 表，各基列的长度至多 $2^n C_0$，所以其 Gram 子式位长为 $\widetilde O(N^4)$。即使逐个试除全部 $\widetilde O(N^6)$ 个素数，每轮求真实点积、商和素数的合计不超过 $\widetilde O(N^{12})$，显式基更新也在其内。于是构造一个认证模数耗 $\widetilde O(N^{73/4})$，低于已有重建的 $\widetilde O(N^{81/4})$。[NSV 方阵约简及定理 7](https://perso.ens-lyon.fr/gilles.villard/BIBLIOGRAPHIE/PDF/stoc2011.pdf#page=9) · [确定性 HNF 定理 5](https://cs.uwaterloo.ca/~glabahn/Papers/arne2.pdf#page=8) · [精确 Gram 表与重建费用](../stage22/rebuild.md#一次及全程的费用)

## 在短模中解近点

计算 $\widetilde a=a\bmod P$，取 $\sigma=2W+1$，一次约简满秩整数格

$$
 \mathcal D=\{(x,\sigma(\widetilde a\cdot x+Pz)):x\in\mathbb Z^n,\ z\in\mathbb Z\}.
$$

自然基列为 $(e_i,\sigma\widetilde a_i)$ 和 $(0,\sigma P)$，行列式绝对值为 $\sigma P$。取约简基列矩阵 $A$，再按第 22 阶段的整数列消元作精确大小约简。这样 $|\mu_{ij}|\le1/2$ 且 $h_i^2\le 2h_{i+1}^2$。固定 $\kappa=A^{-1}e_{n+1}$。Cramer 法则给共同分母 $\sigma P$。以单位向量为目标、零格点为参考，按第 24 阶段的逐系数误差包络，有 $|\kappa_i|\le(9/4)^{n+1-i}/h_i$。又 $h_i\ge 2^{-(i-1)/2}$，因为首个整数基列的长度至少一。所以分子和分母均为 $O(\log(2\sigma P)+n)=\widetilde O(N^4)$ 位。预处理这一格、精确大小约简和解一次方程均落在模数预处理预算内。[逐坐标舍入误差](../stage24/calibration.md#舍入距离) · [精确大小约简](../stage22/rebuild.md#恢复精确的大小约简条件)

收到 $t$ 后取目标 $y=\sigma(t\bmod P)e_{n+1}$。独立舍入 $(\sigma(t\bmod P)\kappa_i)_i$，并把所得整数向量的各坐标先取模 $2W+1$。预存 $A$ 的前 $n$ 行模 $2W+1$，用一次矩阵向量积还原前 $n$ 个格点坐标在 $[-W,W]$ 的代表 $x=(c,d)$。还可检查 $\widetilde a\cdot x\equiv t\pmod P$。计算 $t\bmod P$ 的成本为 $\widetilde O(N^6)$。逐项舍入和模检查为 $\widetilde O(n\log(2\sigma P))=\widetilde O(N^6)$。恢复短向量的矩阵向量积为 $\widetilde O(n^2\log(2W))=\widetilde O(N^6)$。

若旧目标有有符号子集和见证 $s$，取 $x_*=(s,t-w\cdot s)$。$\mathcal D$ 中存在末坐标与 $y$ 相同的点，且其距 $y$ 为 $\|x_*\|_2\le\sqrt{m+9q^2}$。第 24 阶段的独立舍入给的是距离至多 $3(9/4)^{n+1}\sqrt{m+9q^2}<W$ 的格点。其末坐标与目标的差为 $\sigma$ 的整数倍，所以为零。其前 $n$ 个坐标均在 $[-W,W]$，中心模恢复取得这个真实向量 $x$。现在 $\widetilde a\cdot(x-x_*)\equiv0\pmod P$，且 $\|x-x_*\|_2\le 2\sqrt n W\le L$。由 (1) 得 $a\cdot x=a\cdot x_*=t$，这保证通过下节的真等式验算。[子集和参考点与舍入规则](../stage24/calibration.md#小模数恢复与实际拒绝)

## 在原标量中即时验算残差

每一份候选都精确检验 $t=w\cdot c+d$。这里的工作是每个目标 $\widetilde O(N^6)$，与读取该目标的成本同阶。

**已学对数全小。** 如果 $\max_i |w_i|\le W$，直接用 $\widetilde O(N^4)$ 位计算短内积和 $d$，读入 $t$ 再比较。否则预存各 $2^{w_i}$，比较

$$
 2^t=2^d\prod_i(2^{w_i})^{c_i}.
$$

每个 $w_i$ 和 $t$ 都是直接从母对数舍入得到的网格分子，故其数值绝对值不超过 $q(|\ell|+\eta)$。在有理输入上这是原输入长度的多项式。第二种计算还由一个 $|w_i|>W$ 担保 $W$ 也具有上述高度界，所以所有 $|c_i|,|d|$ 和这些幂展开后的叶子数有同样保证。每请求生成 $2^t$ 耗 $O(\log(2+|t|))=\widetilde O(N^6)$ 次精确标量操作，其他幂和乘积在 $\widetilde O(m\log(2W))$ 内。[全小分支允许的小对数网格](../stage25/calibration.md#先以准线性时间生成旧网格目标) · [原稿的标量高度证明](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L277-L333)

**已有大对数。** 令 $M$ 为当前共同延拓的仿射型界，取 $M_1=\max(M,100W)$ 及 $R_0=4(m+1)W$。在原剥离中取

$$
 \epsilon^{-1}=100(m+1)M_1 W,\qquad H=100 M_1 R_0 C,\qquad B=10 M_1(mH+3),
$$

其中 $C=2^{m(m+1)}(2/\epsilon)^{m+1}$。仍使用 $mC$ 的数字限幅、$\lambda_j/(10M_1)$ 的逐层容差、$mH+2$ 的末余量限幅、末余量向下网格舍入和进位基数 $B$。这些参数满足原证明所用的全部不等式。有符号子集和仍通过逐层检验与限幅，且其末网格余差绝对值仍至多 $2+(m+1)\eta\le3$。数字、进位底数和每步引入的分母仍各为 $\widetilde O(N^4)$ 位，旧代理与统一阈值仍为 $\widetilde O(N^6)$ 位。[原剥离前缀不等式](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L124-L170) · [原请求的唯一数字、子集和与仿射型](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L203-L265)

记 $z_{ij}$ 和 $b_{uj}$ 分别为学得值和当前请求的第 $j$ 层数字，$a_i^*$ 和 $r_u^*$ 为对应的真末余量，$e_i=\lfloor q a_i^*\rfloor/q$ 和 $e_u=\lfloor q r_u^*\rfloor/q$。验算分两步。

1. 令 $\Delta=v_u-\sum_i c_i v_i$，先精确测 $|\Delta|\le R_0$。若编码等式成立，比较进位表示，首个非零数字的整数倍至少贡献其位权，而每个后续组合数字和末端余项的绝对值都小于 $B/10$。这里最多有 $mC$ 的请求数字、$mW C$ 的已学组合数字，以及 $mH+2+mWH+W/q$ 的末端绝对量。故必须有 $b_{uj}=\sum_i c_i z_{ij}$ 和 $d=q(e_u-\sum_i c_i e_i)$，从而 $|\Delta|\le (|d|+mW+1)/q\le R_0$。反过来，只要 $|\Delta|\le R_0$，将 $c$ 应用于学得的数字前缀，第 $j$ 层余量至多 $R_0+mW\epsilon\lambda_j<\lambda_j/(10M_1)$，因为 $\lambda_j>H/C$。逐层唯一性迫使这些数字逐项等于 $b_{uj}$。这一推理只需整数候选满足容差，原限幅中的已读数字已存在。
2. 通过第一步后，所需编码等式等价于 $\lfloor q(\Delta+\sum_i c_i(a_i^*-e_i))\rfloor=d$。因为真数字相等，括号内就是 $r_u^*-\sum_i c_i e_i$，而 $q\sum_i c_i e_i$ 是整数。

实现时用第 25 阶段已经取得的 $Z_u=2^{qv_u}$ 和已存 $Z_i=2^{qv_i}$，写 $G=Z_u\prod_i Z_i^{-c_i}$。第一项检查比较 $G$ 与 $[2^{-qR_0},2^{qR_0}]$。记 $Q_j$ 为前缀共同分母、$Q$ 为最终分母，沿用预存 $S_j=2^{qQ_j\lambda_j}$。在重建中预存 $U_i=2^{qQ(a_i^*-e_i)}$，具体以 $Z_i^Q\prod_j S_j^{-z_{ij}Q/Q_j}\cdot 2^{-qQe_i}$ 构造。第二项检查为

$$
 2^{Qd}\le G^Q\prod_i U_i^{c_i}<2^{Q(d+1)}.
$$

余差限幅采用闭区间，末网格采用左闭右开区间，覆盖负数和恰在格点的情况。$U_i$ 的预存工作为 $\widetilde O(N^{10})$。在线额外工作是常数个 $\widetilde O(N^6)$ 位指数幂和 $O(m)$ 个 $O(\log(2W))$ 位指数幂。统一小对数阈值 $T$ 在选择全部时期通用参数时包进以上阈值、尺度清分母指数和验算新增指数，仍有 $\log T=\widetilde O(N^6)$。出现一个 $|\ell_i|\ge T$ 的已学对数时，有理输入长度担保 $T$ 的数值在其固定多项式内。大分支每个新原标量都由这些幂与原子式按上述表达式生成，展开的叶子数至多 $\operatorname{poly}(N,T)$。凡使用真对数的 $Z$ 直接取对应绝对行列式的 $q$ 次幂。这样同时维持原稿两种有理高度约定。[逐层共同分母和原数幂表](../stage25/calibration.md#先以准线性时间生成旧网格目标) · [原始有理中间高度](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L233-L259)

## 共同型、重启与逐笔账本

同一时期将固定向量 $(w,q)$ 按第 17 阶段的有界三值保型算法缩短，将测试半径统一取 $qM[1+2(m+1)W]$。以最后一分量归一化得到同一份短权重 $\widehat a$。每次在真等式验算通过后返回 $c\cdot\widehat a+d/q$，学得索引可直接返回对应单位坐标。这样每个已答前缀在同一个 $M$ 型内，使用的仿射型界和真实子空间共同提升沿用既有证明。提高剥离参数保留比较向量距 $v_S$ 的 $\eta$ 误差与 $M$ 型，短权重及需求半径仍为 $\widetilde O(N^4)$ 位。输入超出原剥离接受条件、短格未找出一份有效候选或等式验算失败时，可立即对该索引重启，因为存在二以内的真实有符号子集和时，前述过程必完成并验真。任意历史、失败批及跨时期学习上界均适用。[固定短权重和同型推导](../stage17/compression-audit.md#所有已答请求是否有同一次延拓) · [真电路的共同需求与标签](../stage26/basis.md#在固定精确矩阵上换基)

| 一段工作 | 次数方上界 |
|---|---:|
| 一次短格模数预处理 | $73/4$ |
| 旧网格目标生成、短格投影、真等式验算、短权重内积 | 每目标 $6$ |
| 三角起步，有至多 $O(N^2)$ 个母子式请求 | 每价 $8$ |
| 原矩阵上的换基、短图与全部标签 | 每价 $7$ |
| 同步重建全部费用 | 每次 $81/4$、全程 $89/4$ |

若有 $\mathcal Q$ 次真实报价尝试，校准和重建成本合计 $\widetilde O(\mathcal Q N^8+N^{89/4})$。单次报价的 $\widetilde O(N^{81/4})$ 重建额度已包含新增格计算。每个三角依赖批可逐项独立生成目标、解码和验真。[逐价依赖和重新起步](../stage26/basis.md#计费跨价复用与排程) · [跨时期重建预算](../stage22/rebuild.md#一次及全程的费用)

## 精确复算

运行 `python3 -B research/stage27/decoder.py`。85 组整数权重的模核截断验证覆盖 14,437 个短向量、62 个非零真核向量、补全、余体积恒等式和重复素因子。投影测试核对 4,789 个常规近目标、27 个宽目标，并经真等式排除 15 个假模答复。原数幂分支覆盖正负的全小对数目标，两层剥离样例给出 5,103 次逐层生成、旧编码和真标量验算的对照。程序另在实际三角母接口接入全小分支，重放第 24 阶段留下的 77 次真实市场报价，并执行两次由独立母子式触发的冷重建。通用预处理时间界使用上述确定性方阵格约简定理，复算使用小维参考实现。[复算程序](decoder.py)
