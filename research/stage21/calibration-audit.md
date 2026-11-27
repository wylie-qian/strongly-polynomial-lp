# 每次真实报价的校准成本

固定母矩阵和当前已学集合 $J$，一次真实报价可在 $\widetilde O(N^{13})$ 步内返回标签或报告校准重启。这里原输入的精确标量运算、比较与访存各计一步，显式短整数按位计费。直接保留原稿逐位调用符号测试的实现给 $\widetilde O(N^{17})$。更低的界来自同时保存各尺度的值，在同一子式请求中顺次更新余量。两种实现共用 $\widetilde O(N^{26})$ 的跨报价重建预算。$N$ 表示齐次系统的维数，在通用 LP 归约中是 $O(m_{\rm LP}+n_{\rm LP})$。以下 $\log$ 均以二为底。

## 原稿的逐位实现

记 $m=|J|<D_0=\widetilde O(N^2)$，$q=1/\eta$ 是 $N$ 的多项式，$p\le m$ 是提取出的正尺度数。原稿的系数满足 $\log M=\widetilde O(N^2)$、$\log C=\widetilde O(N^4)$、$H=100MC$，其中 $C$ 是剥离引理的常数。所有尺度可一次写成

$$
 \lambda_j=Q^{-1}\sum_{i=1}^m c_{ji}v_i,\qquad Q\ge1,\quad c_{ji}\in\mathbb Z .
$$

$Q$ 是至多 $m$ 个不超过 $C$ 的整数之积。用同一 $Q$ 写出的分子、分母、原代理答复 $qf^0_u$ 和小对数阈值 $T$ 的位长均至多 $b_0=\widetilde O(N^6)$。例如第 $j$ 步的未通分分子绝对值至多 $(2C)^j$，补入以后的分母因子仍至多 $(2C)^m$。$T$ 可预先按 $m<D_0$ 的最坏情况选成二次幂，同时盖住 $q,Q,\max |c_{ji}|,mC,10M,q(mH+2)$ 的统一上界。这只增加 $\log T$ 的常数因子。两种实现在这个相同的 $T$ 下比较。[原稿的尺度与统一阈值](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L125-L170) · [第十六轮的参数推导](../stage16/basis-calibration.md)

一次符号测试涉及至多 $m+1$ 个母子式。用原稿的 Newton 恒等式及矩阵幂计算单个子式，需 $O(N^4)$ 次原标量操作。对非零行列式令 $z_0=2^{|\ell|}\ge1$，$\ell=\log|\det|$。逐次平方产生 $2^{2^k}$，第一次大于 $z_0$ 或指数达到 $T$ 即停。小对数情形逆序扫描已生成的幂，以“剩余商是否至少为本幂”为判据，成功就除一次并直接写一位。共 $O(\log T)$ 步得到整数部。余下按原稿的 $O(\log q)$ 项级数及确定的网格舍入处理。大对数保留行列式本身。清分母后的每个整数指数有 $O(b_0)$ 位，扫描一次位串作二进制幂即可。显式位串的乘法和精确商余耗 $\widetilde O(b_0)$ 位操作。[原稿的代理构造](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L277-L335) · [Harvey–van der Hoeven 的整数乘法](https://annals.math.princeton.edu/2021/193-2/p04) · [Brent–Zimmermann 的整数除法，第 1 章](https://maths-people.anu.edu.au/~brent/pub/pub226.html)

在当前请求内保存已选数字的前缀系数向量。试探新数字时只读取这个向量和当前尺度的一行，对每项做常数次显式短乘加，然后评估符号。每次测试耗 $\widetilde O((m+1)(N^4+b_0))=\widetilde O(N^8)$ 步。按行顺序存储整个尺度表时，将当前行和前缀各复制一次到工作带即可，数字搜索中的往返也只经过这两行。每个请求有 $O(p\log(2+mC)+\log(2+q(mH+2)))=\widetilde O(N^6)$ 次测试，故每个请求 $\widetilde O(N^{14})$。一次报价含 $\widetilde O(N^3)$ 个母请求，得到 $\widetilde O(N^{17})$。[原稿的逐位不等式、失败与输出](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L203-L249)

## 直接提取每个请求的数字

固定同一份尺度系数表。一个新请求只须求出依次唯一的整数数字 $b_j$，满足 $|b_j|\le K=mC$ 和

$$
 |r-b_j\lambda_j|\le\lambda_j/(10M),\qquad
 r\longleftarrow r-b_j\lambda_j,\qquad r_{\rm initial}=v_u .
$$

全部数字提取后再测试 $|r|\le E=mH+2$，向下舍入为 $\lfloor qr\rfloor/q$。各尺度严格为正，允许数字区间的长度 $2/(10M)<1$。取余量绝对值并记录符号后，通过的数字只能是 $|r|/\lambda_j$ 的向下或向上取整。该比值可以只用原稿允许的运算处理。对 $J\cup\{u\}$ 分类和求初始代理只作一次。

**全为小对数。** 每个 $d_i=qv_i$ 和 $d_u=qv_u$ 都是已有显式短整数。令 $s_j=\sum_i c_{ji}d_i=qQ\lambda_j>0$，$U=Qd_u=qQr$。用整数商余取 $|U|/s_j$ 的下、上两个候选，保留 $0$ 到 $K$ 之间、满足 $10M\,||U|-k s_j|\le s_j$ 的一个，恢复原符号并更新 $U$。若商大于 $K$ 可直接判失败。最后比较 $|U|\le qQE$，并以 $\lfloor U/Q\rfloor$ 为网格分子。正、负和精确整除都按数学下取整处理。全部整数有 $O(b_0)$ 位，包括 $p$ 层的前缀累加。顺序扫过 $p$ 行至多 $m$ 项的尺度表，成本 $\widetilde O((m+1)^2 b_0)$。

**至少一个大对数。** 这一分支在有理输入上具有 $T\le \operatorname{poly}(L_{\rm in})$，其中 $L_{\rm in}$ 是原有理输入的总编码长度。对精确对数取 $Z_i=|\det_i|^q$，对显式小对数取 $Z_i=2^{d_i}$。负指数用倒数。两式均给 $Z_i=2^{qv_i}>0$。令

$$
 S_j=\prod_i Z_i^{c_{ji}}=2^{qQ\lambda_j}>1,\qquad
 R=Z_u^Q=2^{qQr}.
$$

用正数对表示乘积和商，比较通过交叉相乘完成。对每个尺度取 $A=\max(R,1/R)$。若 $A\ge S_j^K$，取 $k=K$。否则逆序扫描 $S_j,S_j^2,S_j^4,\ldots$ 的已存平方表，剩余值至少为本幂时除以它并写一位，所得 $k$ 即 $\lfloor\log_{S_j}A\rfloor<K$。两种情形都得到 $W=A/S_j^k\ge1$。

- 若 $W^{10M}\le S_j$，幅值 $k$ 通过，更新后的乘积余量为 $W$ 或其倒数，取决于原 $R$ 是否小于一。
- 否则若 $k<K$，有 $W<S_j$。当 $(S_j/W)^{10M}\le S_j$ 时，幅值 $k+1$ 通过，更新后的乘积余量为 $W/S_j$ 或其倒数，沿用同一符号约定。其余情况失败。

$R=1$ 时取正符号，返回数字零。每一级只使用 $O(\log(2+K)+\log(2+10M))$ 次乘法、除法或比较，写出数字的每一位也计费。两项判据取等时均被接纳。因 $S_j>1$，它们分别正是原数字不等式在下、上两个候选处的指数形式。即使真实商超过 $K$，第一个判据仍精确检测边界 $K$，更小的候选距离只会更远。

最后构造 $Y=2^Q$ 并比较 $\max(R,1/R)\le Y^{qE}$。即使 $p=0$ 也进行这次测试。通过后用同一取幂扫描计算 $a=\lfloor \log_Y\max(R,1/R)\rfloor$。正余量给出网格分子 $a$。负余量在幂恰好相等时给 $-a$，否则给 $-a-1$。算法自始至终只用整数、原标量四则和比较。$Z_i$ 与整个 $S_j$ 表每个请求都可重算，至多 $(m+1)^2$ 次 $O(b_0)$ 位指数幂。末端按 Horner 法写出 $f^0_u$ 的分子也在此界内。于是两分支都在

$$
 \widetilde O\big((m+1)N^4+(m+1)^2b_0\big)
       =\widetilde O(N^{10})
$$

步和同阶显式位工作内产生与原稿相同的数字、失败位置及已答代理。顺序读取每行的短系数时，$m$ 个原标量可用相应的顺序表配对，做完一行就回到表头。一趟移动、读取、写出及指数扫描均包含在这个预算中。

实数证明中的 $\log$ 和指数函数用于说明表示恒等式。算法对原输入只作具有维数统一次数的有序域四则运算与比较，故原稿的实闭域转移和一般有序域限制论证同样适用。[原稿的有序域转移](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L296-L304)

**原有理数的中间高度。** 在大对数分支，各次取幂的指数 $q, |d_i|,Q,|c_{ji}|,2K,10M,qE$ 均是 $T$ 和维数的固定多项式。每个 $Z_i$ 是一项原行列式或二的幂。每个 $S_j$ 再增加一层取幂和至多 $m$ 个因子的乘积。处理过的余量作为未约分乘积，只含初值 $R$ 一次及每个经过的尺度的至多 $O(K+1)$ 个因子，每级至多再增加一个尺度因子。将绝对值转成倒数只交换分子与分母。临时测试 $W^{10M}$ 的结果不传给下一级。构造平方表时最高幂至多 $2(K+1)$，末端的幂表亦至多 $2(qE+1)$。逐层展开所得原标量叶子总数是 $\operatorname{poly}(N,T)$，结合行列式例程的有理高度保证，所有中间分子、分母均有 $\operatorname{poly}(L_{\rm in})$ 位。全小对数分支直接处理整数余量，原稿的小代理只生成指数至多 $\max(1,2|\ell_i|)$ 的二次幂。这里允许 $T$ 的数值很大。上述单位成本适用于原标量模型及其整数对版本。有理输入的完整图灵位成本另依赖 $L_{\rm in}$。[原稿对两种标量模型及行列式高度的证明](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L233-L295)

## 母子式、最近平面与标签

第十六轮从三角初基起步，按整行最大代理换列，真实有符号体积的绝对值每次至少乘固定大于一的常数。初始体积差给出 $O(N\log(2N))$ 次换列，每遍至多 $O(N^2)$ 个派生子式，含末次成功或失败扫描。第十七轮把每个非零派生子式写成至多两个母最大子式比值的乘积，同一母基分母可以重复使用。至多四个带符号母项已足够，同时记录排列、零行列式与空子式。构造行列索引、复制列表及取得符号由单个行列式的预算覆盖。一次真实报价因此只调用 $\widetilde O(N^3)$ 次母代理。段内任意成功前缀有同一母延拓，这对自适应报价和拒绝前缀都适用。[换列计数和标签](../stage16/basis-calibration.md) · [母矩阵有序代换](../stage17/ledger.md#在坐标试删之间共享母矩阵)

每个成功的原代理 $qf^0_u$ 还要作一次第十七轮的 Babai 最近平面换算。秩一图格和 $\Delta_j$ 公分母界使全部 Gram 系数、累加分子、舍入系数均至多 $\beta=O(b_0+m\log(2q)+m^2)=\widetilde O(N^6)$ 位。按列扫描三角表，每列以同一个整数分母累加后才舍入。每次请求共 $O((m+1)^2)$ 个短乘加、除法和读写，含恢复 $c,r$ 以及写出新代理，位成本 $\widetilde O(N^{10})$。报价所得短基本行基可再舍入到公共二进制网格，矩阵、$\epsilon=1/(1000N)$、阈值 $1/4$ 每项只有 $O(\log(2N))$ 位。每价 $O(N)$ 个标签 LP 各有 $O(N)$ 行和变量，清分母后每项的位数仍是 $O(\log(2N))$。Hadamard 界使 Vaidya 的子行列式与右端精度参数 $O(N\log(2N))$。即使按平方成本付短算术和势值比较，全批也在 $\widetilde O(N^7)$ 内。短矩阵构造时的幅值幂近似只需 $O(\log N)$ 位目标精度，读入 $O(b_0)$ 位代理和价格并网格化，已由代理预算覆盖。[共分母最近平面及位长](../stage17/compression-audit.md#每次报价的位工作) · [Vaidya 的精确可行性和精度计费](../stage15/basis-recovery.md)

于是对任意当段历史，原代理的直接数字提取与后续最近平面均只需每母子式 $\widetilde O(N^{10})$。每次真实报价（包括触发重启的一次）的校准成本为 $\widetilde O(N^{13})$。使用原稿逐位测试时，原代理占每母子式 $\widetilde O(N^{14})$，对应每价 $\widetilde O(N^{17})$。

## 共享重建与分块市场

旧剥离的每个同时逼近格维数 $d=\widetilde O(N^2)$，环境维数 $O(d)$，行范数的对数 $b=\widetilde O(N^4)$。取固定 $\delta=0.9,\eta_{\rm LLL}=0.51$，有 $\delta-\eta_{\rm LLL}^2>1/2$，首基向量满足引理所需的行列式界。Nguyen–Stehlé 定理 2 给出 $O(d^2\,O(d)\,(d+b)b\,\mathcal M(d))=\widetilde O(N^{16})$ 位操作，每重建至多 $m$ 个格。提取归一近似需至多 $\widetilde O(N^8)$ 次符号比较，按上面的 $\widetilde O(N^8)$ 单价计费，外加逐行更新尺度系数。每段单独询问至多 $m$ 个已学旧代理形成最近平面与权重输入，即使用逐位实现也在 $\widetilde O(N^{16})$ 内。整个旧重建每次 $\widetilde O(N^{18})$，全部时期连同重启 $\widetilde O(N^{20})$。[旧格的整数输入与查询次数](../stage16/complexity.md#将校准的显式位工作也计入) · [Nguyen–Stehlé 定理 2](https://perso.ens-lyon.fr/damien.stehle/downloads/fpLLL_journal.pdf#page=14)

短权重重编码的新格仍为 $d=\widetilde O(N^2)$、环境维数 $d+1$，但 $b=\widetilde O(N^6)$，每次格约简 $\widetilde O(N^{20})$。Hadamard 界给无分数消元 $O(d^3)$ 次 $O(d(b+d+\log d))$ 位算术，一次预处理所有投影、核基和批量右端也落在该项内。每次重建 $\widetilde O(d^2)=\widetilde O(N^4)$ 个此类单位，所有母矩阵时期累计 $\widetilde O(N^2)$ 次重建，因此共享重建取 $\widetilde O(N^{26})$。若仍使用学校乘法及其已有估计，原有重建预算是 $\widetilde O(N^{28})$。[重编码格的输入位宽、外轮数和重建计数](../stage17/compression-audit.md#整个重建与定价账本)

市场的分块只重设专家财富。跨块保留全局祖先报价与当前母压缩器 $J$，没有额外校准时期。父收到子块返回的报价后所作的真实标签查询计入实际报价数。只有原代理请求失败，或最近平面换算拒绝时才中止当前整次搜索并增长 $J$。固定母矩阵的所有 $J$ 增长至多 $D_0$ 次，成功坐标试删至多 $N$ 次，常数个时期的搜索段合计 $O(N+D_0)$。若整个算法至多进行 $\mathcal Q$ 次真实报价，校准和重建总计 $\widetilde O(\mathcal QN^{13}+N^{26})$。市场选价和维护的费用按相同的实际搜索另行相加。[共享母恢复](../stage17/ledger.md#在坐标试删之间共享母矩阵) · [分块时保留的状态](block-audit.md)

## 可复查的验证

Lean 证明了五个结论。满足误差阈值的整数必为商的下取整或其后一位，$2\tau<1$ 时通过数字唯一，限幅后考察两个候选仍然完备。下降幂表的二进制取商返回 $(k,W)$，满足 $A=S^kW$、$1\le W<S$ 和相应的位数上界。余量的两边闭区间与两侧的整数幂比较等价。运行 `python3 lean/verify.py LPBounds.CalibrationDigits21` 已完成编译、内核重放和五个公开定理的公理检查。算法的整体高度、外部子式与格约简成本是上文的数学推导。[Lean 定理与二进制取商定义](../../lean/LPBounds/CalibrationDigits21.lean)

运行 `python3 research/stage21/check_calibration_digits.py` 对 6,565 个有理数输入逐个枚举所有可选数字、独立求末位网格，核对两种表示中的成功、数字拒绝和末余量拒绝。另将直接整数解码器接入第十七轮两条真实二维 LP 射线的空历史校准，含初始化共 38 个子式请求。两个符号方向均先在零价重启一次，实际报价由已读矩阵产生，依次是 $(0,0),(40,0)$。每一步所得的短矩阵、最终标签与原实现一致。该组真实轨迹在学习一个子式后没有待剥离尺度。多尺度与非二次幂行列式的候选边界由前一组精确对照覆盖。[精确检查与冷启动回放](check_calibration_digits.py) · [两条 LP 射线的参数](../stage17/real-traces.md)
