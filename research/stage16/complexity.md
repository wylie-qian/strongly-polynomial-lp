# 需求差查询怎样进入通用 LP 的总成本

设 $N$ 为当前两侧共享的坐标数，在外层各子问题中统一用 $O(m+n)$ 控制。记 $B=\lceil\log_2(2R)\rceil$，$\widetilde O$ 只略去维数的固定对数因子。一次查询返回全部坐标的标签。报价的构造及按回复维护候选集另外计费。

## 从一个目标到完整证书

对固定目标 $t$，每侧至多有 $H=(2R)^{N-1}$ 个需求差候选。每次均衡报价使正负存活数的乘积降至至多四分之一。在 $k>(N-1)\log_2(2R)$ 次成功回复后，该整数严格小于一，目标已决定。因此一段完整搜索至多需要 $\lfloor(N-1)\log_2(2R)\rfloor+1$ 次回复。即使 $N=1$，这个数也包含决定侧别的一次查询。若所有目标一起定价，使用 $\sum_t H_t^+H_t^-$ 的联合势，每轮至少减半，亦只需 $O(NB+\log(2N))$ 次回复，此时单次报价要负责联合市场。[需求差搜索与联合报价](README.md)

原稿构造可行点、不可行证书或改进射线时，每个齐次可行性系统只需判断唯一齐次坐标 $t$ 属于哪一侧。之后依次试加 $v_j=0$，新系统也只问同一个 $t$。已经得到的确定侧别在下次校准重启时仍然有效。把零坐标决定、当前几何子空间和已恢复的证书保留，只重新开始被打断的这次市场。最优情形的严格互补证书用一个混合可行性系统恢复，故一般情形只需处理常数个齐次系统，每个至多 $N$ 次侧别决定。生成最后一条电路和映回证书是固定层数的线性代数。[原稿的逐坐标试删](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L160-L173) · [三个优化分支与严格互补构造](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L175-L230)

| 采用的压缩状态 | 全部试删与重启形成的搜索段数 | 完整 LP 的报价次数 |
|---|---:|---:|
| 每个子空间重新初始化 | $O(N D_0)$ | $O(N^2 D_0 B)$ |
| 沿用旧账本，在同一恢复阶段共享母矩阵的压缩状态 | $O(N+D_0)$ | $O((N+D_0)NB)$ |

这里 $D_0=\widetilde O(N^2)$ 为同一个压缩器可增加的独立子式数上界。冷启动按每个子空间重新付 $D_0$。共享时每次失败增加同一集合的大小，完成的试删至多 $N$ 次。开始识别侧别和随后恢复侧别的母矩阵可以不同，常数个压缩时期各有自己的重启总额。每个失败段另含一次触发重启的报价，已吸收在表内。新方法只要求输入同一段内的报价和标签以及固定目标，整数报价每坐标用 $O(B)$ 位。采用 $B=\widetilde O(N^6)$ 时，上表依次为 $\widetilde O(N^{10})$ 和 $\widetilde O(N^9)$。[原稿的重启计数](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L244-L256) · [原有共享充账公式及其前提](../../assets/stage7/lean/LPCompression/SharedCompression.lean) · [本轮构造得到的半径](basis-calibration.md)

## 一次报价必须达到什么成本

记 $W(N,B)$ 为生成一次可保证收缩的报价、维护相应历史、判空和输出下一状态的最坏摊还成本。市场的初始化也要计入，可在一个尚无历史的段中由第一次报价承担。还可使用已证明同样能给每轮固定比例收缩的近似报价。令 $C(N,B)$ 为一次报价的外部校准、输出短基和所有短 LP 标签测试成本，$I(N,B)$ 为所有压缩重建、初始化及证书恢复的总额。在共享充账条件下有

$$
 T(N)\le \widetilde O\bigl(N^3 B(W(N,B)+C(N,B))+I(N,B)\bigr).
$$

应分别用相同操作口径计算 $W,C,I$，按位串计算的整数组合不可当作免费操作。在沿用旧账本的具体数值比较中，额外取 $B=\widetilde O(N^6)$、$C=\widetilde O(N^{23})$、$I=\widetilde O(N^{28})$。前两代账本分别记有每次校准的 $23$ 次及共享时期的 $2+26$ 固定项。将整批标签测试、证书恢复也放入这两项上界，是这个比较采用的预算。若改用本轮基本行基的额外换列，应重计报价子式请求，不能自动借用原价。单纯求标签足以落入该预算。旧标签短矩阵可取 $O(N^2)$ 位公共二进制分母，逐行清分母后，Vaidya 的子行列式及右端项参数为 $\widetilde O(N^3)$。$N$ 个标签、每个 $O(N)$ 行和变量，即使按平方整数运算收费，仍小于 $N^{23}$ 的预算。对新对数精度基本行基，其数据更短。[旧校准项](../../assets/stage7/lean/LPCompression/Ledger.lean#L57-L67) · [共享后的其余两项](../../assets/stage7/lean/LPCompression/LedgerImproved.lean#L18-L37) · [Vaidya 的短 LP 操作数、精度和一般情形](https://lic225.github.io/vaidya/LP_MP90.pdf)

下文也从本轮基本行基独立重算这两个外部预算。若能在该模型中证明 $W=\widetilde O(N^w)$，共享母矩阵时总指数的条件值为

$$
               \boxed{\max\{32,\,9+w\}}.
$$

| $W$ 的假设 | 共享账本给出的总指数 |
|---|---:|
| $w\le23$ | $32$ |
| $w=40$ | $49$ |
| $w=100$ | $109$ |
| $w<183.859451\ldots$（精确门槛 $30+4a$） | 低于旧标量项 $39+4a$ |
| $w<189.859451\ldots$（精确门槛 $36+4a$） | 低于旧显式位项 $45+4a$ |

其中 $a=\ln(22037)/\ln(10855000/8369849)$。整机需要同时控制两项。若只能按子空间冷启动，报价项改为 $\widetilde O(N^{10}(W+C))$，独立的重建也相应重新计数。阶段五的 $39+4a$ 与 $45+4a$ 来自四槽递归及其动态单元表，不能把单目标查询系数直接代入那两个公式。本轮即使使用准确的对数精度校准，按现有尺度数字构造仍只能给原递归预算 $B=\widetilde O(N^6)$。故现在可报告的原账本仍为 **192.859451 与 198.859451**。显式枚举 $H$ 个候选能运行对数轮搜索，但不满足固定 $w$ 的前提。[第五轮公式的证明范围](../../assets/stage7/lean/LPCompression/Stage5.lean#L55-L71) · [第十四轮参数](../stage14/README.md) · [均匀候选计数的困难范围](counting.md)

## 仅数直接接触原输入的实数运算

可以独立核算新算法在这一个更窄模型中的成本。采用本轮对数精度基本行基、图投影和按一个右端列计费的延拓，得到 $m<D_0=\widetilde O(N^2)$、$\log C_{\rm peel}=\widetilde O(N^4)$、$\log U=\widetilde O(N^6)$、$\log F=\widetilde O(N^6)$。这些量及生成代理的步骤均有明确构造。[对数精度的参数表](basis-calibration.md) · [原稿构造数位和执行符号比较](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L224-L363)

- 一次压缩符号比较至多涉及 $m+1$ 个原子式。原稿取用于区分小对数与大对数的阈值 $T_0$，可使 $\log T_0=\widetilde O(N^6)$。清除尺度系数分母只用至多 $m$ 个 $C_{\rm peel}$ 因子，再乘 $10M/\eta$ 和本次数位范围的因子即可。每个参与子式按原稿的 Newton 递推可用 $O(N^4)$ 次标量操作求得。小对数预先逐次平方并按二进制位贪心提取整数部，最多 $O(\log T_0)$ 次原标量步骤。大对数比较对每个子式作位长为 $O(\log T_0)$ 的整数指数幂。一个符号测试总计 $\widetilde O(N^8)$ 次这类步骤，包括将短常数按位放入标量寄存器的成本。
- 一个代理最多有 $m$ 个数位，每位做 $O(\log(m C_{\rm peel}+2))$ 次符号测试，最终余量也在同阶位长内二分。每个代理共 $\widetilde O(N^6)$ 次测试。一次报价含 $\widetilde O(N^3)$ 个代理，合计 $\widetilde O(N^{17})$ 次原输入标量操作。预先构造某段尺度的同时逼近，最多做 $m$ 步，每步在 $m$ 个坐标上做 $O(\log(C_{\rm peel}/\varepsilon_c))$ 次符号测试，每次重建共 $\widetilde O(N^{16})$ 次原输入标量操作。格约简只操作短整数。
- 各子空间采用独立冷启动，至多 $\widetilde O(N^3)$ 次重建、$\widetilde O(N^{10})$ 次报价。计算子空间的基以及确认证书可直接从原输入，用定阶多项式次的子式线性代数完成。例如找秩时至多 $O(N^3)$ 次加边子式测试，每个行列式 $O(N^4)$ 步，各 $O(N)$ 次试删基均从原始数据独立计算。

所以即便显式枚举全部市场候选，原输入标量和它们的函数只须参与 **$\widetilde O(N^{27})$ 次**运算、比较、读写或转换。离散市场可占指数步。这个拆分不提供整台机器的 $N^{27}$ 强时间界。对有理原输入，原压缩器按大对数分支才使用高指数幂的中间高度证明继续适用。所有报价只在压缩后的短数据上计算。若采用顺序扫描存储，市场的索引和显式位扫描也须计入整机离散账。[原文对标量、显式位和行列式的约定](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L233-L321)

## 将校准的显式位工作也计入

以下给出学校整数乘法的保守预算，按位收费，可在离散工作带上运行。有理原输入本身的全图灵成本仍随输入、输出的编码长度变化。设 $b=\widetilde O(N^6)$ 为上述比较的显式短整数位长界。

1. **一次符号测试。** 在完成尺度提取后，把所有尺度写成学习集 $J$ 上具有同一个整分母的线性型。该分母为至多 $m$ 个 $C_{\rm peel}$ 以下的整数之积。处理代理时维护已定数位的部分和系数向量；试探下一个数位只需要这一向量与当前尺度一行。对 $m+1$ 个参与代理，每项用常数个 $O(b)$ 位的乘加形成系数、代入小对数代理、累加或准备大指数。朴素逐位乘除耗 $O(b^2)$，所以一次测试的位成本为 $\widetilde O(mb^2)=\widetilde O(N^{14})$，原实标量工作已被该数上界。访问各行可逐行扫描；整个尺度系数表 $O(m^2 b)=\widetilde O(N^{10})$ 位，一次全表扫描也在本预算内。每个子式的行列列表用 $O(N\log(2N))$ 位，遍历参与列表和数位也在该界内。故每次完整报价的 $\widetilde O(N^3)$ 个代理、每代理 $\widetilde O(N^6)$ 次比较，合计 $\widetilde O(N^{23})$。基本行基中每项再舍入为公共网格后只占 $O(\log(2N))$ 位，算出全部标签的短 LP 成本也在此项内。
2. **一次尺度重建。** 每步同时逼近至多 $m$ 个归一坐标，统一取二进制网格，网格分母及 $C_{\rm peel}$ 的位长为 $\widetilde O(N^4)$。原稿格基清除此公共分母和 $C_{\rm peel}$ 后，整基维数为 $m+1=\widetilde O(N^2)$，行范数平方的对数为 $\widetilde O(N^4)$。经典 LLL 命题 1.26 的位操作上界 $O(k^6(\log B_{\rm LLL})^3)$，其中 $k$ 为格维，$B_{\rm LLL}$ 界定输入行范数平方。每个格基得到 $\widetilde O(N^{24})$，每次重建至多有 $m$ 个格基，共 $\widetilde O(N^{26})$。输入归一化中至多 $\widetilde O(N^8)$ 次比较，每次沿用上项的 $N^{14}$ 预算。更新整张尺度矩阵只需逐行向量运算，亦在重建界内。[原稿的同时逼近格构造](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L133-L191) · [Lenstra、Lenstra、Lovász，命题 1.26](https://www.math.cmu.edu/~af1p/Teaching/AdditiveCombinatorics/LLLL.pdf)

据此，独立冷启动时有

$$
 T_{\rm cold}\le \widetilde O\!\left(N^{10} W + N^{10+23}+N^{3+26}\right)
             =\widetilde O\!\left(N^{10} W+N^{33}\right).
$$

共享母矩阵时，既有母子式接口用至多四项取代一个子式，增加常数倍代理请求和固定精度位数。在该接口及两时期充账前提下，成功段与失败段之和降为 $\widetilde O(N^2)$，故

$$
 T_{\rm shared}\le \widetilde O\!\left(N^9 W + N^{9+23}+N^{2+26}\right)
               =\widetilde O\!\left(N^9 W+N^{32}\right).
$$

这两式给新的均衡算法列出了完整的外侧成本。前式可以不调用跨子空间压缩。两式均保留尚无通用维数多项式实现的 $W$。
