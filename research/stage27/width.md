# 短模证书的精确验收

短模格找到的候选可以逐目标以 $\widetilde O(N^6)$ 步验真，适用于同一时期任意自适应请求。大对数分支只用定长位串和原数乘幂比较。若时期的模数保证所有短核向量都满足原整数等式，那么这个验收足以给正常校准的 $\widetilde O(N^8)$ 单价保留原有重启证明。需求的通用位宽仍为 $\widetilde O(N^4)$。本页给出验真和有理高度的证明，模数的构造、格约简与全程排程另有账本。[原分支和旧目标](../stage25/calibration.md#先以准线性时间生成旧网格目标) · [第二十六轮短模候选](../stage26/basis.md#随机短模数解码候选)

## 短核保证覆盖哪些目标

固定一个时期，令 $m=|J|=\widetilde O(N^2)$、$q=1/\eta$、$w_i=q f_i^0$、$t=q f_u^0$。候选 $c\in\mathbb Z^m,r\in\mathbb Z$ 满足 $\|c\|_\infty,|r|\le W$，试验的原等式为 $t=w\cdot c+r$。短权重为 $\widehat a$ 时，答复使用 $c\cdot\widehat a+r/q$。若模数 $P_0$ 保证

$$
\|d\|_\infty,|e|\le2W,\quad w\cdot d+e\equiv0\pmod {P_0}
\quad\Longrightarrow\quad w\cdot d+e=0,
$$

则只要同一目标在该盒内已有一份原等式证书，任一同盒的模证书也满足原等式。对距有符号子集和至多 2 的真实请求，旧解码必成功，$c=s\in\{-1,0,1\}^m$、$|r|\le3q$ 即为参考证书。选整数 $W$ 大于满秩格舍入放大倍数乘 $\sqrt{m+9q^2}$，选择格的末坐标尺度大于 $W$。于是找到的近点在取证盒内，且末坐标正好等于目标的末坐标。验收失败时可直接学习该请求，仍按原 dissociated 集合收费。短核保证只取决于当前固定的 $w,P_0$，报价路径可以依赖此前任何成功答复。[旧子集和条件](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L203-L242) · [逐系数舍入的距离界](../stage24/calibration.md#舍入距离)

对任意新目标仍须验真。取 $w=(9q)$，任选 $W\ge3q$，再取正整数 $L$ 使 $P_0=qL>2W(9q+1)$。短差 $9qd+e$ 的绝对值严格小于 $P_0$，故上述短核条件成立。目标 $t=P_0$ 却与 $c=r=0$ 同余。两项对数可由一行母矩阵的 $2^L$ 与 $2^9$ 取得。这种情况没有可作比较的盒内参考证书。

## 小对数时期

旧算法已经给出 $t$ 的显式网格整数，已学整数 $w_i$ 也在同一网格。若每个 $|w_i|<W$，先检查 $|t|\le (m+1)W^2$，再直接验证等式。通过限幅后，内积的位成本为 $\widetilde O(m\log(2W))$，读入 $t$ 至多 $\widetilde O(N^6)$。

若至少一个 $|w_i|\ge W\ge2$，预存原数标量 $Z_i=2^{w_i}$。验证

$$2^t=2^r\prod_{i\in J}Z_i^{c_i}$$

只需比较原数标量。$w_i$ 和 $t$ 由同一网格规则取整，分别满足 $|w_i|\le q|\ell_i|+1$ 与 $|t|\le q|\ell_u|+1$。即使最后这个请求从原阈值以上降到网格，后一界仍成立。原稿的行列式高度界给出每个 $|\ell_i|,|\ell_u|\le\operatorname{poly}(L_{\rm in})$。学得的大 $|w_i|$ 同时给出 $W\le\operatorname{poly}(L_{\rm in})$，其中 $q$ 是维数多项式。因此所有标量幂的展开叶数为 $\operatorname{poly}(L_{\rm in})$。这也覆盖未经约分的整数对。在线成本由生成 $2^t$ 的 $\widetilde O(N^6)$ 和短指数积的 $\widetilde O(m\log(2W))$ 组成。[小对数及越界请求的网格化](../stage25/calibration.md#先以准线性时间生成旧网格目标) · [原稿的两种输入约定](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L227-L295)

## 大对数时期

已学值在正尺度 $\lambda_j$ 上的整数数字记为 $z_{ij}$，请求通过旧数字检查后取得的整数数字记为 $b_{uj}$，$1\le j\le p\le m$。旧剥离真末余量与向下舍入分别记为 $a_v,e_v$，$v\in J\cup\{u\}$。

$$
v_u=\sum_j\lambda_j b_{uj}+a_u,\qquad
v_i=\sum_j\lambda_j z_{ij}+a_i,\qquad
e_v=q^{-1}\lfloor q a_v\rfloor.
$$

以下旧参数均在初始化时由维数上界控制。取 $R_0=4(m+1)(W+1)$。将原分型参数 $M$ 提高至至少 $100(W+1)$，取 $\epsilon^{-1}\ge100(m+1)MW$、$H/C\ge100MR_0$。仍用原稿的 $C=2^{m(m+1)}(2/\epsilon)^{m+1}$ 与进位基数 $B=10M(mH+3)$。可以按等号和整数上取整选上述新阈值，故 $\log C,\log H,\log B=\widetilde O(N^4)$，尺度共同分母 $Q$ 满足 $\log Q=\widetilde O(N^6)$。原数字接受条件及有符号子集和保证继续成立，因为 $m\epsilon\lambda_j+2\le\lambda_j/(10M)$。原型的证明只受约束变强与尺度变大的影响，仍保持原 $M$ 型。[尺度、数字和进位证明](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L124-L170) · [原稿的回答及分型](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L203-L265)

记 $\Delta_j=b_{uj}-\sum_i c_i z_{ij}$。若第一项非零的 $\Delta_j$ 在第 $j$ 层，则实际余差满足

$$
|v_u-c\cdot v_J|\ge\lambda_j(1-1/(10M)-mW\epsilon)>R_0.
$$

这里请求在该层的余差至多 $\lambda_j/(10M)$，每个已学项的余差至多 $\epsilon\lambda_j$，而整数 $|\Delta_j|\ge1$。所以先测试原余差在 $[-R_0,R_0]$ 内，可以证明全部数字恰好相等。

反过来，原整数等式本身也保证所有 $\Delta_j=0$。把等式除以 $q$ 后展开为 $\sum_j B^{p+1-j}\Delta_j+e_u-\sum_i c_i e_i-r/q=0$。每份数字绝对值至多 $m(1+W)C$，末项绝对值至多 $(1+W)mH+2+(mW+1)/q+W/q$。两界均小于 $B/10$。第一项非零数字的进位贡献严格大于全部后继贡献，故等式迫使所有数字相等。此时 $e_u-c\cdot e_J=r/q$，用每次网格舍入的损失小于 $1/q$ 得 $|v_u-c\cdot v_J|\le((m+1)W+1)/q<R_0$。因此限幅检查也保留全部有效证书。

预存 $Z_i=2^{qv_i}$、$S_j=2^{qQ\lambda_j}$ 和

$$
U_i=Z_i^Q\prod_j S_j^{-z_{ij}}\,2^{-Q q e_i}=2^{qQ(a_i-e_i)}.
$$

新请求形成 $Z=Z_u\prod_i Z_i^{-c_i}$，先用 $2^{-qR_0}\le Z\le2^{qR_0}$ 作限幅，再查

$$2^{Qr}\ \le\ Z^Q\prod_i U_i^{c_i}\ <\ 2^{Q(r+1)}.$$

通过首个检查后数字相等，因而第二次比较等价于 $\lfloor q a_u\rfloor-\sum_i c_i q e_i=r$。上端开区间保证整数与负数的边界都遵循旧网格规则。两个检查可以在格点来源未知时执行，不需要重新做全宽的 $w\cdot c$。

一次重建预存 $U_i$ 的朴素代价为 $\widetilde O(mp\log C+m\log Q)=\widetilde O(N^8)$，落在原预处理预算内。在线只需 $O(m\log(2W)+\log Q)$ 次原标量操作，以及读写、指数乘法和短解码的 $\widetilde O(N^6)$ 位操作。旧剥离生成目标同为 $\widetilde O(N^6)$。其中小网格 $Z_u$ 允许按 $qv_u$ 的至多 $\widetilde O(N^6)$ 位扫幂，真实对数项则直接取原非零子式绝对值的 $q$ 次幂。三角起步的 $O(N^2)$ 个目标给出 $\widetilde O(N^8)$；其后的原标量换基和短标签仍按 $\widetilde O(N^7)$ 收费。[旧逐层生成与位数](../stage25/calibration.md#先以准线性时间生成旧网格目标) · [只对三角起步解码](../stage26/basis.md#计费跨价复用与排程)

在一开始把 $Q,W, qR_0, qQ(mH+3)$ 及尺度表达式清分母后的系数，统一包入原对数阈值 $T$ 的固定多项式。各量的位长已经独立于 $T$，故仍可取 $\log T=\widetilde O(N^6)$。此分支保证至少一个已学真实对数的绝对值达到 $T$，所以 $T\le\operatorname{poly}(L_{\rm in})$。展开这些达 $\operatorname{poly}(T)$ 的指数，把实际使用的每个原标量表示为至多输入长度多项式个原系数、短常数和有界高的已存原数的乘除式。两种输入约定的高度均为输入长度的多项式。小代理可能产生至多 $qT$ 的二次幂指数，仍在同一界内。对任何新目标都复用该期固定数据，重复报价不会累积原数公式深度。[固定稿的大对数原数高度](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L277-L335)

## 如改用延迟合批

指定一个大小为 $N^5$ 的未校验队列，满批立即验收。每笔校准最多产生 $O(N^2)$ 个母请求，因而一次报价最多触发一个满批及常数次未满尾批。任何用票数确定侧别、提交试删或恢复证书之前，先验证剩余队列。即使缓存命中使队列长期不满，也给每期设置原来分析的 $2K+1$ 个完整根的硬上限。到该上限仍无结论时先刷尾，全部通过后原多数定理保证得出结论。校准中的乘法最短路若发现小于一的环，或其他依赖共同提升的结构检查失败，也必须立刻校验队列；实际存在有效真证书的前缀不应触发该检查。真正由原数字或格点距离界支持的拒绝可直接丢弃本期未校验记录，因为独立性只用固定 $J$ 和当前请求。每次验出伪证书也可直接学习它，对应的近子集和条件已由短核保证排除。由试删数及重启数应付未满尾批，满批按实际队列项目数摊还。上节即时验真省去了这些状态要求。[根的硬上限与同侧票](../stage24/alternative.md#每条电路的全树次数) · [共同提升的乘法最短路](../stage26/basis.md#用已查余因子得到参考缩放)

## 列缩放后的实际请求守卫

将母矩阵按固定索引选原行基和首个独立列序列，取标准形 $[I_r\mid G]$。在 $G$ 的行、列组成的二部图上，以非零项为边，按固定索引顺序取生成林。每棵树任取固定根并给根因子一。沿树为行 $i$ 与非基列 $j$ 选正因子 $\rho_i,\gamma_j$，使树边满足 $\rho_i|G_{ij}|\gamma_j=1$。输出 $\widehat G_{ij}=\rho_iG_{ij}\gamma_j$。原空间对应正对角缩放 $D$ 在基坐标上取 $\rho_i^{-1}$，其余取 $\gamma_j$，再用行缩放 $\operatorname{diag}(\rho)$ 恢复单位基。正见证乘回 $D^{-1}$，正交补见证乘回 $D$，非负性和零坐标保留。原数因子最多是 $N-1$ 个非零边比例的乘积，在两种输入约定下都有多项式高度。构造基和生成林共用 $\widetilde O(N^6)$ 原数步骤。[原稿的输入高度](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L227-L295)

若预先对原空间作任意正列缩放 $D'$, 图的非零模式及固定索引的生成林一致。新标准表相应为 $G'_{ij}=D'_{jj}G_{ij}/D'_{ii}$，其中行 $i$ 的 $D'_{ii}$ 指其基列。$\rho_i D'_{ii}$ 与 $\gamma_j/D'_{jj}$ 满足新树边方程。每棵树的因子解仅能把所有行因子乘同一正数、列因子除同一正数，因而输出的 $\widehat G$ 逐项相同。这个规范表从原输入构造一次，所有坐标试删共享它。

将第二十六轮实际母请求的 $|\log_2|\det||<2^{\lceil N^3\rceil}$ 守卫作用在规范母表。通过的运行可在两种模型下取 $42.794700018$ 次方，需求位宽 $\widetilde O(N^3)$，最坏单价低于 23 次方。超限前缀按这条短路径计费，之后进入通用后备。该条件包含可由任意正列缩放移回一份温和规模输入的实例。例如先固定一个小整数标准表，再对相连的基列与非基列施加可任意大的独立尺度。未归一的基本表可有任意长的对数，规范表和它的所有试删母请求不受该尺度改变影响。图含环时存在不能由正列缩放改变的交叉比，故这里给的是可检验的条件改进。[实际请求守卫及账本](../stage26/epoch.md#小半径直接走原网格)

## 仅保留弱序与精确位次的限制

令 $K=10$，取两个正侧基本表 $[I_2\mid G]$，其中 $G$ 的前三项为正，右下项为负。两份表的非零项对数分别为

$$
f=\begin{pmatrix}-K&-K-1\\-K-3&-K-5\end{pmatrix},\qquad
g=\begin{pmatrix}-K&-K-2\\-K-3&-K-4\end{pmatrix}.
$$

两份母表全部六个最大子式有相同符号及弱序。四个单条目按同一顺序严格下降，$G$ 的行列式绝对值是两项正乘积之和，小于所有单条目，而单位列子式等于一。零价下以 $f$ 的单位槽为枢轴，四个非主元都在 Stage 26 的双边截断内，且 $f$ 的整数值落在格点。将实际原表换作 $g$ 后，任何列势调整都保留 $g_{11}-g_{12}-g_{21}+g_{22}=1$，而要求的 $f$ 环和为 $-1$。这四个同时保留的行差不能由一组列势实现。因此最大子式弱序和符号不足以替代共同提升中的环和测试。[真实图用区间与乘积环](../stage26/basis.md#用已查余因子得到参考缩放)

对所有真非负电路预先给出原数比值的精确位次也遇到独立的计算难点。给 $a_1,\ldots,a_m>1$，取 $2m+2$ 个坐标的参数化空间

$$
C=\{(t_0,t_m,(t_i-t_{i-1},a_i t_{i-1}-t_i)_{i=1}^m):t\in\mathbb R^{m+1}\}.
$$

非零非负向量必有 $t_0>0$，递推给出 $t_i\ge t_{i-1}>0$。若某段两项松弛同时严格，可以把它改成恰一个等号，并保留其他所有现有等号来缩小支撑。反之每段恰一等号时，这 $m$ 条约束唯一决定给定 $t_0$ 的整条向量，故支撑在整个空间中极小。于是含两个端点的真非负电路恰为每段选一侧作等号，端点比值 $t_m/t_0$ 是所有子集乘积 $\prod_{i\in I}a_i$。这给出真正的齐次松弛空间，$t_0$ 可作指定齐次槽。[原稿的真电路与 LP 松弛空间](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L1-L25)

将 Exact Cover 的非空集合 $S_i$ 映成 $a_i=\prod_{j\in S_i}\pi_j$，$\pi_j$ 为全集各元素的不同小素数，目标 $T=\prod_j\pi_j$。通过两次精确位次（阈值 $T$ 和 $T-1/2$）可判定是否有一条电路的比值等于 $T$，它等价于存在精确覆盖。素数及输入整数均有多项式位长，故精确原数比值位次在标准位模型下 NP 难，也排除了满足原稿有理高度的直接强多项式实现，除非 P=NP。这个归约只涉及精确原数比值，允许带误差的短代理排名和惰性取样仍需另行分析。[Karp 的 Exact Cover 问题及归约](https://www2.seas.gwu.edu/~simhaweb/champalg/tsp/papers/KarpOriginal.pdf)

## 精确复算

运行 `python3 -B research/stage27/width.py`。精确分数样例对照 1,250 个大分支候选与 4,025 个小分支候选，覆盖负指数、上下端点、盒内错误证书及完全没有参考证书的模别名。大分支样例预置满足残差界的尺度和数字，通用尺度生成与计费由上面的证明给出。另逐项对照生成林归一、两个四坐标真实母表的环和、一个 Exact Cover 实例的电路端点比值。[可执行复算](width.py)
