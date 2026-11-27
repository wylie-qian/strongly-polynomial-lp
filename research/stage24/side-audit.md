# 真实校准回复的侧别查询下界

规定冷启动时及每次初始重启后均重报零价，直至收到首个成功答复，此后允许任意自适应报价。对下文固定的行列扫描和规范短基输出顺序，存在一族真实有理 LP，使只读取校准短基、标签和重启信号的确定性策略需要 $\Omega(N^4)$ 次成功校准才能确定一个固定坐标的侧别。两种侧别都由二槽的真实非负电路见证。取下文的 $Q=\Theta(N^4)$。每次尝试若至多调用 $q$ 次校准，且必须给出一个非零侧别猜测，则同一个输入可使前 $\lfloor Q/q\rfloor$ 次尝试中至少一半严格反号。第二十三轮的一次完整市场搜索可以发出更多报价，这个查询下界对它的重跑次数没有直接推论。[短矩阵校准与侧别接口](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L35-L67) · [第二十三轮完整搜索](../stage23/shared-market.md)

## 固定目标与真实侧别

令 $r,s\ge2$，$N=r+s+2$，$m=rs$，取 $r,s=\Theta(N)$。将坐标分为 $r+s$ 个填充坐标和两个目标块坐标 $x,y$，按行优先给 $r\times s$ 个条目编号 $i$。选择逐项高度分离的正整数 $L_i=L_1\Gamma^{i-1}$。设

$$
G_i=2^{-L_i},\qquad
\beta=2^{\lfloor m/2\rfloor},\qquad
L_{\mathbf c}=\sum_{i=1}^m c_i L_i,\quad \mathbf c\in\{1,\ldots,\beta\}^m.
$$

用以下正空间及其正交补，$\sigma\in\{-1,1\}$。

$$
C_{\mathbf c,\sigma}=\operatorname{row}[I_r\mid G]\ \oplus\ \operatorname{row}[1,\sigma2^{-L_{\mathbf c}}].
$$

这可由原 LP 的不等式 $-z\le0$、$-zG\le0$、$0\le\sigma2^{-L_{\mathbf c}}$ 得到。取 $x$ 为齐次坐标，$y$ 为最后一条不等式的松弛坐标。$\sigma=+1$ 时正空间的目标块有非负见证 $(1,2^{-L_{\mathbf c}})$。$\sigma=-1$ 时正交补的目标块有非负见证 $(2^{-L_{\mathbf c}},1)$。它们延零到其他坐标，仍是支撑为 $\{x,y\}$ 的电路。两种 LP 的固定目标 $x$ 侧别严格相反。定义真正反号为 $\sigma p_x<0$。$p_x=0$ 仍未定侧。满足所有真需求的价格必有 $\sigma p_x>0$，而只要符号正确，任意未达到正整数需求的价格仍可用于定侧。[原稿的择一、电路与齐次 LP](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L1-L20) · [松弛空间的定义](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L159-L175)

## 从零价学到共同的填充块

使用第十六轮的基本表校准、第十七轮的母子式及重编码。母基按正块的单位列取标准形，把填充块的 $r$ 行排在目标行之前。非零母最大子式均为一个填充块最大子式乘以 $1$ 或 $\sigma2^{-L_{\mathbf c}}$，另有列顺序给出的整体符号。派生子式的代理按母最大子式比值和双侧乘积计算。[基本表校准](../stage16/basis-calibration.md) · [母子式替换公式](../stage17/ledger.md#在坐标试删之间共享母矩阵)

令 $M,\eta$ 为当前维数的母压缩参数，分别给已答前缀的仿射型范数和舍入网格。令 $T$ 为原压缩器转用精确对数的阈值，$E$ 为基本表截断指数。写 $C_k,H_k,\varepsilon_k$ 为剥离器在有 $k$ 个已学项时的参数，$H_k=100MC_k$，$\varepsilon_k^{-1}=100(k+1)M$。最近平面接受界为 $C_0^{\rm lat}=2^{2m+8}(m+1)$。标准的 $M$ 满足 $\log_2 M=\widetilde\Theta(N^2)$，且 $M>m(C_0^{\rm lat}+\beta+1)+C_0^{\rm lat}+2E+3$ 对充分大的 $N$ 成立。下文可取 $\Gamma$ 大于 $100[1+m^2C_m+C_m/\varepsilon_m+MC_m(\beta+1)+C_0^{\rm lat}]$，再取 $L_1>10[1+T+mH_m+C_0^{\rm lat}+E]$ 且 $4N!2^{-L_1/2}<\eta/4$。这些选择只依赖维数和压缩参数。[旧尺度、数字与终止界](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L203-L275) · [大对数分支](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L292-L317) · [重编码参数](../stage17/compression.md#每段建基与在线返回)

从空学习集反复问零价。首次成功的贪心扫描在前 $r$ 行全选单位主元。每行候选的非零母子式只对应 $1$ 或该行的 $G_i$。只要旧学习集含前 $k$ 个条目，任何一次可接受的旧输入对数绝对值至多 $k^2C_k L_k+kH_k+2$。这是因为至多有 $k$ 个递减尺度，每个不超过 $L_k$，而数字绝对值不超过 $kC_k$。下一个 $L_{k+1}$ 超界。空学习集的直接接受半径为二。每个 $G_i$ 于是按顺序触发一次重启，已学项和单位值复答成功。成功答出的单位值为零，已学条目比单位候选低超过二，所以相同零价继续选单位列。母分母为一，先前各行扩展成母最大子式时保留目标单位列，扫描到第 $r$ 行结束才开始访问目标块的非单位项。铺垫中的 $m$ 次重启因而对所有 $\mathbf c,\sigma$ 一样。[同一零价逐项学习的通项证明](../stage21/radius.md)

以下证明这个固定学习集此后可接受全部母最大子式，包括首次零价剩余部分实际访问的目标项。对一个非零母子式 $u$，填充部分沿单位列展开后得到一个 $G$ 方子式。其每个排列乘积由不同的条目集合给出。两条排列不同处的最大 $L_i$ 主导成本差，绝对值至少 $L_1/2$，故最低成本匹配唯一。把该匹配记为 $S_u$，把目标因子是否为 $\sigma2^{-L_{\mathbf c}}$ 记为 $b_u\in\{0,1\}$。除主项后的相对误差绝对值小于 $N!2^{-L_1/2}$，取对数得到

$$
v_u=-\sum_{i=1}^m n_i L_i+\rho_u,\qquad
n_i=\mathbf 1_{i\in S_u}+b_uc_i,\qquad |\rho_u|<\eta/4.
$$

这里 $\rho_u$ 只取决于填充块选取的子式。所有非平凡项的对数绝对值超过 $T$，故旧输入 $v_u$ 是精确对数。单位子式的旧输入精确为零。对于已学的单条边，$\rho_u=0$。[高度分离子式的主匹配证明](../stage21/radius.md#由匹配直接回答所有子式)

### 旧数字与重编码均接受这些组合

对学习集 $(-L_1,\ldots,-L_m)$ 剥离时，当前最大剩余为 $L_k$。原稿的格向量最后一维给 $q_k/C_m\le\varepsilon_m/2$，在第 $k$ 个坐标上数字为 $-q_k$。其余尚未剥离坐标满足 $q_k L_i/L_k\le C_m/\Gamma$，因而整数数字全为零。取掉这一层后只清掉第 $k$ 个坐标，继续到所有 $m$ 层。尺度为 $\lambda_k=L_k/q_k$。[剥离格向量与最大坐标消元](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L125-L170)

在尺度 $\lambda_k$ 上给 $u$ 用数字 $-n_k q_k$。其绝对值至多 $(\beta+1)\varepsilon_m C_m/2\le mC_m$。该层之后剩余绝对值至多 $(\beta+1)\sum_{i<k} L_i+|\rho_u|\le\lambda_k/(10M)$，末余量就是 $\rho_u$。原稿的每层允许区间长小于一，故算法必选这些数字。设已学值的旧回答为 $f_i^0$。旧回答满足

$$
f_u^0=\sum_i n_i f_i^0+e_u,\qquad e_u=\eta\lfloor\rho_u/\eta\rfloor\in\{0,-\eta\}.
$$

最近平面步骤的候选格点 $(n,n\cdot f_J^0)$ 距目标至多 $\sqrt m(\beta+1)+\eta$。乘以已有的 $2^{m+1}$ 近似因子后仍小于 $C_0^{\rm lat}$，所以返回的系数 $n'$ 和余量都通过边界检查。若 $n'\ne n$，取 $d=n'-n$。有 $\|d\|_1\le m(C_0^{\rm lat}+\beta+1)$，且最大非零等级主导，$|d\cdot(-L)|>C_0^{\rm lat}+1$。该严格比较的仿射范数小于 $M$，故 $|d\cdot f_J^0|>C_0^{\rm lat}+1$。另一方面，两种表示的余量之差绝对值至多 $C_0^{\rm lat}+\eta$，矛盾。因此返回的系数恰为 $n$。[逐层唯一数字与旧代理](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L212-L265) · [最近平面接受准则与同型证明](../stage17/compression.md#所有已答值同时保型)

这一族也可改用本轮的投影舍入。候选距离 $D\le\sqrt m(\beta+1)+\eta$ 在未乘网格分母的图格中成立。新方法把这个距离放大到至多 $3D(9/4)^m$。因 $\beta\le2^{m/2}$，有 $3D(9/4)^m\le9\sqrt{m+1}(9\sqrt2/4)^m<C_0^{\rm lat}$。所以中心模恢复取得原舍入格点的小系数，余量检查通过，上述唯一性仍迫使系数为 $n$。缓存尺度不改变旧数字，两种重编码对本族得到相同代理。[本轮投影与模恢复](calibration.md#在固定投影中独立舍入)

记学习集的重编码值为 $b_i$。它们与 $(-L_i)_i$ 同 $M$ 型，而任意母子式的实际重编码值为

$$
f'_u=\sum_{i\in S_u} b_i-b_u A_{\mathbf c}+e_u,\qquad
A_{\mathbf c}=-\sum_i c_i b_i.
$$

所有目标阈值 $A_{\mathbf c}>E$。不同 $\mathbf c$ 的阈值间距严格大于 $2E$。这由真对数上的相应分离比较和同 $M$ 型得到，比较系数一范数至多 $m\beta+2E+1$。由于所有母子式都已证明会被接受，后续任意有理报价可以使用同一组压缩值。可以选取同一个全局需求赋值来解释整个有限历史。这里保留了一维目标块的一个隐藏阈值，但学到的填充块尺度给它提供了 $\beta^m$ 个实际可达的取值。[已答同型与会话内共同延拓](../stage17/compression.md#未见子式统一半径和代表值) · [原稿统一需求赋值](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/calibration.tex#L206-L246)

## 从短基取得的信息量

设 $\delta=p_x-p_y$。目标正行在 $y$ 相对 $x$ 的代理分数差、目标负行在 $x$ 相对 $y$ 的代理分数差都等于 $\delta-A_{\mathbf c}$。改变填充块的任一枢轴或目标块的另一侧枢轴，只给一条余因子行添加共同的对数偏移。直接和在贪心与换列中保持分块。固定本行枢轴和其他行的列，在同一块中换一列时，母因子中的其他块选列未变，重编码的偏移相消。终端基本行的符号取有符号余因子之比，其他块的共同符号也相消。填充块的短表因此只由其自己的报价决定。目标块两条一维行在贪心已取各自最大槽，后续换列不会改动它们。[短基本行及截断](../stage16/basis-calibration.md#写出短基本行与标签) · [双侧共用母子式公式](../stage17/ledger.md#在坐标试删之间共享母矩阵)

| 本笔价差 | 目标块的两个单位行 | 目标标签 $(z_x,z_y)$ |
|---|---|---|
| $\delta<A_{\mathbf c}-E$ | $x+$、$y-$ | $(+,-)$ |
| $\delta>A_{\mathbf c}+E$ | $y+$、$x-$ | $(-,+)$ |

在这两个区域，目标块非主元槽的指数严格低于 $-E$，按输出规则精确写零，主元按基本表规范取一。标签 LP 在该块上直接给出上表。两种 $\sigma$ 的完整短表、完整标签与重启状态相同。首个成功零价也在下侧区域。若刚好问到 $\delta=A_{\mathbf c}$，目标块每行的两个代理分数并列。正行的两个坐标同号恰当 $\sigma=+1$，于是标签分别为 $(+,+)$、$(-,-)$。短表的转折阈值可由内部已读代理相减得到，原 LP 的符号比较也能直接解决这个家族。[原稿的截断规则](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/calibration.tex#L189-L205) · [短盒标签](../stage16/basis-calibration.md#写出短基本行与标签)

令 $K=\beta^m$。固定任意确定性报价规则。在每次成功回复前保留一批仍能同时解释历史的阈值，相应的两种 $\sigma$ 都保留。因为 $[A_{\mathbf c}-E,A_{\mathbf c}+E]$ 两两不交，当前价格至多落入一个保留阈值带。将它去掉，其余候选在阈值带左、右两侧分为两批。回复较大一批的完整短表和标签。若报价前有 $k$ 个候选，报价后至少有 $(k-1)/2$ 个。因此在前 $Q=\log_2 K=m\lfloor m/2\rfloor$ 次新报价之后仍有至少一个候选。把它的任一真实 LP 固定下来，便逐项重现整段选择的真实校准回复。只要两种侧别都存在，任何用完整历史判定目标侧别的规则都无法在该前缀给出保证正确的答案。这个论证同时涵盖短窗口的相容性判定，且允许价格任意跳动。[有限窗口相容性接口](../stage23/feedback.md)

若每次尝试至多用 $q$ 次真实报价，取上述前缀内的 $A=\lfloor Q/q\rfloor$ 次完整尝试。固定一个仍存活的阈值。在两种符号下，全部返价所见的短表和标签都相同，因此返价也相同。目标返价非零的每次恰在一种输入上严格反号，两种符号中有一个使至少半数非零输出严格反号。允许零时，只能将其计为未定侧。一个固定输入即可实现整个错误序列，无需跨尝试更换真电路或需求。

## 适用范围

- 下界使用第二十三轮账本采用的全 $M$ 型压缩及其短基接口，并规定每次初始重启后继续询问零价直至首次成功。若允许在初始重启后改价，本页尚未给出相同的铺垫。早期重启都发生在填充块，不计入 $\Omega(N^4)$ 个成功回复。任何能读原矩阵、母子式代理或内部请求结果的办法均超出这一信息模型。对分离的填充块可用另一种压缩，对目标块可用原矩阵的一次符号测试。[分离子式的替代压缩](../stage21/radius.md#由匹配直接回答所有子式)
- 固定目标的两条可能见证都只有两个坐标，需求差也只有一维。这排除了仅用目标支撑大小、目标块秩或几何维数来界定隐藏阈值查询次数的论证。下界的 $N^4$ 来自 $\Theta(N^2)$ 个已学尺度的短组合数，属于该反馈接口和指定压缩的组合结果。
- 对每次最多 $\operatorname{polylog}(N)$ 笔真实校准的策略，反号尝试下界为 $\widetilde\Omega(N^4)$。第二十三轮整树根的对数次探测仍会递归发出大量真实报价，可能在一次尝试中询问足够多的区分价。实际整树的 $\Omega(N^4)$ 次反号重跑仍需分析具体定价、平局和支付规则。[完整时期的报价数](../stage23/rates.md)

## 复核范围

复跑第二十一轮原程序的 512 个匹配图、16 个零价符号表和 108,545 个有界型测试，以及第二十三轮 1,050 个窗口相容性测试和五条真实二维轨迹。另以 $m=4$ 的整数进位代理调用现有最近平面重编码器，精确核对 1,536 个含目标系数及填充余量的组合、256 个完全分离的压缩阈值和六种目标短表标签。上述冷启动大族及其查询界由本页证明给出，小规模检查没有把所选巨大二进幂实例物化成显式有理输入。[匹配、实际零价与分型检查](../stage21/radius_checks.py) · [窗口与二维轨迹](../stage23/feedback.py) · [最近平面实现](../stage17/check_compress.py) · [1,536 个组合和阈值带复算](side_checks.py)
