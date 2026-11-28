# 单参数幂表上的精确线性规划

若标准型 LP 的增广表能写成 $0$ 或 $\pm t^e$，其中 $t>0$、$e\in\mathbb Z$、$|e|\le N^2$，则可在两种原数计费模型下用 $\widetilde O(N^{24})$ 确定性求出原数最优、不可行或无界证书。即使 $t$ 恰为代数根也成立。算法在开市场前完成。若给定的是一个已归一化的齐次母基本表，同一算法以 $\widetilde O(N^{24})$ 给出该子问题的指定坐标侧别与原数非负电路。如果原 LP 的常数个完整齐次归约都能识别出这种母表，整个 LP 同样达到上述指数。[之前的支撑回填](../stage15/basis-recovery.md) · [正对角缩放与原证书换回](../stage22/reachable.md#输入尺度任意基本圈有理数较短的冷证书)

## 数据识别与三种证书

设原标准型为 $\min c^\top x$、$Ax=b$、$x\ge0$。$N=m+n+2$。允许先用正的行、列因子归一化增广矩阵 $[A\ b;c^\top\ 0]$，包括目标行与右端列上的因子。可用固定生成林实施这一步，原 LP 证书按第二十二轮的公式逆变换。若只有归一化的母表 $[I\mid G]$，对正侧使用 $w_{\rm nonbasic}=G^\top w_{\rm basic}$，对余空间使用 $w_{\rm basic}=-G w_{\rm nonbasic}$，分别加 $w\ge0$ 和指定分量等于 1。[生成树及目标、原始和对偶缩放](../stage22/reachable.md#输入尺度任意基本圈有理数较短的冷证书)

符号和指数均可用原数等式识别。设容许的指数界为整数 $E\le N^2$。若条目幅值全在 $\{0,1\}$，直接取 $t=1$。否则任选一个不为 $0,1$ 的幅值，将它或其倒数记为 $a>1$。枚举 $r=1,\ldots,E$。给定 $r$，对每个正幅值 $z$，在 $e\in[-E,E]\cap\mathbb Z$ 中二分是否有 $z^r=a^e$。若全部通过，对应同一个正参数 $t=a^{1/r}$。真输入如用小于一的参数，可以先反转参数与指数，故承诺类必有一个 $r$ 通过。后文只需比较 $t$ 与正的短有理数 $s$，等价于比较 $a$ 与 $s^r$。原数回填直接读取原矩阵条目。整个过程无需计算 $a^{1/r}$。幂的整数指数至多 $E$，识别耗 $\widetilde O(EN^2)$ 次原标量步骤，涵盖使用整数对的有理高度。[原稿的两种原数高度约定](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L227-L295)

每类证书用一次标准非负等式系统 $Dz=g,z\ge0$ 表示。下式 $y=y^+-y^-$，$y^+,y^-$ 分别非负。表中的其余未知量也非负。

| 原 LP 结果 | 非负等式系统 |
|---|---|
| 不可行 | $A^\top y-s=0$，$b^\top y=-1$ |
| 无界 | $Ax=b$，$Ad=0$，$c^\top d=-1$ |
| 最优值有限 | $Ax=\theta b$，$A^\top y+s=\theta c$，$c^\top x=b^\top y$，$x+s-u=\mathbf1$，$\theta-v=1$ |

第三行用严格互补的最优对同时缩放得到可行点。任何返回解除以 $\theta\ge1$ 给原始、对偶最优对，互补性由零间隙和 $x,s\ge0$ 推得。第一行与原始可行性矛盾，第二行给出沿 $d$ 目标以单位速度下降的可行射线。因此恰一行可行。所有系统及其任意列限制的归一 Farkas 系统都由 $0,\pm1$ 和原条目及其反号组成，无需把原条目相加。设 $K=8N$，它覆盖这些系统及其增广右端所有行数和列数。[原稿的择一、无界和严格互补归约](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L159-L210) · [按独立支撑回填的判据](../stage15/basis-recovery.md#任意秩下的支撑恢复)

## 统一多项式族与两种直接替换

令 $E$ 至少为 1，$D_0=2KE$，$h=K\lceil\log_2(2K)\rceil+4$，$H=2^h$。任一 $k$ 阶子式乘正因子 $t^{kE}$ 后是整数多项式 $P(t)$，其中 $\deg P\le D_0$、$\|P\|_1\le k!\le H$。这里 $\|P\|_1$ 是系数绝对值之和，行列式展开各项都是系数为 $\pm1$ 的单项式。分析使用这组全部有界多项式的根，算法无需列出它们。

- 取 $U=2^{h+2}$。若 $t\ge U$，每个非零 $P$ 都由其最高非零项定号，用 $U$ 替换 $t$。低于 $U^{-1}$ 时反转参数与指数再用同一结论。
- 取 $\delta_1=2^{-(h+D_0+2)}$。展开 $P(1+z)$，其系数一范数至多 $H2^{D_0}$。若 $0<|z|\le\delta_1$，最低非零项 $a_kz^k$ 严格支配尾项之和，后者至多 $H2^{D_0}|z|^{k+1}$。可用 $1+\operatorname{sgn}(t-1)\delta_1$ 替换。若 $t=1$，直接用 1，并保留此点的全部零子式。

这些替换保持全部相关子式三值符号，随后可直接用短 LP 支撑回填。其余取值落在 $[U^{-1},U]$ 内。

## 两份短有理表覆盖所有非根输入

记 $\mathcal M(P)$ 为 Mahler measure。它可乘，非零整数多项式的 measure 至少一，且 $\mathcal M(P)\le\|P\|_1$。对任意两个允许多项式 $P,Q$，取 $PQ$ 的整系数无平方因子部分 $S$，保留每个不同复根一次。$S$ 是 $PQ$ 的整系数因子，故 $\deg S\le2D_0$、$\mathcal M(S)\le H^2$。对两个不同根 $\alpha,\beta$，在 Vandermonde 行列式中用两行之差除以 $\alpha-\beta$ 替换较大幅值根的一行。该行的第 $j$ 个非零项至多 $j\max(1,|\beta|)^{j-1}$。Hadamard 界与整数判别式给出 $|\alpha-\beta|\ge d^{-(d+2)/2}\mathcal M(S)^{-(d-1)}$，$d=\deg S$。取

$$
s_{\rm sep}=8(D_0+1)\bigl(h+\lceil\log_2(2D_0+2)\rceil+1\bigr)
$$

即可统一保证任意两个不同候选根的距离大于 $2^{-s_{\rm sep}}$。同一多项式的两根可取 $Q=P$。该证明也覆盖有重根的输入多项式。[Mahler 估计与整数根分离](https://people.dm.unipi.it/gianni/TC%26C/Mignotte.pdf)

用 $B=s_{\rm sep}+h+5$ 位小数二分 $j=\lfloor 2^Bt\rfloor$，取左右候选 $t_-=2^{-B}(j-1)$、$t_+=2^{-B}(j+1)$。两者为正，严格包住 $t$，闭区间内至多有一个候选根。分别在短有理候选表中求三类证书之一的顶点。只把该证书的正支撑和可逆行指标带回原数，检查原回填的等式和非负性。出现任一有效证书即可返回。若 $t$ 本身不在候选根上，两个闭半区间 $[t_-,t]$、$[t,t_+]$ 中至少有一个不包含根，故这一端和 $t$ 的所有相关子式符号一致。原数回填必可通过。若两份证书均失败，据此已知 $t$ 是这组有界整数多项式中某个非零多项式的根。端点恰落在其他根上也符合以上论证。[短顶点的原数支撑恢复](../stage15/basis-recovery.md#任意秩下的支撑恢复)

## 恰在根上的原数可行性与回填

令 $A_0$ 为 $t$ 的本原整系数最小多项式，次数 $d\le D_0$。它整除一个已有界的非零多项式，故 $\mathcal M(A_0)\le H$。对任一允许多项式 $P$，若 $P(t)\ne0$，则 $\operatorname{Res}(A_0,P)$ 是非零整数。对其余共轭根 $t_j$ 逐项用 $|P(t_j)|\le H\max(1,|t_j|)^{\deg P}$，得到

$$
1\le |\operatorname{Res}(A_0,P)|\le |P(t)|H^{d-1}\mathcal M(A_0)^{\deg P},\qquad
|P(t)|\ge H^{-(2D_0-1)}.
$$

因此设 $s_{\rm det}=4(D_0+1)(h+2)$，结合 $t\in[U^{-1},U]$ 及 $t^{kE}\det=P(t)$，所有非零相关行列式的幅值都在 $[2^{-s_{\rm det}},2^{s_{\rm det}}]$。原子式为零时无需识别其多项式或最小多项式。界成立的前提仅是两个端点回填均失败。[Mahler measure 与整多项式因子](https://people.dm.unipi.it/gianni/TC%26C/Mignotte.pdf)

令 $X=2^{2s_{\rm det}+2}$，$\bar K$ 为不小于 $K$ 的最小二次幂。对任一待测系统 $Dz=g,z\ge0$，包括之后删列得到的系统，若可行则有一个独立正支撑。克拉默比分子、分母用上述界，给出一份 $0\le z\le X$ 的解。若不可行，则它的归一 Farkas 系统有一份 $D^\top y\ge0$、$g^\top y=-1$ 的解，$\|y\|_\infty\le X$，理由相同。于是对任意 $z\ge0$ 都有

$$
1\le y^\top(Dz-g)\le KX\|Dz-g\|_\infty.
$$

令 $\rho=(8\bar K X)^{-1}$、$\delta=(64\bar K^2 X^2)^{-1}$。把 $D,g$ 向误差至多 $\delta$ 的共同 dyadic 网格舍入为 $\widetilde D,\widetilde g$。只在短数据上测

$$0\le z\le X,\qquad |\widetilde D z-\widetilde g|_\infty\le\rho.$$

整个盒内原残差和短残差至多相差 $(KX+1)\delta\le\rho/4$。真实可行情形下的有界解因此通过。真实不可行时，任何通过的点会有原残差小于 $2\rho<1/(KX)$，矛盾。这样得到原系统的精确可行性答案。对可行一行顺序试删列，只有仍可行才保留删除。可行性对列增加单调，终态是极小可行列集。其列必须独立，否则可沿非零列核方向走到至少一个坐标为零仍非负。最后只在原矩阵上用克拉默回填一次，并逐项验证原证书。[原数等式证书](../stage15/basis-recovery.md#任意秩下的支撑恢复) · [原稿行列式位长](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L259-L295)

### 一个完整齐次空间中的电路回填

以全部物理坐标 $w$ 为变量，把 $w\in C$ 或 $w\in C^\perp$ 写成上面的母表等式，连同 $w_i=1$ 和 $w\ge0$ 组成两套短可行性问题。其一在真正参数处可行。端点路径用相应问题的极点回填，已选列在增广了 $w_i=1$ 的矩阵上独立。于是限制在这些列的原齐次空间至多一维。原数回填一旦通过，就直接恢复了非负电路。恰根路径也在同一份母表写出的系统中只限制变量列，利用根上间隙试删并回填。它的 $O(N)$ 次内部判定仍用根上一次 $18$ 次方的短 LP。由于指定坐标已归一为 1，根上极小可行支撑同样给一维原空间。

固定稿求原 LP 只需要常数个完整齐次空间，分别对应原始可行性、严格改善方向与原始对偶联合最优。若这些完整空间的归一母表都通过识别，逐个直接恢复电路即可。将本算法当作一次只给侧别的黑盒并另做 $O(N)$ 次外部试删，也有 $\widetilde O(N^{25})$ 的保守全程界。[原稿的完整齐次归约](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L159-L210)

## 两种模型的费用和验证范围

识别、二分和舍入只比较原数与显式短有理数或其至多 $E$ 次幂。生成短常数时逐位放入原数寄存器，每次二分按当前短整数重新构造比较数。固定阶段的行列式、克拉默回填和正缩放乘积都满足原有理高度，即使输入以未约分整数对给出。短 LP 完全按位计费。

- $E\le N^2$ 时，$B,s_{\rm det}=\widetilde O(N^4)$。在有理端点 $s=u/v$，所有证书表及右端都有公共分母 $(uv)^E$。短整数化后每个条目为 $\widetilde O(N^6)$ 位，故 Vaidya 的行列式参数为 $L=\widetilde O(N^7)$。沿用第十五轮的朴素计费 $\widetilde O(N^3L^3)$，常数次短 LP 得 $\widetilde O(N^{24})$。最高次项支配与 Taylor 支配两个直接分支分别只需 $\widetilde O(N^{15})$ 与 $\widetilde O(N^{21})$。[短 LP 位操作账](../stage15/basis-recovery.md#运算次数) · [Vaidya 原始定理](https://lic225.github.io/vaidya/LP_MP90.pdf)
- 根分支的盒界、容差与每个短数系数都是 $\widetilde O(N^4)$ 位，且每行直接共用一个 dyadic 分母。$L=\widetilde O(N^5)$，每次短 LP 用 $\widetilde O(N^{18})$ 位操作，至多 $O(N)$ 次试删给 $\widetilde O(N^{19})$。取数、符号核验和原矩阵固定层数回填均在次要项内。全程最坏项来自启用根分支之前的短端点测试。

运行 `python3 -B research/stage28/univariate.py`。程序用 JSON 输出精确复算结果。三份 LP 恰在黄金比例处分别不可行、无界和有限最优，两个短端点的证书都在原数上失败，根上子程序随后在实际二次代数域中恢复证书。另复核距根小于 $2^{-900}$ 的六份有理实例，以及最高次项或 Taylor 支配的 136 个子式符号。固定测试用精确有理的 Phase I 单纯形复算短可行性，渐近界启用上述 Vaidya 子程序。[复算](univariate.py)
