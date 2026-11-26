# 第十三轮　用一个 LP 最优值编码矩阵乘法，哪里会卡住

第十一轮的输入族已有二次上界。为了寻找超二次下界，本轮检验另一种标量目标 $\operatorname{tr}(UVW)$。形式上，对 $W_{ji}$ 求偏导就是 $(UV)_{ij}$。Baur–Strassen 定理表明，在算术直线程序模型中，可以用原程序算术成本的常数倍同时计算一阶偏导。这给出一个值得检验的归约设想：以低成本把三个矩阵编码进一个小 LP，使其最优值恰等于这个迹。本轮证明了这种编码中一个具体障碍。[Baur 与 Strassen，1983](https://www.sciencedirect.com/science/article/pii/030439758390110X)

## 双侧矩阵块的数量下界

固定 $U,V$ 和 $d\times d$ 的可变矩阵 $W$。考虑任意约束数、变量数的普通最大化 LP，右端 $b$ 和目标 $c$ 均与 $W$ 无关，约束矩阵形如

$$
A(W)=A_0+\sum_{\ell=1}^{k} P_\ell W Q_\ell,\qquad A(W)x\le b.
$$

其中 $P_\ell,Q_\ell$ 可为任意固定的适配尺寸矩阵。若在某个 $W_0$ 的开邻域上，最优值恰好是常数加 $\operatorname{tr}(W)$，则 **$k\ge d$**。若目标是常数加 $\operatorname{tr}(UVW)$，只要固定的 $UV$ 可逆，同一界仍成立。因此直接嵌入一次、或嵌入任何与 $d$ 无关的常数次，都无法在这种表示中实现完整的乘积迹。[一般障碍](../../lean/LPBounds/TraceBarrier.lean) · [可逆权重版本](../../lean/LPBounds/TraceExact.lean)

取 $W_0$ 处的任一最优解 $x_0$。若 $k<d$，向量 $Q_1x_0,\ldots,Q_kx_0$ 有一个非零公共正交向量 $w$。令 $D=ww^\top$，则每个 $DQ_\ell x_0=0$，但 $\operatorname{tr}(D)=\sum_i w_i^2>0$。把矩阵改成 $W_0-tD$，其中 $t>0$ 足够小，则旧解在每一条约束上的左端完全相同，仍然可行。它的目标值也相同，故新的最大值至少为旧值。所要求的迹却严格下降，矛盾。整个证明只需基点有一个达到最优值的可行解，允许退化、多重最优解和活跃约束改变。[正迹扰动引理](../../lean/LPBounds/TraceDirection.lean)

## 这个界恰好度量了什么

对 $\operatorname{tr}(W)$ 本身，$d$ 个双侧块就够了。用第 $i$ 个块选取 $W_{ii}$，求和放入第三条约束，取变量 $(t,z)$：

$$
\max z,\qquad t\le1,\quad -t\le-1,\quad z-\operatorname{tr}(W)t\le0.
$$

在任意实矩阵上最优值都是迹。Lean 对两个变量、三个不等式的构造，以及实际所需块数的最小值 $d$ 均给出证明。这个例子也说明为什么块数无法直接换算成约束数、变量数、求解器乘除次数或超二次运行时间。[精确最小块数](../../lean/LPBounds/TraceExact.lean)

下一步有两条性质不同的路线。继续研究单个最优值时，应优先检验更一般的系数编码、目标或右端对输入的依赖，并计算编码本身的成本。转向校准接口时，第八轮已能从**完整精确校准行**恢复矩阵乘积，剩下的实质问题是能否把恢复步骤接到所有通用求解器必须返回的输出。现阶段，一般精确 LP 的无条件乘除下界仍是本仓库在平衡维数上证明的二次量级。[第八轮的校准接口归约](../stage8/calibration.md) · [实际 LP 的有理困难输入](../stage12/README.md)

从仓库根目录执行 `python3 lean/verify.py LPBounds.TraceExact`，可重放全部三份项目模块并检查定理的公理依赖。[本轮验证记录](verification.json)
