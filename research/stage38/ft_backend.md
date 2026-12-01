# 一个真正可调用的线性符号压缩后端

本页补齐 apex 分块压缩的统一后端。它实现固定原稿 `compression.tex` 的 `peel` 与 `ft` 引理，并非新的 Frank–Tardos 算法。新增工作是将它接到实际矩阵参数，提供精确参考实现、原数计费和独立复核。[原稿构造](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex) · [Frank–Tardos 1987](https://doi.org/10.1007/BF02579200)

## 1. 接口和实现范围

输入 $w\in\mathbb Q^m$ 与整数 $M\ge1$，返回 $z\in\mathbb Z^m$，使

$$
\operatorname{sign}(b^{\mathsf T}w)=\operatorname{sign}(b^{\mathsf T}z)
\qquad\text{对所有 }b\in\mathbb Z^m,\ \|b\|_1\le M.
$$

程序不枚举这些 $b$。在 apex 接口中，$w=(1,\gamma_1,\ldots,\gamma_k)$、$M=m=k+1$。单位坐标测试也被保留，所以全部输出坐标严格为正，可以用 $z_i/z_0$ 生成真正的短矩阵。

```python
from research.stage38.ft_compression import compress_signs, ft_backend
from research.stage38.cycle_compression import compress_blocks

z = compress_signs(w, radius=M)
short_H, records = compress_blocks(original_H, backend=ft_backend)
```

代码只依赖 Python 标准库，使用 `Fraction` 和精确整数。数学构造在原稿精确实标量模型中同样成立；Python 参考接口接受有理数，不声称能存储任意实数。

## 2. 只把短整数送入 LLL

取

$$
\epsilon=\frac1{2M},\qquad
C=2^{m(m+1)}(4M)^{m+1},\qquad
D=2^{\operatorname{bitlength}(8MC)},\qquad S=DC.
$$

在当前非零余量 $r$ 上，令 $X=\|r\|_\infty>0$。用短整数区间 $[-D,D+1)$ 上的二分，找到整数 $n_i$ 满足

$$n_i/D\le r_i/X<(n_i+1)/D.$$

每次比较的是 $D r_i$ 与 $Xk$；没有对原数调用 floor，也不按原输入的 bit length 选择循环次数。每个坐标至多 `grid_bits+2` 次比较。

将下列整数行作为格基：

$$
A=\begin{pmatrix}S I_m&0\\Cn^{\mathsf T}&D\end{pmatrix}.
$$

除以 $S$ 后，格的行列式为 $1/C$。标准 $\delta=3/4$ LLL 给出非零格向量 $v$，满足

$$
\|v\|_2/S\le2^{m/4}C^{-1/(m+1)}
=2^{-3m/4}/(4M)\le1/(4M).
$$

代码的 LLL 是 size reduction 和 Lovász swap 的直接精确版本，每次修改后重算 Gram–Schmidt。它另外核验全部 size 条件、Lovász 条件、整数基变换和上述所需范数界。**这些逐实例验收不代替 LLL 的一般终止与位复杂度定理。** 该一般保证来自经典 LLL 分析；送入它的整数高度仅为 $O(m^2+m\log(M+1))$。[LLL 原论文](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf)

第一版调用环境内 SymPy 1.14 的 LLL，在一份短格上触发其内部 size-reduction 断言；没有忽略该断言或使用其输出。最终交付已完全移除此依赖，改用上述标准精确参考例程。

## 3. 一轮至少永久消去一个坐标

格成员关系给出

$$q=v_{m+1}/D\in\mathbb Z,\qquad z_i=(q n_i C-v_i)/S\in\mathbb Z.$$

若 $q=0$，非零向量的前 $m$ 项含非零 $S$ 整数倍，与短向量范数矛盾。翻转符号后 $1\le q\le C$。由 $D>8MC$ 和范数界，

$$
\left|q r_i/X-z_i\right|
\le q/D+|v_i|/S
<3/(8M)<\epsilon.
$$

因此 $|z_i|\le q$。原零坐标的 digit 必为零；取 $|r_j|=X$ 的坐标，$q r_j/X=\pm q$ 是整数，误差小于一迫使 $z_j=\pm q$。令 $\lambda=X/q$，更新 $r\leftarrow r-\lambda z$ 后，这个坐标精确归零，旧零不复活，且

$$\|r\|_\infty\le\epsilon\lambda.$$

所以至多 $m$ 轮结束。二分循环本身的原数比较次数至多

$$m^2(\texttt{grid\_bits}+2),$$

前置条件、归一化后验检查、求最大幅值和更新余量另增加维数多项式次数，均须计入。这里不是只统计对外 sign queries；短 LLL、控制、构造输出和这些内部验算也都是该算法的工作。这些次数界独立于原有理分子、分母的位长。

## 4. 精确保留符号，包括零

令产生的整数 digits 为 $z_1,\ldots,z_p$，对应正尺度为 $\lambda_j$。对任一允许的整数 $b$，如果首个非零 $b^{\mathsf T}z_j$ 出现在第 $j$ 轮，其绝对值至少一；该轮后余量对该形式的影响至多

$$M\epsilon\lambda_j=\lambda_j/2.$$

因此原形式的符号由这个首个非零 digit 决定。若全部 digit 形式为零，最终余量又为零，则原形式严格为零。

取 $B=2CM+1$，返回

$$\overline w=\sum_{j=1}^{p} B^{p-j}z_j.$$

因为每个 $|b^{\mathsf T}z_j|\le CM$，后续全部位权的几何和严格小于首个非零位权的一半，输出形式具有相同符号。每项输出位长为

$$O\big(m^3+m^2\log(M+1)\big).$$

`FTCompression.lean` 的四条新定理形式化了余量到整数线性形式的误差界，以及非零整数 digit 在正尺度下支配残差的正、负和合并符号结论。完整 LLL、peeling 程序与总运行时间仍由本页及引用定理承担。

## 5. 原有理高度也有单独账本

不能从“只有多项式次四则运算”直接推断中间有理高度为多项式。这里可以明确维护共同分母。设 $r_i=n_i/E$、$X=\sigma n_k/E$，则更新等价于

$$n'_i=q n_i-\sigma z_i n_k,\qquad E'=qE.$$

每轮至多乘入 $C$，分子最多再增长一个 $2C$ 因子。最多 $m$ 轮只增加 $O(m\log C)$ 高度。初始各坐标可以先取分母乘积，位长至多原输入总位长。森林规范与最终原基回代也有原路径和子式高度界。

Python 的 `Fraction` 实际运算仍支付原数位成本；这份程序展示的是精确标量算法，并没有把原输入读写或长整数运算宣称为与位长无关。使用显式未约分整数对也可按上述递推实现。

## 6. 已执行的验证及剩余边界

`python3 -B research/stage38/ft_compression.py` 验证 42 份向量，对小维数枚举全部允许整数形式，得到 4,970 次符号核验，其中 176 个为真零；包含 $2^{2048}$ 幅值和 $2^{-220}$ 级相消扰动。另将统一后端用于具有 3、4、5 条非树边的实际 apex 矩阵，核验 1,246 个全部方子式。

`check_lp_transfer.py` 将同一后端用于 39 个实际增广 LP：18 个有限最优、17 个不可行、4 个无界，均按短基索引在原系数上重新恢复并验证证书。该脚本的短求解器采用枚举基，仅作小规模正确性检验；一般强多项式构造在短矩阵上调用经典多项式 LP 算法。

本页完成了统一压缩后端，没有完成一般矩阵的同尺寸全子式保号压缩，也没有证明新的通用 LP 指数。[压缩检查](ft_compression_checks.json) · [原 LP 证书](lp_transfer_checks.json) · [块结构证明](cycle_compression.md)
