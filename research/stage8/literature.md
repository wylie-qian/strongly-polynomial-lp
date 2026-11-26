# 第八轮文献核对

核对日期为 2026 年 11 月 26 日。OpenAI 原文固定到 `openai/math@92b516ef8e2abf66c3db7aa31438d3010bc7956f`，与第七轮研究包一致。

## 一般显式 LP 的基准

OpenAI 的 2026-11-24 预印本给出一般显式 LP 的确定性强多项式算法。输入为逐项给出的实数矩阵与向量 $A,b,c$。顺序模型按次计标量加、减、乘、除、比较与复制，对索引和显式位串操作按位计费。主定理给出的步数是约束数、变量数的多项式。有理输入还要求中间数位长是完整二进制输入长度的多项式。因此一个针对所有显式 LP 算法的下界，需要在同一模型中与这一上界同时成立。原文把有限最优、无界、不可行三种输出分别写为原对偶证书、可行点与改进射线、稀疏 Farkas 证书。[原文 Introduction 与主定理](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/introduction.tex)

作者的 Lean 范围说明具体到至少一个变量和一条约束的有理 LP、固定的有理 RAM 程序、指令数及存储有理数位长界。最优情形的形式化输出为目标值相等的原对偶解。任意实数系数和严格互补的表述见论文主定理。本轮核对了声明与范围，未独立重编官方证明。[官方形式化范围](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/docs/380.md)

## 极值价格的查询次数

OpenAI 定义的每次查询可以选择一个有理价格向量，返回全部 $N$ 个坐标上的符号。一个需求假设若在历史上保持相容，每次非负最大剩余的**所有并列槽位**都必须收到正确符号。最终必须同时满足所有相容假设。允许每个假设持有一个显式专家时，原文已证明 $O(N\log(R+1))$ 次标签查询足够，代价是可能维护指数多的专家。可高效执行的四槽递归给出 $O(N^{60}\log(NR+1))$ 探测上界。后一指数同时反映实现约束和给定递归的分析，把它当成抽象标签查询的必要指数会与前一构造冲突。[原文价格定义、逐假设专家与递归计费](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/prices.tex)

相邻的原始工作是 Chen、Li、Yannakakis 的收缩映射不动点查询算法。2025-08-11 修订版把上界改为 $O(k\log(1/\epsilon))$，并在结尾写明当时只知道一维已有的 $\Omega(\log(1/\epsilon))$ 一般下界。它查询映射值 $f(x)$，目标为找近似不动点。OpenAI 的极值标签只返回符号，且成功条件由整个历史的相容假设决定。把前者下界移到后者，需要给出从每次标签响应到模拟查询的归约，并验证输出精度与所有并列约束。本轮检索的原始文献中未见直接针对 OpenAI 这一定义、证明独立维数因子的已有定理。[ECCC 版本记录](https://eccc.weizmann.ac.il/report/2024/057/) · [修订论文末节](https://eccc.weizmann.ac.il/report/2024/057/revision/1/download/)

## 与市场和共同提升的对应

原文市场在每次探测中求加权凸分段线性函数的全局最优价格。实现以至多五个整数猜测为一组，按历史上选项比较结果细分这些组，计算每组的专家数和猜测值之和，再为函数的上图构造分离 oracle，再用位多项式椭球算法求字典序最先的最优点。因此市场的首事件更新步数、目标函数斜率变化次数、外层价格标签查询数分别计量不同操作。要把某个任意专家市场的慢例转到原专家池，还须实现其财富、阈值和历史。[原文专家清单、财富更新、分组计数与全局最小化](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/prices.tex)

在首次可行性检查中，$m$ 条约束给出 $N=m+1$ 个齐次松弛坐标。核对参数时可沿原文三个位置回溯。标签测试取 $P=10000N^2$，并在校准重启后重开价格搜索。校准取 $E=P+6$、$2^K\ge(N+1)((E+5)2^E)^{N+1}$ 和 $R=4F$。压缩构造以 $1/\eta\ge4D\,2^K$ 作为网格分母，给出计算统一上界 $F$ 的具体公式。故分析保留原始专家池的逐事件替换时，可以使用原文选定的 $R$，并与实际实例实现某个更小需求范围的情形区分。[LP 齐次化、标签与重启](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex) · [校准参数](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/calibration.tex) · [压缩网格与统一上界](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex)

共同提升要让一次查询的同一套价格同时解释所有相关余子式行，包括算法未访问的行。原文通过有限精度的归一化坐标及投影可行性保证这一点。若改用显式边标签校验，沿环的乘积约束有经典先例。Zaslavsky 的增益图以路径方向决定乘积，对反向边取逆，环积为单位元即平衡。这解释了循环障碍的代数来源。要从边查询下界转到真实校准，还须证明每个难例的标签可由同一矩阵的子式产生，并界定算法能否直接读矩阵、检测多个环或使用其他比较。[OpenAI 校准和共同提升](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/calibration.tex) · [Zaslavsky, 1989，§5](https://people.math.binghamton.edu/zaslav/Tpapers/bg1.jctb1989.pdf)

## 其他可对照的下界

| 结果 | 计量对象 | 对本项目的含义 |
|---|---|---|
| Goodman、Pollack、Sturmfels，1989 | 同时实现全部三点定向的平面点配置所需整数网格。最坏情形的网格边长为双指数 | 限制完整保存 order type 的全局坐标实现。校准只需特定查询的有限精度比较，须另外建立归约。[STOC 原文摘要](https://dl.acm.org/doi/10.1145/73007.73046) |
| Allamigeon、Gaubert、Vandame，2022 | 对论文所定义的自协调障碍中心路径跟踪法，构造 $n$ 维、$2n$ 条约束的例子，迭代数为 $\Omega(2^n)$ | 几何折线穿越次数能给具体运动规则建立下界。价格算法使用另一个目标、另一种允许步，因此需有自身的路径证明。[作者预印本](https://arxiv.org/abs/2201.02186) |
| OpenAI，2026-11-24，伴随预印本 | 简单有理多胞体两个顶点之间的最短边路径可超多项式。预先给定允许跨越的面维数为正的次多项式函数时，亦有相应例族 | 该结论限制从指定顶点开始、沿允许面移动的算法。显式不等式输入允许算法直接构造证书。[伴随论文说明及形式化入口](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/README.md) |

以上核对定位已有结果与各接口之间的关系。第八轮针对特定更新或查询规则给出的推导应按本仓库的命题、证明与实例引用。文献检索范围不足以确定全球优先权。
