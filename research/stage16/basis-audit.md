# 通用 LP 校准换列的独立核验

对任意 LP 的配对空间 \(W=C\times C^\perp\)，在同一报价下用代理余子式选择基，可把标签测试需要的短基逐项精度从原稿所用的 \(10\,000N^2\) 位降至 \(O(\log(2N))\) 位。代价是每个报价至多 \(O(N^3\log(2N))\) 次子式代理请求。这里只替换标签测试使用的基。局部最大体积换列与强秩揭示分解已有研究，本节证明的是原稿允许截断、可以重启的代理足以执行这类换列。[Gu 与 Eisenstat，1996](https://doi.org/10.1137/0917055) · [原稿的代理与共同提升](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/calibration.tex#L117-L187)

## 每次选择余子式行的最大槽

固定一次报价 \(p\)。先使用原文的逐行贪心得到列基 \(T_0\)。对当前列基 \(T\) 的每个列 \(i\)，把 \(T\setminus\{i\}\) 依固定顺序作为前缀，用全部 \(r\) 行形成余子式向量 \(c\)。请求所有非零 \(c_s\) 的代理，取

\[
 k\in\arg\max_{s:c_s\ne0}\rho_s(f,p),\qquad
 \rho_s(f,p)=f_{u(s)}-h_s p_{j(s)} .
\]

若 \(\rho_k-\rho_i>1\)，用 \(k\) 换出 \(i\)，重新扫描。若全部 \(i\) 均未触发换列就停止。为什么一定要比较行顶，可以直接从一个余子式行看出。取该行的三个代理分数 \(0,-E-4,-E-2\)。仅按这行的截断证书，真实归一对数取 \(0,-E-2,-E-7\) 也合格。第二槽换到第三槽的代理改善为 2，证书容许的真实变化却为 \(-5\)。这个例子检验一行证书的逻辑强度；换到第一槽时，两种数据都会给出所需进展。[原稿的截断分支及误差式](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/calibration.tex#L142-L187)

设 \(e=2^{-E}\)。对任意已经成功接受的有限换列前缀，取压缩定理保证的共同代理延拓 \(f\)。在当次固定价格下，对这个 \(f\) 取一次覆盖所有余子式行的真实缩放 \(D\)。每次选最大槽前已经读到整行的非零代理，历次选取的最大槽在该延拓上仍有效。记 \(w=\rho_i-\rho_k<-1\)。若 \(w\ge-E\)，则 \(\log_2|(cD)_i/(cD)_k|\le w+3e\)。若 \(w<-E\)，则该真对数至多 \(-E+2e\)。因此每步使真实已缩放基子式的绝对值至少乘上 \(2^{1-3e}\)。两基子式相共有的 \(r-1\) 个列因子恰好相消。

贪心阶段在同一个 \(D\) 下给出真实行基 \(G\)。其每个元素的绝对值至多 2，且 \(G_{T_0}\) 三角、对角绝对值为 1。因此任意列基 \(U\) 相对于 \(T_0\) 的行列式绝对值之比为 \(|\det G_U|\)，由 Hadamard 不等式至多 \((2\sqrt r)^r\)。当 \(r\ge1\)，每个尝试报价的成功换列数 \(k\) 都满足

\[
 k(1-3e)\le r(1+\tfrac12\log_2 r).
\]

即使下一次请求立即引发重启，这个前缀界仍成立。单次扫描至多访问 \(r\) 个余子式行，每行至多 \(2N\) 项；把最后一次成功或中断的扫描也计入上述总数。所有代理请求均作用于同一个压缩器，失败后由原算法扩大已知子式集合、重新开始价格搜索。判零、判号仍使用原输入上受控高度的行列式例程。[原稿的贪心初始基](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/calibration.tex#L189-L245) · [原稿的重启收费](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L245-L263)

在终止列基上输出基本比值时，所有项仍以**代理最大槽** \(k\) 作共同基准。记 \(X_s=2^{\rho_s-\rho_k}\)、\(A_s=|(cD)_s/(cD)_k|\)，取有理 \(x_s\) 使 \(|x_s-X_s|\le e\)。原文给出 \(|A_s-X_s|\le8e\)，停止条件给出 \(X_i\ge1/2\)。取 \(e\le1/64\) 时，\(A_i\ge3/8\)、\(x_i\ge31/64\)、\(A_s/A_i\le3\)，所以

\[
\left|\frac{x_s}{x_i}-\frac{A_s}{A_i}\right|
\le \frac{|x_s-A_s|+(A_s/A_i)|A_i-x_i|}{x_i}<75e .
\]

把基列按单位矩阵填入，取 \(E=P+8\)，真实单位向量的基列坐标正好是展开系数，从而可将原测试的系数盒缩至 \(\|\xi\|_\infty\le1\)。完整的中点分离及输出精度充分性见[校准构造](basis-calibration.md)与[原稿的 LP 定侧证明](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex#L94-L157)。

## 单凭逐项误差，标签测试确实需要对数精度

取偶数 \(m\ge2\)，\(N=m+2\)。令前一半的 \(a_i=1/2\)，后一半 \(a_i=-1/2\)。在最后两个坐标 \(t,u\) 上规定

\[
C=\left\{(\xi_1,\ldots,\xi_m,\ \sum_i a_i\xi_i,\ -\sum_i a_i\xi_i):\ \xi\in\mathbb R^m\right\}.
\]

在任一非负向量中，\(t,u\) 两项必须同时为零。正交补有非负电路 \(e_t+e_u\)：它属于正交补，而 \(e_t\) 和 \(e_u\) 各自均不属于。取恒等缩放，则电路在 \(t\) 可见，真实侧别为负。给正块用前 \(m\) 个坐标作单位枢轴，负块用 \(t,u\) 作单位枢轴。负块其余两行坐标分别是 \(-a_i\) 和 \(a_i\)，整个真基的非枢轴项绝对值至多 \(1/2\)，已满足换列停止条件。

仅在正块将 \(t,u\) 每列的所有非零系数各加 \(\delta=1/(4m)\)，负块保留真值。得到的短基具有相同的单位枢轴、零位置和逐项符号，每项误差至多 \(\delta\)。在正块取 \(\xi_i=1\)、负块系数取零，近似向量的前 \(m\) 项全是一，\(t,u\) 项各为 \(m\delta=1/4\)。这组系数和向量均在标签测试的盒内，故测试会将 \(t\) 判为正。由此，对所有满足逐项误差约定的输入短基要保证标签正确，必须使容差低于 \(1/(4(N-2))\)，即 \(P=\Omega(\log N)\)。本下界衡量该标签测试对逐项扰动的稳健性。实际压缩器的确定性舍入可能产生相关误差，例子并未要求那段程序产生上述扰动。[充分性证明及实际算法的误差预算](basis-calibration.md)

## 需求半径的独立复算

沿用资产中已证明的有符号差分约束图投影，校准只须保留系数范数至多 \(2NA\) 的形式，\(A=(E+5)2^E\)。于是输入压缩器的 \(K=\lceil\log_2(2NA)\rceil=O(\log(2N))\)。整段所需的 \(R\) 还取决于从已经答复的子式延拓到**所有**子式的整数范围。[图投影的 Lean 证明](../../assets/stage7/lean/LPCompression/CommonLift.lean) · [原稿的延拓引理](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L73-L121)

令 \(D=\widetilde O(N^2)\) 为 dissociated 集合大小界，压缩内部网格记为 \(\eta\)。按原文其倒数的位数为 \(O(K+\log D)\)；令 \(A_c=2^K(D+4)/\eta\)、\(M=(D+1)A_c^{D+1}\)，即 \(\log M=\widetilde O(N^2)\)。在至多 \(m<D\) 个独立指标上抽取尺度，数字界 \(C=2^{m(m+1)}(2/\epsilon_{\rm peel})^{m+1}\) 满足 \(\log C=\widetilde O(N^4)\)，其中 \(\epsilon_{\rm peel}^{-1}=100(m+1)M\)。用原稿合并数字的方式，已答子式共同分母和分子界 \(U\) 满足 \(\log U=\widetilde O(N^6)\)。[解离界的原始计数](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L25-L64) · [抽取与合并数字](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L126-L154)

这里可以改进原文给出的延拓分子界。设已答代理是 \(z_j/q\)，\(q,|z_j|\le U\)。在整系数范数至多 \(A_c\) 的延拓系统中，对所有严格不等式加入公共正裕量 \(\delta\)，并加 \(0\le\delta\le1\)。选择含有一个 \(\delta>0\) 解的闭正交象限。把未知量 \(x,\delta\) 改为 \(q x,q\delta\) 后，系数矩阵的元素至多 \(A_c+1\)，右端至多 \((A_c+1)U\)。最大化裕量可取顶点，且该点裕量为正。对维数 \(s\le D+1\)，分母由大小至多 \(s!(A_c+1)^s\) 的非零整数行列式给出。每个 Cramer 分子只含一列右端，所以共同分母及分子在还原 \(x\) 后可界为 \(q\,s!(A_c+1)^s\) 和 \(U\,s!(A_c+1)^s\)。前者是 \(q\) 的倍数，能同时作为已答代理的分母。随后用整数系数绝对值至多 1 的至多 \(D\) 项求和，再加一个有界的 \(\eta\)-网格偏移即可还原余下代理。把分母再乘 \(1/\eta\)，得到

\[
 \log F=O\bigl(\log U+D\log(D(A_c+1))+\log(1/\eta)\bigr)
       =\widetilde O(N^6).
\]

因此这项精度改进独立支持 \(\log(2R)=\widetilde O(N^6)\)，也缩短了短基及标签测试中的系数。它本身仍给出旧指数账本采用的同一需求位数幂次。再降低通用总成本须将按需定价、每个价格的工作、重启与证书恢复合并计费。[本轮复杂度推导](complexity.md)

Lean 模块证明截断后换入行顶的进展、每列取独立上界的行列式估计、Cramer 分子对右端的线性倍率及换列前缀的 \(O(r\log(2r))\) 上界。最后一项采用展开式 \(r!2^r\le(2r)^r\)，常数比上述 Hadamard 证明略宽。对精度下界，模块核验真向量的两槽必同时为零、有限个符号保持扰动在两槽同时累积为 \(1/4\)。共同提升的几何来源、行列式与所选列基对应、压缩器中寻找顶点的存在性及完整算法计费见上述数学论证。[局部 Lean 定理](../../lean/LPBounds/StablePivot.lean)
