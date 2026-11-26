# 用已学子式的整数关系缩短通用 LP 价格半径

设 $N$ 是 LP 维数参数。第 16 轮的内部子式代理有 $\widetilde O(N^6)$ 位。本轮保留这些内部代理来识别新尺度，在每次报价实际使用它们以前作一次固定的重编码。每一段内的已答、未答子式都能共用 $\widetilde O(N^4)$ 位的全局半径。这给出 $R=4F$、$\log_2 R=\widetilde O(N^4)$，适用于从空历史起步的任意通用 LP。下面的论证以前一轮的 LP 标签定理和固定版预印本的在线压缩、延拓定理为前提。依赖这些接口的数学结论与本轮 Lean 文件实际形式化的范围分别列于本轮总报告。[第 16 轮接口](../stage16/basis-calibration.md) · [固定稿在线压缩](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex) · [固定稿校准](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/calibration.tex)

## 有界整数测试的权重舍入

设整数 $d,L\ge1$、$w\in\mathbb Z^d$。可在输入位长的多项式时间内确定性计算 $\widehat w\in\mathbb Z^d$，使每项位长 $O(d^2+d\log(2L))$，同时满足

$$
  \operatorname{sgn}(x\cdot w)=\operatorname{sgn}(x\cdot\widehat w)
  \qquad (x\in\mathbb Z^d,\ \|x\|_1\le L).
$$

等于零的测试也保留。构造沿用 Håstad 对布尔阈值权重的 LLL 舍入思路。此处将测试集放大到半径 $L$ 的整个整数球，用独立向量的 Gram 行列式控制所有尺度。[Håstad，ECCC TR25-209](https://eccc.weizmann.ac.il/report/2025/209/download) · [Lenstra、Lenstra 和 Lovász 的 LLL 算法](https://doi.org/10.1007/BF01457454)

取

$$
 B=2^{d+3}(d+1)(L+1),\quad R_0=[4d(B+1)]^{d+2},\quad
 G=32dLB,\quad H_*=(R_0+1)G^d.
$$

若 $\|w\|_2\le8H_*$ 即停。否则下面一步保持所有所需符号，并将二范数至少减半。它至多重复 $O(1+\log(1+\|w\|_2))$ 次，且 $\log_2(8H_*)=O(d^2+d\log(2L))$。

1. 从 $W=\{0\}$ 开始。令 $\pi=\operatorname{proj}_W w$、$H=\lceil 1+R_0+\|\pi\|_1\rceil$、$T=8LH$。对
   $$
      \Lambda_T=\{(u,u\cdot w/T):u\in\mathbb Z^d\}
   $$
   作 Lovász 参数 $3/4$ 的精确 LLL。实现时把整个基乘以 $T$，格基行变成 $(Te_i,w_i)$，Gram–Schmidt 长度阈值也乘以 $T$。在未缩放的 LLL 基中，取截至**最后一个**正交长度至多 $2L$ 的方向的前缀，没有合格方向时取空前缀。所有长度至多 $2L$ 的格点位于前缀实张成空间内。若某格点使用前缀之后的基向量，取其最后一个非零整数系数，该方向的正交分量长度就超过 $2L$。同时，由相邻正交长度之比至多 $\sqrt2$ 和 LLL 的大小约化，前缀每个基向量的长度至多 $B$。
2. 若前缀中有一行在前 $d$ 个坐标的投影 $u\notin W$，将 $u$ 加入 $W$ 的所存基并继续第 1 步。它满足 $\|u\|_2\le B,\ |w\cdot u|\le BT$。若没有，则对每个 $\|x\|_1\le L,\ x\notin W$，都有 $|w\cdot x|>T$。否则其图格点长度至多 $\sqrt{L^2+1}\le2L$，投影理应属于 $W$。每个向量只提高一维，故每次减半最多运行 $d+1$ 次 LLL。
3. 加入一行时，写 $\gamma=\|\operatorname{proj}_{W^\perp}u\|_2>0$。新投影相对 $\pi$ 增加沿此垂直方向的一项，二范数为 $|w\cdot u-\pi\cdot u|/\gamma$。由 $\gamma\le B$、$\|v\|_1\le\sqrt d\|v\|_2$、$T=8LH$ 可得 $H_{\rm new}\gamma\le GH_{\rm old}$，上取整误差由 $G$ 的常数吸收。初值 $H=1+R_0$。每个已加前缀 $U$ 的 $\prod\gamma=\sqrt{\det(UU^\top)}\ge1$，因为各行是独立整数向量。连乘表明每次进入第 1 步时 $H\le H_*$。
4. 设终止时 $\dim W=k$。用存下的整数行 $U$ 求 $W^\perp$ 的 $d-k$ 个线性无关整数向量。具体可取任一可逆 $k$ 列，逐个令一个自由坐标等于这 $k$ 列的行列式、其余自由坐标为零，由 Cramer 法则得到整数枢轴坐标。当 $k=0$ 用标准基，$k=d$ 时无需方向。每个所得向量的长度至多 $\sqrt d(dB)^{d+1}$。将 $3(w-\pi)/4$ 展为这些向量的实线性组合，各系数就近取整，得整数向量 $y\in W^\perp$，满足 $\|y-3(w-\pi)/4\|_2\le R_0$。使用相同向量的精确最近平面舍入亦满足该界。这一步仅需求解线性系统、取整和计算行列式。
5. 令 $w_1=w-y$。对 $x\in W$ 点积精确保留。对 $x\notin W,\ \|x\|_1\le L$，有
   $$
     |(w_1-w/4)\cdot x|\le L(3\|\pi\|_2/4+R_0)<T/4<|w\cdot x|/4 .
   $$
   符号一致。又 $\|w_1\|_2\le\|w\|_2/4+3\|\pi\|_2/4+R_0\le\|w\|_2/2$。所有投影以有理数精确计算，退出比较可用平方范数，算法无需计算实数平方根。

### 一步消去多位

为计算预处理成本，可以让每一步消去随当前权重位长增长的位数。记 $k=\lceil\log_2\|w\|_2\rceil$，零向量直接返回，$h=\lceil\log_2 H_*\rceil+3$。若 $t=k-h\le8(d+1)$ 就停，输出位长仍为 $O(d^2+d\log(2L))$。否则定
$$
       s=\left\lfloor\frac{t}{2(d+1)}\right\rfloor,\qquad S=2^s .
$$
将第 1 步的 $T$ 改成 $4SLH$。第 3 步的投影增长上界改成 $GS$，所以在当前权重的这次处理内 $H\le H_* S^d$。第 4 步将靠近的目标改成 $(1-1/S)(w-\pi)$。保留子空间内的点积仍精确不变，对它以外的测试有 $|(w_1-w/S)\cdot x|\le LH<T/S<|w\cdot x|/S$。同时
$$
   \|w_1\|_2\le 2^{k-s}+H_*S^d<2^{k-s+1}.
$$
最后一步用 $t-(d+1)s\ge t/2$。下一次的 $t'\le t-s+1\le(1-1/[4(d+1)])t$。所以初始位长为 $\ell$ 时，只需 $O(d\log(2+\ell))$ 次处理，各次最多运行 $d+1$ 次约化，临时 $\log T=O(\ell+\log(2L))$。

## 每段建基与在线返回

记 $D=\widetilde O(N^2)$ 为第 16 轮证明的独立子式个数上限，$q=1/\eta$ 是多项式量级的二次幂整数。沿用 $A_c=2^K(D+4)q$、$M=(D+1)A_c^{D+1}$。因 $K=O(\log(2N))$，有 $\log(2M)=\widetilde O(N^2)$。两组向量同 $M$ 型，表示系数一范数至多 $M$ 的每个整数仿射测试都同时为正、为零或为负。原压缩在某次在线重启之间固定一个已学集 $J$，每次对子式只作一次查询。成功的旧输出 $f^0_u$ 在网格 $q^{-1}\mathbb Z$ 上，且每个有限成功请求集合 $S$ 都有 $f^0_S$ 与原算法构造的比较值 $g_S$ 同 $M$ 型。第 16 轮给临时值 $qf^0_u$ 的统一位长上界 $\widetilde O(N^6)$。[固定稿主动子式、旧代理与分型](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L171-L276)

设 $J=(j_1,\ldots,j_m)$，$0\le m<D$。初始化时把这 $m$ 个旧值也正式查询并记入 $S$。每个 $j$ 都是它自己的带符号子集和，原算法保证成功。取

$$
 C_0=2^{2m+8}(m+1),\qquad L=qM[1+2(m+1)C_0],\qquad
 w=(q f^0_{j_1},\ldots,q f^0_{j_m},q).
$$

对 $w$ 用前述权重舍入。末单位坐标是允许的测试，故 $\widehat w_{m+1}>0$。令 $b_i=\widehat w_i/\widehat w_{m+1}$。该段内 $J,q,b$ 固定，后续从任一报价转到下一报价时，先前答复都无需修改。

收到新子式 $u$ 时先运行原压缩器。原压缩器若要求重启，仍按原规则重启。成功时记 $z=f^0_u$，预先约化下列格的基并作 Babai 最近平面舍入

$$
  \Lambda_J=\{(c,c\cdot f^0_J):c\in\mathbb Z^m\},\qquad t=(0,z).
$$

格秩为 $m$，空间维数 $m+1$。用同一整数 $q$ 乘格基和目标即可运行整数版本。若目标不在格的实张成空间，垂直分量对所有格点的距离平方贡献相同，通常的最近平面近似因子仍成立。空基时 $c$ 为空，直接取残差 $z$。令输出格点的前 $m$ 个坐标为 $c$，并精确计算 $r=z-c\cdot f^0_J$。若 $\|c\|_\infty, |r|\le C_0$，将
$$
         f'_u=c\cdot b+r
$$
返回原校准器。否则将 $u$ 加入 $J$ 并重启。对 $j_i\in J$ 可以固定返回 $b_i$，其证书是 $c=e_i,r=0$。同段内使用确定性的约化、舍入和并列规则，重复请求一致。[Babai 的最近平面算法](https://doi.org/10.1007/BF02579403)

### 拒绝一个新子式确实增加独立规模

若原近似输入 $v_u$ 距某个带符号和 $s\cdot v_J$ 至多 2，其中 $s_i\in\{-1,0,1\}$，则原压缩器在 $u,J$ 都成功，且 $|g_u-s\cdot g_J|\le 2+(m+1)\eta\le3$。原已答值同 $M$ 型包含两个仿射测试 $3\pm (g_u-s\cdot g_J)$，因为其系数总一范数最多 $m+4\le M$，重复索引合并后只会更小。故 $|f^0_u-s\cdot f^0_J|\le3$。候选格点 $c=s$ 距目标至多 $\sqrt{m+9}$。标准 $3/4$-LLL 的最近平面距离近似因子取 $2^{m+1}$ 已足够，$2^{m+1}\sqrt{m+9}\le C_0$。于是两个坐标检查都必过。其逆否说明新失败只会收入一个距每个带符号和超过 2 的子式，保留原有的独立性及按 $D$ 收费的重启数。原压缩器自身的失败使用原文的同一逆否论证。[固定稿失败条件与精度](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L208-L242)

### 所有已答值同时保型

固定任一已答前缀 $S$，考察 $|a_0|+\sum_{u\in S}|a_u|\le M$ 的任意整数仿射式。代入每一行证书 $z=c_u\cdot f^0_J+r_u$，组成整数系数
$$
  k_i=q\sum_{u\in S}a_uc_{ui},\qquad
  k_{m+1}=q a_0+\sum_{u\in S}a_u(qr_u).
$$
其一范数至多 $qM[1+(m+1)C_0]\le L$。旧式乘 $q^2$ 是 $k\cdot w$，新式乘 $q\widehat w_{m+1}$ 是 $k\cdot\widehat w$。两个乘数为正，舍入定理保持所有三种符号，故 $f'_S,f^0_S,g_S$ 同 $M$ 型。不需要生成校准尚未询问的任何子式。全部已答分母整除同一个 $q\widehat w_{m+1}$，对应公共分子的绝对值最多
$$
    q C_0\bigl(m\|\widehat w\|_\infty+\widehat w_{m+1}\bigr).
$$
因为 $\log L=\widetilde O(N^2)$、$d=m+1=\widetilde O(N^2)$，存在公共整数上界 $U'$ 使上述分子、分母都有 $\log U'=\widetilde O(N^4)$。

### 未见子式、统一半径和代表值

固定稿的延拓把已答参数放在约束右端。第 16 轮逐列估算 Cramer 行列式，已证
$$
  \log F=O\bigl(\log U'+D\log(A_c+2)+\log q+\log(D+2)\bigr)
        =\widetilde O(N^4).
$$
新的已答值满足同一个分型前提，且有上述公共分母，故可直接使用这一延拓。即使全体子式个数很大，延拓仅用于存在性和固定半径的预算。初始化按所有 $m<D$ 的最大值选显式的 $U',F$，再给市场固定 $R=4F$。一整段前缀可一起延拓，包括一次失败报价之前的所有成功请求。失败时按原流程重新开始该市场。若共享母子式，子式映射中的常数项和至多常数个母代理的和按第 16 轮的范数预算代入，位长次数仍为 4。[第 16 轮扩展右端的分母估计](../stage16/basis-calibration.md) · [固定稿未见子式的延拓](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/compression.tex#L76-L146)

## 同时保持全部仿射测试的最坏位长

这一接口自身有一个数值下界。取 $M\ge3$，在 $m$ 个坐标中要求就所有范数至多 $M$ 的整数仿射式保型。取 $g_1>1$，并令 $g_{i+1}>(M-1)g_i$。测试 $g_1-1$ 及 $g_{i+1}-(M-1)g_i$ 的系数一范数分别为 2 及 $M$。故任意同型输出 $f$ 满足 $f_m>(M-1)^{m-1}$。即使允许有理代理和共同分母，其最大绝对分子仍需至少 $(m-1)\log_2(M-1)$ 位。

这些真对数可由普通整数矩阵的单元素子式实现。例如逐个放入 $2^{(8M)^i}$，其中 $i=1,\ldots,m$。对数间隔也容许原算法的有界舍入误差。让该通用子式接口查询全部 $m=\Theta(N^2)$ 个矩阵元素，并在每次重启后重新查询。独立规模的统一界保证终有一段能够答完整个集合。代入第 16 轮选用的 $D=\widetilde\Theta(N^2)$ 和 $M$，这给出 $\widetilde\Omega(N^4)$ 的全 $M$ 型输出位长。该例指定了查询请求，实际 LP 市场从空历史会访问哪些子式仍取决于报价。这一结论仅计全 $M$ 型请求接口的表示位长。

## 空历史时的离线标尺

把原稿延拓引理应用于空的已答集，取分子分母界 $U=1$。第 16 轮的单右端列估计直接给出一组全子式代理，其 $\log F=O(D\log(A_c+2)+\log q)=\widetilde O(N^2)$。它保持校准最终使用的 $2^K$ 型。上面的链状整数矩阵若改用测试预算 $2^K$，对全部单元素子式仍要求至少 $(m-1)\log_2(2^K-1)$ 位，给这个离线表示指标一个相应下界。这一存在性使用最大独立集及全部未见约束，当前在线算法须在发现后续子式以前逐个给出并保持先前答复。如何在真实报价序列中以维数多项式工作量在线达到这个二次位长，仍待解决。

## 执行成本

建段时整数临时值的最大位长 $\ell=\widetilde O(N^6)$。使用多位收缩时，每段最多 $O(d^2\log(2+\ell))$ 次 $d$ 维约化，各次整数输入位长 $\widetilde O(N^6)$。Nguyen–Stehlé 的 $L^2$ 算法在秩 $d$、环境维数 $n=O(d)$、基向量位长 $\ell$ 下使用 $O(d^2n(d+\ell)\ell\,\mathsf M(d))$ 位运算，$\mathsf M$ 是整数乘法的成本。选固定参数 $\delta=0.9,\ \eta_{\rm LLL}=0.51$，则相邻正交长度之比仍至多 $\sqrt2$，相同的 $B$、$C_0$ 和符号证明适用。学校式乘法给出 $\widetilde O(N^{22})$ 每次约化，合计 $\widetilde O(N^{26})$ 每段。精确投影、求核和 Gram 计算可用分数无关消元，$O(d^3)$ 次算术运算，子式位长 $O(d(\ell+\log d))$，处于同一单次预算。该段的在线格还需一次建基，并调用 $m$ 个已学子式的旧代理，两项均计入上述预算。如果共享一个母矩阵，至多 $\widetilde O(N^2)$ 个学习阶段，新增预处理合计 $\widetilde O(N^{28})$。每个根独立初始化的冷启动最粗乘上 $O(N)$，对应 $\widetilde O(N^{29})$。采用 $\mathsf M(k)=\widetilde O(k)$ 的整数乘法，以上预处理次数均可再减 2。[Nguyen 与 Stehlé 的 $L^2$ 位复杂度](https://www.di.ens.fr/~pnguyen/pub_NgSt09.htm)

每次实际请求作 $O(m^2)$ 次标量乘加，外加最后代表值的有理数计算。可对每个正交对偶行预存一个公共分母，其位长由 $m$ 阶整数 Gram 子式控制，为 $O(m(\ell+m+\log(2m)))=\widetilde O(N^8)$。这里 LLL 基向量不长于原基最大长度的 $2^{O(m)}$ 倍，因为原基含有一组同样长度上界的独立向量，对其最后一个非零约化系数取正交分量即可控制各约化方向。每轮最近平面扣减的残差增长因子至多 $1+\|b_i\|/\|b_i^*\|\le 2^{O(m)}$，另加一个基长，故至多 $m$ 步内残差位长为 $O(\ell+m^2)$。整数格取 $q$ 缩放，累积残差均为整数。使用逐行公分母作点积、四舍五入及坐标更新，学校式乘法给出 $\widetilde O(N^{20})$ 位运算/子式。第 16 轮每价 $\widetilde O(N^3)$ 次请求，所以这项新增在线成本为 $\widetilde O(N^{23})$ 位运算/报价。段的预处理另计。对这个图格使用秩一 Gram 行列式，还可把新增重编码降到 $\widetilde O(N^{19})$ 每价。与第 16 轮原报价校准合计仍为 $\widetilde O(N^{23})$。整次市场选择下一价的成本另见账本。[秩一 Gram 估计](compression-audit.md) · [完整定价账本](ledger.md)

## 小维精确复算

[check_compress.py](check_compress.py) 仅使用 Python 标准库，包括精确分数 LLL、核格舍入、最近平面和在线重编码。它执行了 138 次多位收缩，遇到的受保护子空间维数为 0、1、2、3。在线示例把已学权重从 482 位压到 362 位，接收 297 个有短关系的值，拒绝一个人为插入的新尺度。13,565 个有界仿射测试全部保符号，包括零。以下命令复现结果。脚本用小维直接实现核对算法，复杂度分析使用上面注明的多项式行列式及 $L^2$ 实现。

~~~sh
python3 -B research/stage17/check_compress.py
~~~
