# Exact certificates and bounds for strongly polynomial linear programming

The goal here is to simplify parts of [OpenAI’s strongly polynomial LP construction](https://github.com/openai/math/tree/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026) and track how the changes affect the number of operations in the worst case.

[Stage 48](research/stage48/README.md) turns direct LP elimination into a search for a nonnegative column of a skew matrix. A path of at most s − 1 exchanges always exists in size s. The [path compiler](research/stage48/expose.py) needs a known witness. The [solver](research/stage48/skew.py) solves all 87 previous LP tests directly by splitting the graph. Two additional pivot rules still fail on a [12-pair instance](research/stage48/checks.json). A [dense family in general position](research/stage48/hard.py) defeats every strictly improving single exchange. The full costs fall below 30 if every backend block has size O(N^0.7). **The unrestricted exponents remain those of Stage 47.** [Lean audit](research/stage48/lean_verification.json). Run `python -B research/stage48/check_all.py`.

[Stage 47](research/stage47/README.md) lowers the **general LP** exponents to **40.687233546** in the mixed model and **41.687233546** with explicit market bit costs, under the existing reductions. The physical quote exponent is **34.687232546**. Weighting future accounts by the current phase improves the growth per level enough to offset a larger fanout. Lean verifies both concrete tree-rate comparisons and the schedule arithmetic. The full reduction still relies on written proofs and the general target of 30 remains open. [Exact ledger](research/stage47/rates.json) · [Checks and obstruction](research/stage47/trace.json) · [Lean audit](research/stage47/lean_verification.json). Run `python -B research/stage47/check_all.py`.

[Stage 46](research/stage46/README.md) gives [standard LP counterexamples](research/stage46/obstruction.md) forcing exponentially many sign regions even with the default guards of Stage 45. A new [self-dual solver](research/stage46/paired.py) eliminates that first family in one pass. A [rank-one update](research/stage46/discount.md) gives Õ(N⁴ + T N²) exact scalar operations on integers or explicit rationals and zero price quotes. **A second family forces exponential T even for this new solver.** The general full exponents in Stage 44 still apply with a budget and theoretical fallback. [Exact checks](research/stage46/checks.json) · [Local Lean audit](research/stage46/lean_verification.json). Run `python -B research/stage46/check_all.py`.

[Stage 45](research/stage45/README.md) adds an exact [direct LP solver](research/stage45/reflection.py) using two paths through sign regions of an orthogonal reflection. It uses zero price quotes and costs Õ(N⁵ + T N⁴) for T visited regions. **Stage 46 rules out polynomial T for this solver.** A [folding construction](research/stage45/folding.md) forces long unguarded paths. The new proportional-coordinate test resolves that family. A separate [24.8 tree-rate barrier](research/stage45/barrier.md) explains why the prior local charge inequalities cannot reach 30 under the original root budget. The general exponents below remain unchanged. [Checks](research/stage45/checks.json) · [Lean audit](research/stage45/lean_verification.json). Run `python -B research/stage45/check_all.py`.

[Stage 44](research/stage44/README.md) gives a **general LP** bound of **40.786040188** in the mixed model and **41.786040188** with explicit market bit costs under the existing reductions. The physical quote exponent is **34.786039188**. Reweighting a single menu position toward the part missed by a conditional pivot reduces ordinary six-slot fanout to 33,397. The general target of 30 remains open. [Exact ledger](research/stage44/rates.json) · [Finite checks](research/stage44/trace.json) · [Local Lean audit](research/stage44/lean_verification.json). Run `python -B research/stage44/check_all.py`.

[Stage 43](research/stage43/README.md) improves the **general LP** bound without any condition on the residual dimension. Two balances at activation and a piecewise refund estimate reduce the six-slot fanout to 35,605. Under the existing reductions the full exponents are **40.956818268** in the mixed model and **41.956818268** with explicit market bit costs. The physical quote exponent is **34.956817268**. The general target of 30 remains open. [Exact ledger](research/stage43/rates.json) · [Small LP traces](research/stage43/trace.json) · [Local Lean audit](research/stage43/lean_verification.json). Run `python -B research/stage43/check_all.py`.

[Stage 42](research/stage42/README.md) accepts arbitrary standard-form LPs. It peels certified coordinates on both sides, then charges the general algorithm only on the remaining target systems. With precision N^11, the derived costs are Õ(N^29 + r^Γ) where r is the largest residual width and Γ is the corresponding Stage 39 exponent. Both bounds fall below 30 if r = O(N^0.7). **There is no general proof of that size condition.** [Exact rational entry](research/stage42/peel.py) · [Checks and counterexample](research/stage42/checks.json) · [Lean audit](research/stage42/lean_verification.json). Run `python -B research/stage42/check_all.py`. The reference uses Bland pivots for finite tests.

[Stage 41](research/stage41/README.md) reduces the full exponent on the dense matrix pencil class from 26 to **24**. It reuses a single joint certificate per status, repairs a rounded maximal support solution at algebraic roots and also tests a row-reduced, positively scaled chart. [Original LP entry](research/stage41/solver.py) · [Exact checks](research/stage41/checks.json) · [Local Lean audit](research/stage41/lean_verification.json). Run `python -B research/stage41/check_all.py`. The 30th-power target remains open for unrestricted inputs.

[Stage 40](research/stage40/README.md) bypasses price search for dense matrix pencils A = S + tT with integer S and T bounded by N. Both the right-hand side and costs can have arbitrary precision. The derived full exponent for this class is **26**. A failed certificate supplies a separating cut or a new equality. The [reference checks](research/stage40/checks.json) use exact Phase I on small instances. The bound uses Vaidya's short LP algorithm. Run `python -B research/stage40/check_all.py` from the repository root. The general bound below remains unchanged.

[Stage 39](research/stage39/README.md) gives a new candidate general bound under the project's existing reductions. It uses a second payoff guarantee when most pivots fail together and reduces the six-slot fanout from 39,355 to 37,333. The full exponents are **41.083238796** in the mixed model and **42.083238796** with explicit market bit costs. The physical query exponent is **35.083237796**. See the [exact ledger](research/stage39/rates.json), [finite checks](research/stage39/trace.json) and [local Lean audit](research/stage39/lean_verification.json). Reproduce from the repository root with `python3 -B research/stage39/check_all.py`.

A concrete improvement is a shortcut for structured augmented matrices. When deleting one row or column vertex per block leaves a forest, the relevant minors can be represented together in a short matrix. The algorithm looks for that pattern first, then recovers a certificate and checks it against the original LP. Other inputs take the existing fallback route.

**Evidence:** [Structural construction and limits](research/stage38/README.md) · [Certificate construction](research/stage38/cycle_compression.md) · [Lean verification record](research/stage38/lean_verification.json).

**Scope:** The research derives model-dependent cost bounds. These are not benchmark timings, nor has the whole general-purpose algorithm and its runtime bound been formalized in Lean. The structured shortcut does not itself lower the current general worst-case bound.

<details>
<summary>Detailed research notes and verification history</summary>

这个私有仓库保存第六、七轮的原始研究资产，以及基于 OpenAI 2026 年 11 月 24 日预印本的后续独立研究。固定原稿提交为 `92b516ef8e2abf66c3db7aa31438d3010bc7956f`。[原论文](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/README.md)

**第三十九轮在主线同口径下把通用全程指数各降 0.140702187。** 通过两档失败带返款和七选项分层选择，混合模型为 41.083238796，显式市场位模型为 42.083238796，物理报价为 35.083237796。该上界依赖既有书面归约，尚无完整求解器的端到端 Lean 证明。[推导与复现](research/stage39/README.md) · [精确账本](research/stage39/rates.json) · [10 条局部定理](research/stage39/lean_verification.json)

**第三十八轮改用结构筛选，通用全程指数保持 41.223940983 / 42.223940983。** 实际增广矩阵逐块删去一个行或列顶点后成森林时，全部子式同时线性化；统一 Frank–Tardos 后端构造兼容短矩阵，39 个真实 LP 的原证书回代通过。原网络表示新增二次方证书入口。市场最小支持方向把同残差平台限制在维数以内，但整面优化仍可能经过 R 个严格下降阶段；有限辅助两变量投影另有明确表示障碍。四个新 Lean 模块共 41 条具名定理，完整形式化范围分别说明。[本轮结论与方法筛选](research/stage38/README.md) · [块压缩](research/stage38/cycle_compression.md) · [市场平台](research/stage38/market_plateau.md) · [独立核验](research/stage38/lean_verification.json)

**第三十七轮新增三次方原证书入口，通用全程仍为混合模型 41.223940983、显式短数据模型 42.223940983，尚未证明通用三十次方。** 当前基本图的每列至多一正一负时，真实增益圈、平衡圈及路径直接生成完整严格互补原证书；入口从原矩阵固定消元并在不适用时回退。真实后验加共同可观测搬运给出只付一次初始 KL 的现金协议，但同一 LP 的多层真电路族阻止它无损替换原树的隐藏最高带。条件化猜新层明确揭示额外选择漂移及隐式钱包缺口。七条新 Lean 定理闭合实际短图到覆盖标签的几何连接，整库构建与独立内核重放通过。[本轮结论与剩余接口](research/stage37/README.md) · [原图证书](research/stage37/signed.md) · [现金摊还](research/stage37/entropy.md) · [准确账本](research/stage37/rates.json)

**第三十六轮通过结构改动将混合模型的通用全程指数从 42.172718907 降至 41.223940983，显式短数据路线仍为 42.223940983。** 新的单覆盖 LP 合并全部坐标标签测试，在线整数标量解码和每价当前行顶基将普通校准压至六次方；再用六槽到五槽末段得到 0.948777924 次方的全程改善。新增一般障碍：有非零原见证的一侧，任意有限平方反馈历史即使固定已知零，也不能推出新的零坐标；因此该松弛不能支撑重启退休收费。6 条新 Lean 定理、在线解码和新标签的联合小市场验证均通过。固定比例候选对选价及通用 30 次方仍未完成。[本轮结论与根因分析](research/stage36/README.md) · [校准与模型证明](research/stage36/calibration.md) · [精确全程账本](research/stage36/rates.json) · [平方历史的结构障碍](research/stage36/roots.md)

**第三十五轮将通用全程上界收紧为混合模型 42.172718907、显式市场位模型 42.223940983 次方。** 六槽、五槽普通扇出分别从 39,359、16,069 减至 39,355、16,067，连同严格树率舍入，两列改善 0.000292094、0.000295005；每期完整根仍为四次方，最坏单价仍为 20.25 次方。本轮没有整次方的结构性改善。新增整带联合枢轴引理及其失败前缀障碍，10 条 Lean 定理覆盖实际多行零证书和整带未命中界。符号切换的真实学习面板通过冷一行、两行筛查，但全尾原基已能冷启动退出，故未计作完整算法的长运行。[本轮结论与精确总账](research/stage35/README.md) · [资金收紧证明](research/stage35/fanout_tightening.md) · [联合枢轴与失败前缀](research/stage35/selector.md) · [Lean 内核记录](research/stage35/lean_run.json)

**第三十四轮复核的通用全程上界为 42.173011001 / 42.224235988 次方，每期完整搜索四次方，单笔峰值 20.25 次方。** 一棵根若在价格排序、至多翻转三槽后仍未取回原证书，必有四对互不相交的正负真侧排错次序。两份冷启动 LP 的缩小市场中，可实际出资的探测复用使每例含中断的清算从 30 笔降到 10 笔。一般输入的最坏指数本轮持平，连续三轮的单轮改善均不足一次方，达到暂停条件。[本轮结果与条件界](research/stage34/README.md) · [验原与收费证明](research/stage34/decode.md) · [Lean 内核记录](research/stage34/lean_run.json)

**第三十三轮核实的通用全程上界为 42.173011001 / 42.224235988 次方。** 每个校准时期完整搜索为四次方，含重建的最坏单次报价为 20.25 次方。两份从空历史真实清算的缩小市场走到了必须用满五个孩子的节点，验原数可把同一节点降至三个孩子。若按后代叶数加权，普通祖先中至少四分之七能在拿足多数票时停，两种全程指数可分别降至 41.080941001、41.128742931。一般 LP 的这个频率仍待证明。[本轮结论和条件](research/stage33/README.md) · [报价轨迹及复算](research/stage33/checks.json) · [Lean 内核记录](research/stage33/lean_run.json)

**第三十二轮的通用全程上界为混合模型 42.173011001 次方、显式市场位模型 42.224235988 次方。** 每期完整搜索至多四次方，两列每期报价分别为 33.173010001、33.224234988 次方，含同步重建的最坏单价为 20.25 次方。新规则用已取得的校准标签认证节点能否提前返回，两份小型有理 LP 各从 24 笔降至 12 笔。若一般运行中的实际层宽能按三分之二扇出封顶，两列可到 41.055001001、41.102725110 次方。固定半数及逐专家收费结构的单根指数另有 28.5625 的严格下界。[本轮推导和适用条件](research/stage32/README.md) · [实算账本](research/stage32/checks.json) · [Lean 内核记录](research/stage32/lean_run.json)

**第三十一轮将通用 LP 的确定性全程上界降至混合模型 42.174888893 次方、显式市场位模型 42.227919627 次方。** 每期完整搜索至多四次方量级，每期报价指数为 33.174887893、33.227918627。逐层删除一个格方向并批处理短代表，使正常校准的指数从 8 降到任意固定的 $7+\xi$。显式市场用六槽接五槽，避开末段最贵的清算。包含同步重建的最坏单价为 20.25 次方。两份冷启动有理 LP 的联合验证使用了 48 笔报价，原矩阵上分别得到可行点与不可行证书。[本轮结果、与原稿比较及下一步](research/stage31/README.md) · [精确复算](research/stage31/checks.json) · [Lean 内核记录](research/stage31/lean_run.json)

**第三十轮将通用 LP 的两种确定性全程上界降至 43.274725275、43.274726275 次方。** 只统计错侧与弃权根所消耗的深度，每期完整搜索为四次方。按距启用层数分别核算本金与回款，六槽普通扇出降至 51,249，每期实际报价为 33.274725275 次方，含同步重建的最坏单价为 20.25 次方。跨时期复验给出了再降一个指数所需的撤根数，八维卡秩例明确了七次方校准的适用范围。两列都按精确标量处理原 LP 系数。[本轮推导和条件](research/stage30/README.md) · [实跑及原矩阵证书](research/stage30/checks.json) · [Lean 内核记录](research/stage30/lean_run.json)

**第二十九轮将通用 LP 的确定性全程上界降至混合模型的 43.296000001 次方、显式市场位模型的 43.296001001 次方。** 从空历史开始，每期至多四次方次完整搜索，两种排程实际报价均为 33.296000001 次方，含同步重建的最坏单价为 20.25 次方。校准返回的标签将返价修正一格，六槽普通分支降至 51,901。按四个商品编号预排宽整数比较，显式市场正常单价再省一个指数。两种模型均对原始系数按精确标量计费。[本轮研究与证明范围](research/stage29/README.md) · [精确成本复算](research/stage29/checks.json) · [Lean 内核记录](research/stage29/lean_run.json)

**第二十八轮将通用 LP 的确定性全程上界降到混合模型的 43.381000001 次方、显式市场位模型的 43.435514275 次方。** 只对反号与弃权的完整搜索收费，每期完整搜索为四次方，实际报价分别为 33.381000001 和 33.435513275 次方，含重建的最坏单价为 20.25 次方。用同一次实际反馈结算两个相差一的整数阈值，六槽普通分支数降到 55,921。分层抽样减少树内探测，成组谱稀疏化降低确定性清算单价。两种模型均对原始 LP 系数按精确标量运算计费。另有可从原表识别的少参数快路径。[本轮证明与适用范围](research/stage28/README.md) · [逐项成本](research/stage28/checks.json) · [Lean 内核实跑](research/stage28/lean_run.json)

**第二十七轮将通用 LP 的确定性全程上界从 45.794700018 次方降至混合模型的 44.517903778 次方、显式市场位模型的 44.793423541 次方。** 每期完整搜索仍为四次方，两种排程每期实际报价分别为 34.517903778、34.793422541 次方，含同步重建的最坏单价为 20.25 次方。正常校准使用一个确定性短模数，单价降至八次方。市场将同一商品方向的分位合并，专家按各自的真实收益结算。两列沿用原系数标量计费。本轮保留了可复现的 Lean 专项证明、真实空历史报价测试与完整书面成本分析。[本轮结果与证明范围](research/stage27/README.md) · [两列成本复算](research/stage27/checks.json) · [Lean 实跑](research/stage27/lean_run.json)

**第二十六轮把通用 LP 的两种全程上界从 45.9931 次方降至 45.794700018 次方。** 每期完整搜索仍为四次方，含同步重建的最坏单价为 20.25 次方。三角起步只需 $O(N^2)$ 个母子式，后续换基直接在一份精确标量矩阵上完成。若优先减少实际报价，七、六槽排程可取每期 34.519122969 次方、全程 47.519162969 次方。正确试删路径上的每个真侧见证若都能取到至多 $\lceil\sqrt N\rceil$ 个坐标，通过原矩阵验算与分档还可把两列降至 30.540200018 次方。[本轮报告与证明范围](research/stage26/README.md) · [少报价排程及短支撑路径](research/stage26/support.md) · [Lean 实跑](research/stage26/lean_run.json)

**第二十五轮将通用 LP 的全程上界从混合模型的 47.545274 次方、显式市场位模型的 47.813998 次方都降到 45.9931 次方。** 每个校准时期至多需要四次方量级的完整搜索。一次换基扫描中的母子式共用批量投影，市场清算逐位处理宽费用，组内只枚举有实际菜单的积盒。重排开销后，每期实际报价指数为 34.743080661，含同步重建的最坏单价仍为 20.25 次方。两列对原始 LP 系数沿用原稿的标量计费。[本轮结果与证明范围](research/stage25/README.md) · [两个模型的逐项账本](research/stage25/ledger.md) · [实跑记录](research/stage25/checks.json)

**第二十四轮将通用 LP 每个校准时期的完整搜索从六次方压到四次方，最坏单价仍为 20.25 次方。** 新的跨块回款使反号或未定搜索能共用一份加权深度预算。沿用旧校准时，混合与显式市场位模型的全程指数为 49.528231 和 49.538342。采用共享投影解码并重新排程，分别达到 **47.545274 和 47.813998**。这里使用原始 LP 标量计费，整套复杂度仍包含书面证明。[第二十四轮研究与范围](research/stage24/README.md) · [完整账本](research/stage24/arithmetic.md) · [Lean 记录](research/stage24/lean_verification.json)

**第二十三轮将通用 LP 的确定性最坏总上界从混合算术的 69.70 次方降到 51.53 次方，市场数据显式按位时从 71.33 降到 51.54。** 每个校准时期的报价指数从 54.00、55.19 降到 36.53、36.54，单价均为 20.25，包含失败重建。各独立块共用已观测的需求差切值，通过逐电路计数保证短根搜索的多数结果，同时利用校准短矩阵在可判定的块根直接返回。两列保留原输入标量模型，排程使用数千个固定块，完整规模时间界还依赖书面构造证明。[第二十三轮结果](research/stage23/README.md) · [算法和证明](research/stage23/shared-market.md) · [Lean 实跑记录](research/stage23/lean_verification.json)

**第二十二轮将通用 LP 的确定性最坏总上界从混合模型的 79.75 次方降到 69.70 次方。显式支付市场短数的位运算时，从 83.75 次方降到 71.33 次方。** 两份排程同时将每次真实报价的最坏开销压到 $\widetilde O(N^{20.25})$，包含财富结算、历史合并、后台工作和失败时的同步重建。两列沿用原稿对原始 LP 系数的标量计费。Lean 覆盖财富更新与误差、延迟发布、真实反馈的选支及指数账本，完整几何与算法的时间界另有构造证明。[第二十二轮结果与复现](research/stage22/README.md) · [单次报价与全程的证明](research/stage22/execution.md) · [Lean 核验记录](research/stage22/lean_verification.json)

第二十一轮将通用 LP 的混合总上界从 181.86 次方降到 79.75 次方，市场短数逐位计费从 185.86 次方降到 83.75 次方。六个价格搜索块各自初始化专家财富，保留完整祖先报价和共享校准器，并用确定性代表市场选价。[第二十一轮报告与复现](research/stage21/README.md) · [完整账本](research/stage21/block-cost.md) · [Lean 核验记录](research/stage21/lean_verification.json)

第二十轮完成了价格认证器的实际排序、投影迭代和 $1/8$ 间隙证明，新增精确长步及真实缓存固定点的原基逃逸。当轮通用上界为混合模型 181.86、全部短市场数值逐位实现 185.86。对 $Q^4\to Q^3$ 的固定枢轴、共同平移投影及少量可分项三种改法给出精确障碍，没有把条件目标 139.40 记成已实现收益。缓存行最大价可能重复原价；坏子式能帮助某些族退出，但一般块合并仍可保留任意子 LP。新增45条Lean定理，22个相关模块及245条公开定理完成内核/公理审计，整库构建通过。[第二十轮完整报告](research/stage20/README.md) · [降维接口审计](research/stage20/projection_barriers.md) · [Lean 范围](research/stage20/lean_notes.md)

第十九轮把通用 LP 在原标量/控制混合模型中的完整总界落实为 $\widetilde O(N^{181.86})$；固定类型的均匀商市场推进到五类总 $N^{29}$、六类总 $N^{30}$。宽几何与财富保存在精确标量寄存器，实际报价边界才输出价格位串，消去既有实现中的一个 $B=\widetilde O(N^4)$ 因子。原来的纯标量项本来就是 181.86，该轮新增的是可核查的显式控制实现与总账；若所有短市场算术也逐位执行，185.86 次方仍保留。一般 LP 的 30 次方尚未证明。[第十九轮完整报告](research/stage19/README.md) · [模型与成本证明](research/stage19/register_ledger.md)

第十九轮还给出任意维数的确定性给定价格认证器：$O(N^2)$ 次精确价值查询，返回 $9/16$ 候选对收缩证书或一个强下降方向；一般长历史的价值查询成本和合格提案次数仍是缺口。保留原余子式的单行/两行证书让旧射线长轨迹在零价退出；新混合符号八坐标 LP 通过旧筛查后，可由缓存行最大代理直接生成第二价并恢复原证书。另保存六类裸市场的 13 轮实际前缀，明确尚未决定。该轮新增 49 条 Lean 定理，相关 17 个模块、200 条公开定理的内核及公理审计和整库构建通过。[缓存与真实轨迹](research/stage19/certificate_histories.md) · [通用认证接口](research/stage19/general_selector.md) · [Lean 范围](research/stage19/lean_notes.md)

第十八轮的“均匀商市场、拆组时重启”策略把每组压成一个虚拟需求，并在拆组后重建候选池；稳定轮与拆组轮都使统一虚拟势至少缩小四分之三。第十九轮保持该势证明，改进数值表示。类型上限须贯穿归约、重启及证书恢复；五类每价连校准为 $N^{23}$，六类为 $N^{24}$，因此六类总 30 次方还不满足更强的每轮 23 次方目标。[第十八轮来源](research/stage18/README.md)

第十七轮把通用 LP 的纸面总上界从约 198.86 次方降到 185.86 次方，标量项从约 192.86 降到 181.86。本项目在可寻址的混合计算模型中推导此账本，已计入定价、显式位工作、重启和证书恢复。若对所有真实历史都能将合格提价、候选维护及判空压到每轮 $\widetilde O(N^{23})$，全程可到 30 次方，这个通用接口仍未证明。[第十七轮成本来源](research/stage17/ledger.md)

| 资产 | 内容 |
|---|---|
| [原始 ZIP](assets/lp_structure7_proofs_2026_11_26.zip) | 收到的归档原件 |
| [第七轮报告](assets/stage7/lp_structure7_2026_11_26.md) · [第六轮报告](assets/stage7/lp_structure6_2026_11_26.md) | 原始数学推导与尚缺的算法接口 |
| [原 Lean 项目](assets/stage7/lean) | 固定依赖、源码、原构建日志、319 条具名定理清单及公理审计 |
| [第三十九轮失败带和七选项清算](research/stage39/README.md) | 通用全程 41.083238796 / 42.083238796，报价 35.083237796，失败枢轴联合保证及局部 Lean 核验 |
| [第三十八轮结构压缩与平台进度](research/stage38/README.md) | apex 块统一 FT 短矩阵、原网络证书入口、最小支持平台秩和两类方法障碍；通用指数保持，41 条局部 Lean 定理 |
| [第三十七轮原图直接证书与后验摊还](research/stage37/README.md) | 可识别原基本图的 N3 完整证书入口、真实现金 KL 望远镜与隐藏支持障碍、7 条实际标签 Lean 证明；通用指数保持 41.223940983 / 42.223940983 |
| [第三十六轮单覆盖 LP、在线校准与平方历史障碍](research/stage36/README.md) | 混合通用全程 41.223940983 次方，普通校准 N6、保留两格标签与旧平方反馈、6 条 Lean 定理和完整小市场集成 |
| [第三十五轮整数扇出与联合枢轴](research/stage35/README.md) | 通用全程 42.172718907 / 42.223940983 次方，失败前缀障碍、实际多行零证书、10 条 Lean 定理与真实学习面板 |
| [第三十四轮返价验原与拒绝搜索](research/stage34/README.md) | 四对错序结构、真实探测复用、跨期原证书与校准依赖审计 |
| [第三十三轮错侧见证与真实走满节点](research/stage33/README.md) | 两种通用账本、两锚精确返价、交叉数与叶数、跨期消元及实际冷启动反例 |
| [第三十二轮真实前缀早停与分相付款](research/stage32/README.md) | 通用全程 42.173011001、42.224235988 次方，含实际早停、跨期字典、原证书恢复与报价树收费边界 |
| [第三十一轮通用校准与宽整数比较](research/stage31/README.md) | 全程 42.174888893、42.227919627 次方，含错侧计数、通用宽位批验证、原矩阵轨迹和 Lean 内核证明 |
| [第三十轮六槽资金、错侧预算与校准降秩](research/stage30/README.md) | 通用全程 43.274725275、43.274726275 次方，含跨时期复验、冷启动轨迹及 Lean 资金保底证明 |
| [第二十九轮返价修正与六槽宽整数清算](research/stage29/README.md) | 通用全程 43.296000001、43.296001001 次方，最坏单价 20.25 次方，含两维列接口的零报价路线与 Lean 复算 |
| [第二十八轮分层探测、双阈值反馈与稀疏清算](research/stage28/README.md) | 通用全程 43.381000001、43.435514275 次方，最坏单价 20.25，含原矩阵证书与 Lean 实跑 |
| [第二十七轮短模校准与共同分位](research/stage27/README.md) | 两种确定性全程上界 44.517903778、44.793423541 次方，单价 20.25 次方，真实报价与可复现的 Lean 专项证明 |
| [第二十六轮报价数、精确换基和短支撑路径](research/stage26/README.md) | 两列全程均为 45.794700018 次方，最坏单价 20.25 次方，另有少报价排程、条件界与 Lean 构建记录 |
| [第二十五轮批量校准与显式位清算](research/stage25/README.md) | 两种计费全程均 45.9931 次方，单价 20.25 次方，真实轨迹、受限下界及有理排程 |
| [第二十四轮判错计数与跨块回款](research/stage24/README.md) | 通用每时期完整搜索四次方，全程 47.545274/47.813998 次方，真实轨迹和 Lean 核验 |
| [第二十三轮需求差与短根探测](research/stage23/README.md) | 每时期报价 36.53/36.54 次方，全程上界 51.53/51.54 次方，真实校准反馈与 Lean 核验 |
| [第二十二轮真实报价与财富历史](research/stage22/README.md) | 同一排程的通用总界 69.70/71.33 与单价 20.25，延迟重建、显式坐标、实际 LP 及 Lean |
| [第二十一轮分段报价与总上界](research/stage21/README.md) | 通用上界 79.75/83.75、每价校准 13 次方、真实空历史运行、Lean 与预算复核 |
| [第二十轮降维尝试、长步与完整认证](research/stage20/README.md) | 移除认证器gap前提；三种降维障碍、缓存固定点、坏子式换基及块合并等价 |
| [第十九轮寄存器、缓存证书与 Lean](research/stage19/README.md) | 通用混合总界 181.86、五类 N29/六类 N30、任意维数价格认证与实际 LP 缓存选价 |
| [第十八轮真实长历史与 Lean](research/stage18/README.md) | 均匀商市场与拆组重启、四类 N29/五类 N30 受限总界、缓存价认证和真实六类后备 |
| [第十七轮通用 LP 与 Lean](research/stage17/README.md) | 真实报价、矩阵直接选价、在线代理压缩、历史索引与通用指数核算 |
| [第十六轮通用 LP 与 Lean](research/stage16/README.md) | 需求差的对数查询、符号定价、任意历史的计数障碍与校准精度 |
| [第十五轮结构化上界与 Lean](research/stage15/README.md) | 短矩阵、原数证书恢复、按块传递可行区间、一般输入的强化价格反馈 |
| [第十四轮算法上界与 Lean](research/stage14/README.md) | 四槽参数的严格改进、双覆盖市场、缩放最小割和精确原型 |
| [第十三轮矩阵乘法迹与 Lean](research/stage13/README.md) | 双侧块编码的下界、匹配构造与一般 LP 的研究路线 |
| [第十二轮有理输入与 Lean](research/stage12/README.md) | 有理数据上的实际困难路径和控制步数条件 |
| [第十一轮乘除下界与 Lean](research/stage11/README.md) | 最坏至少 $mn$ 次乘除及达到下界的计费模型 |
| [第十轮预处理下界与 Lean](research/stage10/README.md) | 可微矩阵缓存和在线乘除次数的权衡 |
| [第九轮算术下界与 Lean](research/stage9/README.md) | 固定目标与右端的实际 LP、比较程序及乘除门计费 |
| [第八轮验证与文献](research/stage8/README.md#复现与证据) | 独立精确实验、各命题的证据与适用范围 |

第九至二十一轮共用 [Lean 项目](lean)。安装 `lean/lean-toolchain` 指定的工具链后，在仓库根目录执行 `(cd lean && lake exe cache get && lake build)` 即可构建全部证明。各轮报告给出逐模块内核重放命令和带源码哈希的公理审计记录。

原始 ZIP 的 SHA-256 为 `f018342b12d2cff24cd8b4995b51dbee0a8c2099e483de42b7f80b2e4ea99739`。执行 `python3 assets/verify.py` 会核对 ZIP、自带清单的 58 个条目和全部 59 个解压文件。另加 `--upstream` 可核对引用的 19 个公开 TeX 文件。第七轮清单存的是每个上游 Git blob **再附加一个 LF 字节**后的 SHA-256；按此约定 19 项均吻合。该脚本同时打印各上游文件的原始 SHA-256。[来源清单](assets/stage7/source_manifest.json)

</details>
