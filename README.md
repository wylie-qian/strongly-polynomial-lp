# 强多项式线性规划研究

这个私有仓库保存第六、七轮的原始研究资产，以及基于 OpenAI 2026 年 11 月 24 日预印本的后续独立研究。固定原稿提交为 `92b516ef8e2abf66c3db7aa31438d3010bc7956f`。[原论文](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/README.md)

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
