# 强多项式线性规划研究

这个私有仓库保存第六、七轮的原始研究资产，以及基于 OpenAI 2026 年 11 月 24 日预印本的后续独立研究。固定原稿提交为 `92b516ef8e2abf66c3db7aa31438d3010bc7956f`。[原论文](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Strongly-polynomial-linear-programming-November-24-2026/README.md)

**第十八轮提出“均匀商市场、拆组时重启”的新算法：全程非锚类型数至多四类时总界为 $\widetilde O(N^{29})$，至多五类时为 $\widetilde O(N^{30})$；通用纸面上界仍为 185.86 次方。** 每组只保留一个虚拟需求，拆组后重新建立虚拟候选池；稳定轮和拆组轮都使同一加权虚拟候选势至少缩小四分之三。四类每价连校准落在 $N^{23}$ 内，五类每价为 $N^{24}$、但总报价数减少后仍到总 30 次方。新策略本身在一个真实零价实例中第 11 轮达到六类，明确触发后备，故不能把类型限制当成一般定理。[第十八轮研究与复核](research/stage18/README.md)

本轮还新增每价 $\widetilde O(N^{22})$ 的四类给定价格认证器：检查 30 个整类单位方向即可保证任意下一回复最多保留 $9/16$ 候选对，允许拆分旧类。原物理均匀市场已完成 22 轮真实轨迹，其中连续 19 个四类报价；它的四类受限总界是 33。新、旧候选池的权重与势分开记录。新增 40 条 Lean 定理，13 个本地模块的内核重放和整库构建通过。

第十七轮把通用 LP 的纸面总上界从约 198.86 次方降到 185.86 次方，标量项从约 192.86 降到 181.86。本项目在可寻址的混合计算模型中推导此账本，已计入定价、显式位工作、重启和证书恢复。若对所有真实历史都能将合格提价、候选维护及判空压到每轮 $\widetilde O(N^{23})$，全程可到 30 次方，这个通用接口仍未证明。[第十七轮成本来源](research/stage17/ledger.md)

| 资产 | 内容 |
|---|---|
| [原始 ZIP](assets/lp_structure7_proofs_2026_11_26.zip) | 收到的归档原件 |
| [第七轮报告](assets/stage7/lp_structure7_2026_11_26.md) · [第六轮报告](assets/stage7/lp_structure6_2026_11_26.md) | 原始数学推导与尚缺的算法接口 |
| [原 Lean 项目](assets/stage7/lean) | 固定依赖、源码、原构建日志、319 条具名定理清单及公理审计 |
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

第九至十八轮共用 [Lean 项目](lean)。安装 `lean/lean-toolchain` 指定的工具链后，在仓库根目录执行 `(cd lean && lake exe cache get && lake build)` 即可构建全部证明。各轮报告给出逐模块内核重放命令和带源码哈希的公理审计记录。

原始 ZIP 的 SHA-256 为 `f018342b12d2cff24cd8b4995b51dbee0a8c2099e483de42b7f80b2e4ea99739`。执行 `python3 assets/verify.py` 会核对 ZIP、自带清单的 58 个条目和全部 59 个解压文件。另加 `--upstream` 可核对引用的 19 个公开 TeX 文件。第七轮清单存的是每个上游 Git blob **再附加一个 LF 字节**后的 SHA-256；按此约定 19 项均吻合。该脚本同时打印各上游文件的原始 SHA-256。[来源清单](assets/stage7/source_manifest.json)
