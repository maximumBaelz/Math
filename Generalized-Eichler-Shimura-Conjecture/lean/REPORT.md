# 广义 Eichler–Shimura 形式化核验记录

2026 年 12 月 30 日 · 第三版 · Lean 4.34.1 · Windows x86-64

**算术主结论已由 Lean 从指定的 gln 声明推出。** 在此基础上，加入 gln 中的循环范数定理和 Rosati 定理，可证明指数为 2 时在所有有限处都有潜在好约化，所有单值算子为零。平凡中心特征下，主系列性质和导子指数的偶性只可能在同一个有理素数上方的一组有限素位尚待判定。这组素位可能多于一个。

## 从哪里读起

1. [ESNumberFields.lean](ESNumberFields.lean) 中的 `number_fields π hp` 只要求上游模型中的数域、尖点表示和 [ParallelTwo](ArbitraryES.lean)。它包含秩二、酉性和无穷处的参数条件。数域按照 gln 的 `Fld` 约定在代数闭包中表示。
2. [ESArithmeticReduction.lean](ESArithmeticReduction.lean) 的 `arithmetic_and_reduction` 在同一个匹配对象上汇总了算术结论、局部单值和各项排除判据。这里的两个额外输入 [CyclicNormLaw](ESHasseFinite.lean) 和 [RosatiStatement](ESRosatiTrace.lean) 取自 gln 的其他模块。[联合类型检查](supplement/ESFromGlnStatements.lean) 已将两条定理按原声明作为参数代入，并通过 Lean 检查。
3. [ESResidualCriteria.lean](ESResidualCriteria.lean) 定义了完整的局部与循环扩张结论 `Consequences`。主定理最后三项分别在双剩余特征、例外集为空或有纤维比较时推出它。它们是三个充分条件。主定理没有断言其中之一对每个匹配对象都成立。

## 逐项对照论文

| 论文部分 | 已检查的结论 | 适用范围 |
| --- | --- | --- |
| 定理 1 的算术部分 | [ExactResult](ESResults.lean) 给出系数域、维数、导子、欧拉因子和好约化判据。[Lie 分裂](LieFactorB.lean) 和[次数判据](ESDegree.lean) 给出分裂及指数限制。存在实嵌入时指数为 1。 | 使用 gln 的对应及其既定术语。 |
| 定理 1 的单值判据 | [monodromy_alternative](ESPotentialGlobal.lean) 证明任意一个有限处的单值算子非零就有 \(d=1\)。 | 使用两条补充的 gln 定理。无需假定平凡中心特征。 |
| 定理 1 的离散系列与非平方导子判据 | [LocalData](ESMain.lean) 包括完整判据。[two_characteristics](ESGlobalCyclic.lean) 在两个不同有理剩余特征处均有不分裂见证时推出它。[新判据](supplement/ESLocalDegreeOne.lean) 还覆盖了下节说明的情形。 | 平凡中心特征。一般情形还须在剩余素位排除非交换局部作用。 |
| 引理 2、定理 3、引理 4 | 匹配对象的潜在好约化已完成。[纤维上的局部计算](ESLocalTheorem.lean)、[显式模型](ESExplicitLocal.lean) 和[奇数次中心的计算](ESOddLocal.lean) 证明了给定比较数据后的限制。 | 对独立给定的局部阿贝尔簇，尚需从几何假设构造约化模型和特殊纤维数据。 |
| 推论 5 | [global_of_local_tate](supplement/ESGlobalOfLocal.lean) 对任意数域从潜在好约化和局部结论推出全局循环扩张、次数界及相应最小性。[cyclic_outside](ESCyclicComplement.lean) 对匹配的四元数分支在剩余集合外给出同一个循环扩张。 | 前者要求每个坏处有一份满足交换性、惯性循环性和欧拉函数整除条件的 Tate 表示，后者不要求输入特殊纤维。 |
| 引理 6、推论 7 | [Taylor.taylor_from_single_parameters](ESTaylorSingleParameters.lean) 给出匹配的自守表示、阿贝尔簇的幂、光滑固有模型和好素处点数。每个好素处只需一组局部参数。[外幂迹公式](ESAbelianTraces.lean) 已在项目内证明。 | 尚需从具体的 \(Y_1(\mathfrak N)\) 上同调构造周期检验、边界坐标、普通与紧支上同调比较及调和表示，并验证 Hecke 作用及谱条件。 |

## 本版的局部判据

记 \(K\) 为底域，\(E\) 为系数域，\(g=[E:\mathbb Q]\)，\(I\) 为表示的导子理想。以下取平凡中心特征和 \(d=2\)。

- [坏素处](ESResidualCriteria.lean)的局部逆欧拉多项式为 1。若剩余特征 \(p\) 满足 \(p-1\nmid 2g\)，则导子指数恰为 2。若两个奇数指数位于不同有理素数上方，则 \(d=2\) 被排除。
- [ResidualPlace](ResidualA.lean) 要求该处整除导子，所有有限不分裂见证都处于同一剩余特征，归一化的 Frobenius 迹平方均为代数整数，且两个已有检验均未排除此处。[ESOne](ESOne.lean) 在每个剩余素位仅需一个 \(\ell\ne p\) 的匹配分量和一个 [CommonModel](ESInputs02.lean)。所需比较包括同一特殊纤维上四元数代数、惯性与 Frobenius 的相容作用以及 Brauer 类的局部比较。现有证明没有从一般几何数据构造这份比较。
- [局部嵌入判据](supplement/ESLocalDegreeOne.lean) 证明若 \(K\hookrightarrow\mathbb Q_p\)，则该 \(p\) 不能承载上述例外。只要对所有 \(p-1\mid 2g\) 的有理素数都有这样的嵌入，就有 \(I\) 为平方理想。特别地，\(E=\mathbb Q\) 时只需检验 2 和 3。若对每个 \(v\mid I\)，要么有上述嵌入，要么 \(p\ge5\) 且 \(q_v=p^2\)，则在 \(E=\mathbb Q\) 时可推出全部 `Consequences`。
- [循环扩张](ESCyclicComplement.lean)可同时覆盖任意避开剩余集合的素位集。令 \(M\) 为所选坏处惯性阶的最小公倍数。所有满足这些好约化要求的有限扩张次数都被 \(M\) 整除。可取循环扩张次数为 \(M\) 或 \(2M\)，后者只可能在 \(8\mid M\) 时需要。有理系数时最小次数为 \(M\)，且 \(M\mid12\)。

## 核验范围

| 构建 | 通过文件数 | 受检模块 | 全部声明 | 其中定理声明 | 间接依赖上游占位的定理声明 | 警告 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [主工程](checks/statement.json) | 317 | 310 | 4,427 | 3,207 | 657 | 24 |
| [补充核验](checks/supplement.json) | 5 | 4 | 85 | 38 | 9 | 0 |
| [独立 Mathlib 复验](checks/mathlib.json) | 91 | 88 | 1,281 | 925 | 0 | 8 |

主工程和补充核验合计通过 **322 个不同文件**。其中 314 个受检模块，8 个诊断模块。独立复验的 91 个文件已计入主工程。声明数包括自动生成的辅助声明。警告涉及未使用的变量、化简参数和策略写法。第二版的 242 个 Lean 文件和原验证程序均已逐字节比对。主工程复核时使用了相同输入的增量缓存。补充核验在新目录中完整重编译。

[主工程审计](ExtendedAudit.lean)和[补充审计](supplement/SupplementAudit.lean)逐项检查 4,512 个声明，未发现本地新增公理或直接使用证明占位。3,245 个定理声明中，666 个间接依赖上游声明文件中的 `sorryAx`。[独立审计](PureAudit.lean) 的 925 个定理声明均无此依赖。审计可以检查证明依赖，无法判断某个几何假设能否由更弱的前提推出。

本次按约定使用 [gln 固定版本](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474) 的 `Challenge.olean`。该文件对应的 `Challenge.lean` 只发布定理声明。主工程[跟踪了 112 个结果](checks/theorems.tsv)，并[列出上游依赖名称](checks/upstream.tsv)。例如，`arithmetic_and_reduction` 的类型能追溯到 9 条直接含占位的上游声明，计入证明后为 198 条。这个数字不能用于估计还需证明的数学步骤。

本机没有完整的上游证明库，本次未重建。另附的[范数定理](full-gln/ESHasseFull.lean)、[Rosati 定理](full-gln/ESFullRosati.lean)和[整合入口](full-gln/ESFull.lean)引用该库的实际证明，这 3 个文件未在完整库下编译，不计入通过数。上表中的联合类型检查覆盖了把两条定理的声明转换为项目所需输入的步骤。

[复跑方法](README.md) · [所有分发文件的哈希](SHA256SUMS) · [主工程审计输出](checks/statement/ExtendedAudit.log) · [补充审计输出](checks/supplement/SupplementAudit.log)

本版只更新本地 Lean 交付物，论文、旧压缩包和公开仓库均保持原样。