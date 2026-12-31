# 本轮审稿与验收范围

三位智能体分别只读核查不同的证明段落。以下为本轮复核要点及相应的源码位置。审稿时已有从细分消去到猜想三条等式的四个新模块。随后增加的 [MinimumEmbedding](src/MinimumEmbedding.lean) 由 Lean 编译、独立验型和内核重放检查。三位智能体没有分别重编整个工程，也没有独立审完所有外部库。

## 审稿一　两个有限图表示之间是否预设了细分

[Book](src/EdgeIntervals.lean#L26) 对有限图各自的参数化施加端点及内部相交要求。它不假设一种表示是另一种表示的细分。[Join.book](src/EdgeIntervals.lean#L225) 从商空间同胚验证条件。原图表示来自实三维网格，另一个表示来自相对剖分后保留的图像。

[branch](src/EdgeIntervals.lean#L361) 依赖每个原顶点都有三条不同的出臂。若顶点位于一条新边的内部，三条臂中的两条必走向区间的同一侧，会在顶点外相交。这个引理不能直接推广到任意含二度顶点的图。网格每轴至少有两个顶点，[branched](src/GridRecovery.lean#L40) 在每个坐标方向都给出了一个邻点。

[between](src/EdgeIntervals.lean#L467) 利用中间值性质和内部单射排除折返及同端点细边。[outgoing](src/EdgeIntervals.lean#L626) 从有限集得到标记点一侧的空隙，覆盖参数零，另一方向由反转处理。结论只需要像集和定向，不要求参数映射仿射。

## 审稿二　压缩会不会漏面或算错亏格

[额外顶点](src/CollapseChains.lean#L148) 恰有两个方向。沿面走到额外顶点时必须继续沿原边前行，参数严格增加。有限性保证 [follows](src/CollapseChains.lean#L196) 能走到原顶点处的首段。[faces](src/CollapseChains.lean#L216) 双向证明面轨道的可达关系。[suppress_counts](src/CollapseChains.lean#L327) 中的覆盖等式保证没有脱离所有首段的面。证明需要轨道对应和计数，不需要给出最小正返回步数。

两次删除操作的效果不同。删除铺砌中未选的边会把没有保留边的顶点一起去掉。若有 s 条补边、z 个这类顶点，面数满足 F全 + 2z ≤ F保留 + z + s。结合顶点数相差 z、边数相差 s，可得 [restriction_le](src/GridRecovery.lean#L153)。随后只消去保留图中的二度细分点，此时[欧拉亏量严格相等](src/CollapseChains.lean#L357)。这里的面数始终指旋转系统面轨道数。

## 审稿三　原嵌入、曲面模型及论文陈述

[Induced](src/GridRecovery.lean#L267) 用原映射到其像的逆同胚识别参数。[Reads](src/GridRecovery.lean#L76) 逐个有向边核对轮转。[recover_embedding](src/GridRecovery.lean#L303) 把这些信息作为输出。没有额外要求原映射已装备细分、相容铺砌或开盘面。

[grid_attained](src/GridConjecture.lean#L28) 给出实际嵌入，[grid_least](src/GridConjecture.lean#L40) 保证取下确界的集合非空，消除了空集下确界的风险。曲面按与标准闭可定向多边形商同胚定义。这里无需从裸二维流形公理出发，重新推导任意抽象流形的分类。

[原文猜想 1](https://arxiv.org/pdf/2104.12270v2#page=16) 明说要证明命题 3 的三个上界取等。[递推](src/GridConjecture.lean#L97) 按边数记路径长度，第二项依三维语义将两根偶数轴各减一。全部轴顺序由 [axes](src/GridConjecture.lean#L152) 和 [all_orders](src/GridConjecture.lean#L193) 处理。本证明独立给出上界嵌入。论文加柄的具体空间施工没有作为 Lean 中的对象逐步重建。

## 机器复核

[Audit.lean](Audit.lean) 独立写出网格坐标、可达亏格、三条递推及连续单射的最小值。这样，即使某个辅助定义被弱化，也必须通过这些类型检查。[Replay.lean](Replay.lean) 检查重放后的声明依赖和可达公理，并要求指定的关键引理可从目标实际到达。[执行记录](records/verify.txt) 和 [重放详情](records/kernel.txt) 可交叉核对。检查覆盖给定形式化陈述，数学模型与论文的对应仍可接受外部复核。
