# 三维网格图猜想 1 的端到端 Lean 证明

[连续单射的最小值](src/MinimumEmbedding.lean#L26) · [命题 3 的三条等式](src/GridConjecture.lean#L118) · [从给定嵌入恢复旋转](src/GridRecovery.lean#L303) · [验型](Audit.lean) · [内核记录](records/kernel.txt) · [审稿记录](REVIEW.md)

本项目证明 Christian Millichap 与 Fabian Salinas 在 [Embedding Grid Graphs on Surfaces，第 16 页猜想 1](https://arxiv.org/pdf/2104.12270v2#page=16) 中所说的三个上界全部取等。这里的亏格是使网格能连续单射到标准闭可定向曲面的最小非负整数。证明也给出达到该值的嵌入，以及任一最优嵌入的胞腔性。

## 最直接的验收方法

打开 [MinimumEmbedding.lean](src/MinimumEmbedding.lean#L26)，检查 `GridGenus.Top.MillichapSalinas.sharp` 的陈述。它直接对连续单射的可达亏格集合断言 `IsLeast`，包含可达性和对一切竞争者的下界。三个参数 x、y、z 均为正整数，分别是三条路径的**边数**。每根轴的顶点数为相应参数加一。猜想要求至少一个参数是偶数，轴的顺序任意。

| 边数的奇偶性 | 令 γ 为最小可定向亏格 |
|---|---|
| 只有一个偶数，记该边数为 e | 4γ + e = xyz |
| 两个或三个偶数 | 4γ = xyz |

[all_orders](src/GridConjecture.lean#L193) 证明无除法、无减法的版本。[optimal](src/MinimumEmbedding.lean#L45) 证明任意达到这一数值的连续单射在所有同胚模型中都最优，且它自己的补集分支是开圆盘，并有有限切弧分解。全奇的情形在猜想 1 之外，通用的 [grid_end_to_end](src/GridConjecture.lean#L59) 也覆盖该情形，该定理的 A、B、C 计算顶点数。

### 与论文的逐式对应

[gamma](src/GridConjecture.lean#L83) 直接对所有连续拓扑嵌入能达到的亏格取下确界。[least](src/GridConjecture.lean#L91) 证明下确界在集合内。[conjecture_one](src/GridConjecture.lean#L118) 按[原文命题 3 的次序](https://arxiv.org/pdf/2104.12270v2#page=8)给出三条带除法的等式。在它之前，证明还把 1 移到左侧、等式两边同乘 4，排除了自然数除法取整和减法截断造成的假等式。

| x、y、z 的奇偶性 | 与 4(γ(x,y,z)+1) 相等的表达式 |
|---|---|
| 奇、奇、偶 | 4γ(x,y,z−1) + (x+1)(y+1) |
| 奇、偶、偶 | 4γ(x,y−1,z−1) + (x+1)(y+z) |
| 偶、偶、偶 | 4γ(x−1,y−1,z−1) + xy + xz + yz |

[第 9 页第二式](https://arxiv.org/pdf/2104.12270v2#page=9) 的第二个参数和减号之间多了一个逗号。按三维网格及原证明的缩短方式，第二、三根轴各减一。这里形式化的是作者给出的取等表述。上界由独立的旋转构造实现，未逐步复刻论文的加柄操作。

## 从任意嵌入到原网格下界

1. **固定图和曲面。** [gridLines](src/GridLines.lean#L23) 是实三维空间中所有相邻整点间的闭单位线段之并。[gridLinesHomeo](src/GridLines.lean#L225) 把有限图商空间与之逐点对应。[曲面模型](src/Local01.lean#L3245) 是闭盘沿周界配边所得的商。正亏格使用标准交换子配边，亏格零使用二边形。[HasGenus](src/Local01.lean#L3364) 的含义是与该模型同胚。[continuous_embedding](src/MinimumEmbedding.lean#L13) 用紧性和 Hausdorff 性把连续单射提升为拓扑嵌入。
2. **剖分给定的图像。** 由 [finiteGraphTriangulation](src/FullYoungs.lean#L34) 得到以原图像为子复形的有限铺砌。这个步骤使用已证明的平面延拓、插弧和相对剖分。输入映射可以是任意拓扑嵌入，无需提供铺砌或局部线性证书。
3. **识别原顶点和边。** 每个网格顶点至少有 [三条出边](src/GridRecovery.lean#L40)。[branch](src/EdgeIntervals.lean#L361) 用区间中不能嵌入三叉的事实排除顶点落在细边内部的可能。[along](src/EdgeIntervals.lean#L428) 和 [between](src/EdgeIntervals.lean#L467) 把每段限制到一条原边并排除折返。[outgoing](src/EdgeIntervals.lean#L626) 利用标记点有限性得到首段。[chain](src/EdgeIntervals.lean#L670) 得出每条细边的方向、坐标及每条原边的首段。
4. **消去二度顶点。** [spin](src/CollapseChains.lean#L158) 把首段处的轮转搬回原有向边。额外顶点恰有两个方向。[continue_edge](src/CollapseChains.lean#L184) 证明沿原边继续时坐标严格增加，所以不会有仅由细分点构成的面轨道。[faces](src/CollapseChains.lean#L216) 双向比较面可达性。[suppress_counts](src/CollapseChains.lean#L327) 证明消去 n 个顶点同时少 n 条无向边、面轨道数不变。[suppress_deficit](src/CollapseChains.lean#L357) 给出欧拉亏量相等。
5. **接入组合下界。** [restriction_le](src/GridRecovery.lean#L153) 先控制擦除铺砌中其余边和无保留边顶点带来的变化。[recover_embedding](src/GridRecovery.lean#L303) 对每个给定嵌入构造原网格的 [Rotation](src/Orbits.lean#L113) 和面列表。若环境亏格为 k，旋转亏格为 j，则 2j + ABC + F = 2 + E，且公式值 ≤ j ≤ k。左边来自 [grid_genus](src/GridTheorem.lean#L66) 及[组合下界](src/Minimum.lean#L67)，右边来自限制不等式、细分消去和曲面的欧拉公式。[Induced](src/GridRecovery.lean#L267) 通过给定映射到其像的逆同胚记录来源。
6. **证明可达与最优性。** [upper_continuous](src/TopologicalGenus.lean#L216) 构造嵌入。[grid_attained](src/GridConjecture.lean#L28) 用曲面分类和欧拉亏格一致性把它送到预测亏格的标准曲面。[grid_least](src/GridConjecture.lean#L40) 合并上下界。[grid_minimum_cellular](src/GridConjecture.lean#L46) 再用 Youngs 定理和切弧分解处理最优嵌入的原补集。一般嵌入的面轨道数无需等于补集分支数。

## 机器验收

本次在 Lean 4.32.2 中重放了 **127 个模块的 14,139 条新增安全声明**。[验型文件](Audit.lean) 展开实际网格的坐标、亏格的下确界定义、连续单射和三个等式。[公理报告](records/axioms.txt) 及 [独立验型输出](records/audit.txt) 均核对了 39 项声明。未发现占位证明或附加公理。允许的公理只有 `propext`、`Classical.choice`、`Quot.sound`。

[Replay.lean](Replay.lean) 从已导入的 Lean、Std 和 Mathlib 基础环境出发，重放项目中的安全声明，拒绝项目新增公理。按 Lean 重放规则排除了 16 条编译器生成的 `_unsafe_rec` 辅助声明，名单在[完整日志](records/kernel.txt)中。六次传递依赖检查覆盖猜想等式、通用定理、连续单射的最小值、达到预测值时的最优性、Youngs 定理和全部新增安全声明。猜想等式本身的遍历访问了 41,717 个常量，并要求路径实际经过消去、恢复、组合定理和连续上界等指定声明。验收使用同一 Lean 内核，信任基础包括固定的外部依赖。详见 [执行摘要](records/verify.txt)。

本机复用了 122 个与先前 Youngs 工程源码、对象哈希匹配的模块。新增 5 个模块先单独编译，又在另一个空输出目录从发布源码重编，五份产物均与重放所用文件逐字节相同，见 [复编记录](records/rebuild.txt)。全部 127 个对象都经哈希核对和内核重放。未在另一台机器重新下载并构建 Mathlib。该项目未经外部同行评审，不据此判断发表优先权。

## 在新环境复现

使用 elan、Git 和 Python 3.10 或更高版本。进入解压后的 `grid432` 目录，运行下列两条命令。初次获取外部依赖需要网络及足够的磁盘空间。

```sh
lake exe cache get
lake env python verify.py
```

[工具链](records/toolchain.txt) 与 [依赖锁](lake-manifest.json) 固定了版本。默认 [verify.py](verify.py) 先核对 [源码清单](modules.json)，然后在新目录依次编译全部模块、检查公开陈述并重放。若系统使用 `python3`，请相应替换命令中的 `python`。只运行 `python verify.py --sources-only` 会检查文件与导入关系，不会执行 Lean。压缩包不含工具链或编译产物。[对象指纹](records/objects.json) 只用于原机缓存复核。

Jordan–Schönflies 部分使用 Álvaro Begué 的 [schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean/tree/05a43d29cde026618777db3d4e4316204ccca237)。所需证明源文件已随包提供。分组合并方式、上游许可证和原始文件哈希见 [NOTICE](NOTICE.md)。[旧版定义对照](records/statements.txt) 记录了 Youngs 阶段从 Lean 4.19.0 迁移时的检查。
