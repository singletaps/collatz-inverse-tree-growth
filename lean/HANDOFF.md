# 审稿入口与逐项证明范围

以 [Applegate 与 Lagarias 原文](https://websites.umich.edu/lagarias/doc/applegateI.pdf) 为陈述基准。数学推导见本轮英文稿 `Uniform-growth.tex`。本页所列模块均在 `Ternary/` 内。

## 1　先检查定义，暂时不看证明

[Statement.lean](Ternary/Statement.lean) 使用 `ApplegateLagarias` 命名空间，所有终点取自 $\mathbb Z$。偶数映射到 $x/2$，奇数映射到 $(3x+1)/2$，每次花费一个时间单位。设

$$
A_k(t)=|\{x\in\mathbb Z:T^k x=t\}|,\qquad
A^*_k(t)=|\{x\in\mathbb Z:T^k x=t,\ 3\nmid x\}|.
$$

- `finite` 验证两个集合都有限，排除 `Set.ncard` 在无限集合上的约定值。未加首次到达、非周期、轨道逃逸或终点大小的假设。
- `uniform` 的量词依次是 $\forall\varepsilon>0$、$\exists k_0$、$\forall k\ge k_0$、$\forall t\in\mathbb Z$、$3\nmid t$。同一个 $k_0$ 适用于全部单位终点，允许 $t$ 随 $k$ 改变。
- `conjecture_B` 对应原文 (1.4)–(1.5)。`conjecture_C` 对应原文 (2.1)、(2.7)–(2.11) 及 Conjecture C。$k$ 次方根趋于 $4/3$ 与正计数的 $(4/3)^{k+o(k)}$ 等价。`extrema_attained` 验证上下确界均取到。
- [LeafRecursion.lean](Ternary/LeafRecursion.lean) 另按 (2.2) 实现从单位根翻倍、模 9 余 2 或 8 时增加奇逆分支的递推。`leaves_eq` 证明与集合基数相同。`periodTotals_eq` 证明一个周期的极值集合和全整数集合相同。`conjecture_C_by_leaves` 直接使用这版陈述。

[public_check.txt](public_check.txt) 最后一项检查没有用项目定义的映射、计数和量词缩写。这个显式类型直接由 `ApplegateLagarias.uniform` 提供证明。[PUBLIC.txt](PUBLIC.txt) 记录编译器看到的定义和定理类型。

## 2　数学主线对照

下面的节号和公式号均指新版英文稿。未标命名空间的条目为文件名。

| 环节 | Lean 模块和可检查声明 | 为什么需要 |
|---|---|---|
| 第 2 节的字与同余 | Words、Paths、Digits、Shortcut、Enumeration、Pruned | 实际正指数字的正向列表与逆向字次序相反。`mem_pre` 消除有限搜索边界，`realize_pruned` 处理额外一位，`word_inj` 排除重复，`enumeration` 给出带权计数 |
| 第 3 节的卷积 | Gibbs、Rigidity、Windows、Flattening、Envelope | `ModBlock.envelope_affine` 的假设是全局和条件窗口上界。Lean 用重叠窗口求和，正文给出偏移分块法。详见 [ENTROPY.md](ENTROPY.md) |
| 第 4 节的统一性 | ScheduledCode、ScheduleSplit、ScheduleWindows、ScheduleEnvelope、ScheduleGain、SchedulePeak | `ScheduledCode.count_bound` 在充分大长度后统一量化所有时间表和所有剩余类。时间表无需概率测度 |
| 第 4.3 节的上界 | Geometric、Rows、GeometricGrouping、GeometricEnvelope、GeometricPeak、GeometricCount | 有限截断 $K\ge5$，字母最大质量不超过 $1/3$，总次数超过 $20n$ 的概率不超过 $3^{-n}$。统一阈值允许直接取 $K=k$。`Shortcut.uniform_upper` 控制所有自然数终点 |
| 第 5 节的矩形 | Discount、Rectangle、Affordable | `one_step` 对任意行列分布证明幂不等式，`iterate` 控制每一节点可变的分割，`affordable` 得到预算内输入对的下界 |
| 第 6 节的修正 | Packet、Residual、Trial、Assemble、Labels、LiveTree | `repair_correct` 、`recover_inputs`、`digit_add`、`label_split` 与 `unit_tree` 逐步保证同一子矩形能共用一次修正 |
| 第 7 节的叶子上限 | Tile、TileSchedule、LeafCap | `Tile.scheduled` 将时间表实例化为实际正指数字。`leaf_cap` 任取同叶的一列控制行数、任取一行控制列数。时间表的选择不需付额外枚举因子 |
| 第 7 节的计数与极限 | BlockCount、Growth、UniformLower | `inject_winners` 把输入对注入整数起点，`count_units` 用最多一次额外逆向翻倍。`Clock.positive_words` 用 Pascal 递推产生足量不同的正整数组合 |
| 第 8 节的整数与极值 | IntegerTree、IntegerRates、Extrema、Results、Statement、LeafRecursion | 周期平移双射保留奇步数与模 3 性质。`IntegerTree.representative` 给全体整数选自然数代表，`Upper.squeeze` 与 `uniform_roots` 完成极限 |

Lean 中的实数对数使用自然底，换成以 3 为底时需除以 $\log 3$。

### 顶层无附加假设的检查

单独看 `Shortcut.uniform_growth_of_blocks` 仍会看到 `FiniteBlockLower` 这一前提。在 [UniformLower.lean](Ternary/UniformLower.lean) 里 `Clock.block_bound` 已证明该完整命题。在 [Results.lean](Ternary/Results.lean) 里 `Shortcut.finite_block_lower` 直接由这一证明构成。最终的 B、C 不带这项假设。上界的分析前提也已经在 `GeometricCount` 以前逐项实例化。

数值参数为内部字母数 $a$、块宽 $d=2a+2$、$M=3^d$、$N=\binom{4a-1}{a-1}$、修正成本 $E=2M$、$R=(8M)^E$、$p=2R^2$。先固定 $a$ 和这些常数，再令轮数 $r$ 增加。$N>M$ 时最终有

$$
N^{2r}\le 2(4M)^r A^*_{(4d+1)r+1}(t).
$$

由 $256>243$，所有充分大的 $a$ 都满足条件。先挑选使指数超过任意给定 $b<4/3$ 的有限 $a$，再把等差时间上的估计插值到全部大步数。没有显式可行的统一起效步数。

## 3　与上一版的关系

- 前稿 `Clock.tex` 的式 (12) 在 [Alternating.lean](Ternary/Alternating.lean) 的 `stream_bound` 中按相邻两块合并的 Horner 形式核验。`fixed_difference` 证明两种输入的填充字余数之差是对应交替和之差的三倍。
- 该稿式 (17) 单独在 [FrozenDigits.lean](Ternary/FrozenDigits.lean) 的 `trial_same`、`hits_pair` 和 `frozen_product` 核验。这里是沿一条记录冻结时间表，然后重算均匀输入空间中的前缀比例。没有把这些比例当作整个自适应联合过程的边缘概率。零质量前缀按 Lean 实数除零约定处理。对正质量记录就是原来的条件概率公式。
- 两个旧稿核查各有自己的输入表示，没有声明两者一般情形下的函数等式，也没有将整个旧稿耦合过程打包成一个主定理。新版上下界直接使用矩形估计，`Statement` 的导入链不需要 `Alternating` 或 `FrozenDigits`。
- `Syracuse.limits` 覆盖任意有限正指数字母律。`Syracuse.Geometric.full_peak_limit` 和 `full_moment_limit` 另对真实可数字母律 $\pi_e=(1/4)(3/4)^{e-1}$ 证明相应极限。后两者用于扩展前稿，主定理的上界本身只用一致有限截断。
- 本工程没有认证所有指数尾字母律的通式、前稿固定总次数的整个曲线、C′ 的常数因子、非平凡周期排除或正向收敛。
