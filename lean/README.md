# Collatz 逆树的统一指数 · Lean 4

2026 年 12 月 17 日　研究稿 v2　·　尚未经过外部同行复核

本工程证明捷径映射在所有整数单位终点上的逆像增长率为 $4/3$。单位终点指 $3\nmid t$，包括负数和周期点。完整逆树和剪枝逆树的 $k$ 次方根都一致收敛。所针对的陈述是 [Applegate 与 Lagarias 原文的 Conjecture B 和 C](https://websites.umich.edu/lagarias/doc/applegateI.pdf)。C′ 的常数因子、正向轨道最终到达 1 均不在这些定理中。

## 先看终点陈述

| 文件 | 检查内容 |
|---|---|
| [Statement.lean](Ternary/Statement.lean) | 只用整数奇偶、函数迭代、集合基数、上下确界和极限写出问题。`ApplegateLagarias.uniform`、`.conjecture_B`、`.conjecture_C` 都没有未兑现的模型假设 |
| [LeafRecursion.lean](Ternary/LeafRecursion.lean) | 按逆树分支递归计数。证明 `leaves_eq`，再在一个完整周期内证明 `conjecture_C_by_leaves` |
| [Results.lean](Ternary/Results.lean) | `Clock.block_bound` 已填入 `Shortcut.FiniteBlockLower`，给出无条件上下界及转入整数后的极限 |
| [PUBLIC.txt](PUBLIC.txt) | 关键定义、类型和公理的 Lean 输出。另用 [public_check.txt](public_check.txt) 完全展开数数对象，交给 Lean 检查类型 |
| [HANDOFF.md](HANDOFF.md) | 两侧证明、稿件与文件的对应、两个旧稿疑点和范围说明 |
| [ENTROPY.md](ENTROPY.md) | 早期卷积、熵、滑动窗口与分组定理的详细说明 |

## 从源码重放

Lean `v4.36.0`，mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在解压后的项目根目录运行以下命令。开始时先保持文件原样，以便比较哈希。准备依赖需要已安装 elan 及网络，或已缓存的对应依赖。

```bash
python3 -B verify.py
lake exe cache get
lake build Ternary
lake env lean Audit.lean
lake env lean --stdin < public_check.txt
```

也可在依赖就绪后直接运行 `python3 -B verify.py --build --kernel`。它会重建项目、对比公理和声明输出，并对每个证明模块启动独立的单线程 `leanchecker` 进程。`verify.py` 单独运行只核验包内容和已存日志。`.lake` 不随包分发。

## 复核记录

- [BUILD.txt](BUILD.txt) 为仅共用第三方依赖缓存的干净目录构建。共 4,732 个 jobs，零警告。工程有 66 个证明模块，一个汇总入口及一个公理入口。合计 68 个 Lean 文件、10,323 行。
- [Audit.lean](Audit.lean) 与 [AXIOMS.txt](AXIOMS.txt) 覆盖 500 条公开定理。每条输出都在 `propext`、`Classical.choice`、`Quot.sound` 的子集内。项目源码无 `sorry`、`admit`、`axiom`、`unsafe`、`implemented_by`、`native_decide`。
- [KERNEL.txt](KERNEL.txt) 记录逐模块重放。第一版中整包并发重放曾在 WSL 崩溃，本版使用逐个进程的方法。该检查把每个模块新增的声明交给同一个 Lean 内核，复用已经导入的环境，没有从空环境重验整套 mathlib，也没有调用外部独立证明器。

该结果尚未发表，未做首创性认定。独立审稿应先查映射、终点范围、是否允许提前访问、剪枝定义、量词顺序，再检查代码与推导的对应。
