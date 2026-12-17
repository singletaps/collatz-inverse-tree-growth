# 熵、刚性、平坦化与分组极限的形式化说明

本文解释 v1 的通用熵模块，这些模块在 v2 中原样保留。v2 另用 `Geometric` 系列证明了参数 $1/4$ 的无界几何字母律，并已完成整数逆树主定理。以下关于尚未构造无限字母表实例的说明仅指 `GroupedModel` 本身。当前完整边界请见 [HANDOFF.md](HANDOFF.md)。

对应稿件 `Collatz-Two-Clusters/Two-clusters.tex`。以下名称均在 `Ternary` 命名空间下，前缀 `ModBlock.` 表示子命名空间。文中 $\log$ 表示自然对数。用 $\log p$ 除熵、散度或互信息即可恢复稿件第 2–3 节的单位。

## 已证明的接口

| 稿件位置 | Lean 声明 | 范围 |
|---|---|---|
| （5）与（13） | `score_identity`、`score_le`、`score_le_ent` | 任意有限字母表，显式要求观测分布的支持包含于参考分布的支持 |
| 引理 1 与（6） | `gibbs_law`、`gibbs_sum`、`gibbs_support`、`gibbs_identity_base` | 任意有限交换加法群，实数 $q>1$，输入可有零原子 |
| 引理 2 | `exact_rigidity`、`block_rigidity_base` | 任意素数 $p$、块长 $D>0$。紧致性给出与联合分布无关的正阈值 |
| （7） | `ModBlock.two_chains` | 真实的模 $p^m$ 加法，允许不同块长，进位由双方低位决定 |
| （8）与指数存在 | `ModBlock.Tower.submultiplicative`、`.convergence`、`.sigma_le` | 兼容族满足每个正质量前缀的条件矩上界。证明次乘性、Fekete 极限、上确界及均匀分布界 |
| （9） | `ModBlock.Tower.flattening`、`.flattening_affine` | 完整定理 3，统一的 $c,m_0$ 适用于所有大深度、噪声、平移与单位 |
| （10）–（13） | `gibbs_estimates`、`many_full_blocks`、`averaged_score_bound` | 给出非渐近信息上界及平均前提下的高熵事件与得分估计。定理 3 主证明采用下述滑动窗口推导 |
| （15）与分组 | `ModBlock.heavy_charge`、`.separated_charge`、`.Grouped.bound` | 按组的条件偏移矩收费，重组成本为组数的 $q-1$ 次幂 |
| （4）的一般接口 | `ModBlock.GroupedModel.limits` | 字母可以无限，需给出兼容族、条件矩界、合并下界和具体分组证书 |
| （4）的有限字母表接口 | `ModBlock.AffineCode.limits` | 从确定性拼接和分离、有限字母表上的概率向量出发，构造独立同分布词概率并推出两个极限 |

## 概率与零质量

`Law a` 表示每个实数质量非负且总和为 1。`kl a b` 采用实值公式，适用于 `Dominated a b`，即 $a_i>0$ 蕴含 $b_i>0$。该定义没有给支持外的散度赋无穷值。关键等式和非负性使用前都会证明支持条件。零质量项在求和时消失。`cond` 在零质量条件事件上给出零函数，只有正质量事件上才断言它满足 `Law`。

式（6）先在 Gibbs 联合分布的正质量点证明逐点对数恒等式，再对全部原子求期望。引理 2 的零损失情形由两次独立性推出平移不变性。最低位有两个不同的正质量取值时，它们在素幂环中的差是单位，故其加法倍数遍历全环。近零损失情形在紧的坏分布集合上最小化两项互信息之和，连续性来自熵公式及 $x\log x$ 的连续延拓。

## 定理 3 的有限滑动窗口证明

`ModBlock.Regular a D q β` 要求每个完整 $D$ 位窗口的参考条件律 $A$ 在正质量前缀上满足 $\log Z_q(A)\le -\beta D\log p$。给定 $d>0$、$\delta>0$ 且 $\beta+d<q-1$，`ModBlock.exists_control` 产生与分布和总深度无关的 $t>0$。对一个给定的双方前缀，设 $e$ 为当前噪声块最低位的条件熵，$I$ 为条件块律与其加法变换的两项互信息之和，$S$ 为式（13）的得分。`ModBlock.Control.point` 证明

$$
S\le -(\beta-\delta d)D\log p-dD e+dDt I.
$$

若 $e\le\delta\log p+t I$，式（13）的第一界已足够。否则 $e>\delta\log p$ 且 $tI<\log p$，由引理 2 和第二界得到 $S\le-(\beta+d)D\log p$。再用 $e\le\log p$ 即得线性估计。

令 $F(k)$ 为 $H(X_{<k}\mid Y_{<k})$ 加 $q$ 倍参考前缀对数概率的期望，令 $V(k)=H(Y_{<k}\mid X_{<k})$，$J(k)$ 为两项前缀互信息之和。`ModBlock.Control.step` 用 $F(k+D)-F(k)$ 下界平均得分，用 $V(k+1)-V(k)$ 下界平均首位熵，用 $J(k+D)-J(k)$ 上界平均信息损失。$F$ 单调不增，$J$ 单调不减。对 $0\le k<m-D$ 求和时，每个长度 $D$ 的差分和都只剩两端各 $D$ 项。末尾 $D$ 位按满熵收费。这个选择允许省略最后一个可用窗口，避免模 $D$ 的起始偏移选择。

若 $-\sigma m\log p\le\log Z_q(a)$，$\|b\|_\infty\le p^{-\omega m}$，令 $L=\log(Z_q(a)/Z_q(a*b))$。`ModBlock.Control.finite` 推出

$$
[(\beta+(\omega-\delta)d-\sigma)m-(\beta-\delta d+d)D]\log p
\ \le\ [1+d+dtD(1+(q-1)^{-1})]L.
$$

对定理 3，取 $d=(q-1-\sigma)/2$、$\delta=\omega/2$、$\beta=\sigma-\omega d/4$。上确界给出所需块长 $D$。左边关于 $m$ 的一次项系数为 $\omega d\log p/4>0$。`ModBlock.Control.uniform` 吸收固定边界项，得到正指数。此证明没有计算刚性阈值的具体数值。

## 第 4 节的分组与实例化边界

`ModBlock.Grouped` 给出深度 $n+m$ 的有限分解，先按低位 $y$ 分行，再按标号分组。每行的组质量之和为 $\nu_n(y)$，重构的高位联合质量必须逐点相等。常规组由仿射置换后的后缀律与条件偏移律卷积得到，费用为 $w^q Z_q(\rho)$。例外组只要求条件矩不超过 $Z_q(\nu_m)$，费用为 $w^q$。大原子会使条件矩至少达到原子质量的 $q$ 次幂，所以可以直接对费用求和。`GroupedModel.groups` 要求对每个 $q>1$，在某组 $K,L$ 下，所有充分大的 $n$ 在 $m=Ln$ 时每行使用 $Kn+2$ 组且总费用至多 $2(\sum_e\pi_e^q)^n$。其他字段包括字母概率归一化、各阶的 `Tower`、词合并下界。最大原子极限另需给出字母律最大质量的取值点。

有限字母表 `I` 上的 `ModBlock.AffineCode I p K` 使用函数 `Fin n → I` 表示词。`code` 给出低位余数，`label` 取值于 `Fin (K*n+2)`，`offset` 给出高位偏移。`unit` 是高位仿射映射的**逆斜率**。写 $v,w$ 为前后两段，低位拼接要求长度 $n+m$ 的低 $n$ 位等于 `code n v`，高位拼接要求

$$
u(\mathrm{code}(v),\mathrm{label}(v))
\big(\mathrm{block}_{n,m}(\mathrm{code}(vw))-\mathrm{offset}_{n,m}(v)\big)
=\mathrm{code}(w).
$$

`Separated L` 要求三元组（低位、标号、长度 $Ln$ 的偏移）对每个 $n$ 都单射。这里标号可选前缀指数总和。若使用 Syracuse 的正指数字母，字母映射需要区分不同字母，逆斜率对应 $2^{s_n}$。除有限非空字母表、素数、`Law weights`、$L>0$、上述拼接与分离外，`AffineCode.limits` 没有额外概率前提。它允许字母质量为零。

这些模块没有为无限指数字母表构造分组证书或证明指数尾截断。由 `GroupedModel.limits` 到稿件中任意指数尾字母律的具体断言仍需该步骤。本说明涉及的极限与整数轨道的全称收敛命题是不同陈述。
