# Uniform growth of Collatz inverse trees

2026 年 12 月 17 日　研究稿 v2　·　配套 Lean 4 证明　·　未经外部同行复核

[英文证明稿（19 页）](output/pdf/Uniform-growth.pdf)　·　[TeX 源码](Uniform-growth.tex)　·　[中文复审笔记](中文复审.md)　·　[有限算术复核](check.py)

## 本轮结论

对整数捷径映射 $T(x)=x/2$（偶数）或 $(3x+1)/2$（奇数），定义

$$
A_k(t)=|\{x\in\mathbb Z:T^k x=t\}|,\qquad
A_k^*(t)=|\{x\in\mathbb Z:T^k x=t,\;3\nmid x\}|.
$$

两者的 $k$ 次方根都在全体 $3\nmid t$ 的整数终点上一致收敛到 $4/3$。这同时给出 [Applegate 与 Lagarias 原文](https://websites.umich.edu/lagarias/doc/applegateI.pdf) 中 Conjecture B 和 Conjecture C 的指数结论。任意固定终点的全树极限、剪枝树最小和最大叶数的极限，均已写成 Lean 定理。

C′ 要求与 $(4/3)^k$ 相比只有常数倍的波动，所需控制更强。本文没有证明 C′，没有排除正整数逃逸或非平凡周期，也没有声称优先权。

## 先读哪一部分

- 只看下界时，先读第 9 页命题 4 的结论，接着看第 11–17 页。第 11–12 页的自适应矩形不等式可单独使用。
- 复审核心分析时，从第 4 页的卷积引理读到第 10 页。第 7 页说明为什么可以处理任意不对齐的数字窗口。
- 核对原题时，读第 1–3 页和第 18–19 页。Lean 工程另附，其中 `Ternary/Statement.lean` 给出不依赖项目内部术语的陈述，`Ternary/LeafRecursion.lean` 再按模 9 分支和完整周期复核 C。
- 前一稿 `Clock.tex` 的式 (12)、(17) 使用了另一套证明。新稿改用确定性矩形估计，公式号已重新编排。

## 复算

在解压目录使用 Python 3.10 或以上版本运行下列命令，无第三方依赖。

```bash
sha256sum -c SHA256SUMS
python3 -I -B check.py
```

程序重新计算 [checks.txt](checks.txt) 的全部数据并比对结果，保持 Python 断言开启。它是独立的整数与有限集合检验。正式定理的验证入口在另附 Lean 工程的 `verify.py` 中。

如需重排英文稿，可安装 Tectonic、ReportLab、pypdf 后运行以下命令。引擎和元数据的差异可能改变 PDF 字节。

```bash
mkdir -p tmp/pdfs
tectonic --outdir tmp/pdfs Uniform-growth.tex
python3 finish_pdf.py
```
