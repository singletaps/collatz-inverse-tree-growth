# Uniform Growth of Collatz Inverse Trees (Lean 4)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25312361.svg)](https://doi.org/10.5281/zenodo.25312361)
[![Verify Lean 4 Proof & Checks](https://github.com/singletaps/collatz-inverse-tree-growth/actions/workflows/verify.yml/badge.svg)](https://github.com/singletaps/collatz-inverse-tree-growth/actions/workflows/verify.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**Complete end-to-end Lean 4 formalization (`v4.36.0` / Mathlib `v4.36.0`) and mathematical manuscript proving uniform $(4/3)^{k+o(k)}$ growth of full and pruned Collatz inverse trees across all integer targets $t \not\equiv 0 \pmod 3$.**

This establishes the exponential growth assertions of **Conjectures B and C** of D. Applegate and J. C. Lagarias, *"Density Bounds for the $3x+1$ Problem. I. Tree-Search Method"* (*Mathematics of Computation*, 64(209):411–426, 1995).

> **Research status notice:** All main theorems are machine-checked end-to-end in Lean 4 with zero `sorry` and standard axioms only, and the accompanying manuscript is included in `paper/`. This work has not yet undergone independent external peer review.

---

## Main Theorem (Zero-Custom-Definition Statement)

Let $T : \mathbb{Z} \to \mathbb{Z}$ be the shortcut Collatz map:

$$T(x) = \begin{cases} x/2 & \text{if } x \text{ is even,} \\ (3x+1)/2 & \text{if } x \text{ is odd.} \end{cases}$$

For depth $k \in \mathbb{N}$ and target $t \in \mathbb{Z}$, define the full and pruned (non-multiple-of-3) preimage counts:

$$A_k(t) = \#\{x \in \mathbb{Z} : T^k(x) = t\}, \qquad A_k^*(t) = \#\{x \in \mathbb{Z} : T^k(x) = t,\ 3 \nmid x\}.$$

We prove uniformly over **all** integers $t \in \mathbb{Z}$ not divisible by $3$ (including negative integers, periodic targets, and targets varying arbitrarily with $k$):

$$\forall \varepsilon > 0,\ \exists K \in \mathbb{N},\ \forall k \ge K,\ \forall t \in \mathbb{Z}\ (3 \nmid t), \quad \max\!\left\{\left|A_k^*(t)^{1/k} - \frac{4}{3}\right|,\ \left|A_k(t)^{1/k} - \frac{4}{3}\right|\right\} < \varepsilon.$$

In Lean 4, this exact statement is checked directly without **any** project-defined map, predicate, or notation ([`lean/public_check.txt`](lean/public_check.txt)):

```lean
example (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ t : ℤ, ¬(3 : ℤ) ∣ t →
      |({x : ℤ |
        (fun y : ℤ => if Even y then y/2 else (3*y+1)/2)^[k] x = t ∧ ¬(3:ℤ) ∣ x}.ncard : ℝ)
        ^(k : ℝ)⁻¹ - 4/3| < ε ∧
      |({x : ℤ |
        (fun y : ℤ => if Even y then y/2 else (3*y+1)/2)^[k] x = t}.ncard : ℝ)
        ^(k : ℝ)⁻¹ - 4/3| < ε :=
  ApplegateLagarias.uniform ε hε
```

### Corollary Statements in Lean 4

See [`lean/Ternary/Statement.lean`](lean/Ternary/Statement.lean) and [`lean/Ternary/LeafRecursion.lean`](lean/Ternary/LeafRecursion.lean):

| Lean Declaration | Statement | Reference in Applegate–Lagarias (1995) |
|---|---|---|
| `ApplegateLagarias.finite` | Both preimage sets are finite (rules out `Set.ncard` returning `0` on infinite sets) | Sanity / finiteness |
| `ApplegateLagarias.extrema_attained` | `sInf (totals k)` and `sSup (totals k)` are attained minimum and maximum | Well-definedness of $N^-(k), N^+(k)$ |
| `ApplegateLagarias.uniform` | Uniform convergence of $A_k^*(t)^{1/k}$ and $A_k(t)^{1/k}$ to $4/3$ over all $3 \nmid t$ | Strengthened uniform rate |
| `ApplegateLagarias.conjecture_B` | For every $a \in \mathbb{Z}$ with $3 \nmid a$, $A_k(a)^{1/k} \to 4/3$ | Conjecture B, eq. (1.4)–(1.5) |
| `ApplegateLagarias.conjecture_C` | $\min_{3 \nmid a} A_k^*(a)^{1/k} \to 4/3$ and $\max_{3 \nmid a} A_k^*(a)^{1/k} \to 4/3$ | Conjecture C, eq. (2.1), (2.7)–(2.11) |
| `ApplegateLagarias.leaves_eq` & `conjecture_C_by_leaves` | Equivalence with the mod-9 pruned inverse tree recurrence `leaves` over one period $a < 3^{k+1}$ | Direct match to eq. (2.2) & period definition |

---

## Scope and Limitations

* **Proved:** Uniform exponential growth rate $A_k(t), A_k^*(t) = (4/3)^{k+o(k)}$ over all $t \in \mathbb{Z}$ with $3 \nmid t$, resolving the exponential growth assertions of Conjectures B and C without any unproved assumptions.
* **Not proved / left open:**
  * The stronger constant/polynomial-factor conjecture **Conjecture C′** (sub-exponential fluctuations remain open);
  * Non-asymptotic / practically small thresholds $K(\varepsilon)$;
  * Exclusion of non-trivial cycles or diverging trajectories (the $3x+1$ conjecture itself).

---

## Proof Idea in Brief

1. **Uniform Upper Bound:** Model inverse binary-exponent words via uniformly finite-truncated geometric letter laws $\pi_e \propto (3/4)^{e-1}$. Tail probabilities of excessive total exponent sum are bounded exponentially, and window-convolution / entropy-flattening estimates give uniform moment bounds across all residue classes and targets.
2. **Uniform Lower Bound (Adaptive Rectangle Counting Inequality):**
   Arrange pairs of independent input blocks as rows and columns of a finite grid. At each round, a four-corner ternary congruence identity lets each sub-rectangle share a fixed repair packet of constant cost $E = 2M$ when row and column labels disagree. An adaptive high-power potential inequality ($p = 2R^2$):
   $$M S^p \le 2 M^{2p} \sum_{i,j} R^{-\mathbf{1}_{i \ne j}} S_{ij}^p$$
   iterated over an arbitrarily adaptive partition tree — combined with a uniform scheduled-code leaf cap controlling concentration along every frozen row or column — guarantees exponentially many low-budget input pairs that inject into distinct pruned preimages of any target $t$ with $3 \nmid t$, approaching $(4/3)^k$ as the block size $a \to \infty$.

Full mathematical details are in [`paper/Uniform-growth.pdf`](paper/Uniform-growth.pdf) (19 pages, LaTeX source [`paper/Uniform-growth.tex`](paper/Uniform-growth.tex)) and the Chinese technical walkthrough [`paper/中文复审.md`](paper/中文复审.md).

---

## Verification Summary

| Check | Result |
|---|---|
| Lean / Mathlib toolchain | `leanprover/lean4:v4.36.0` / Mathlib `v4.36.0` |
| Formalization size | 68 `.lean` files, 10,323 lines (66 implementation modules + `Ternary.lean` + `Audit.lean`) |
| Clean build (`lake build Ternary`) | Passed, 0 warnings (`autoImplicit = false`) |
| Shortcuts (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`) | **0** |
| Public theorem axiom audit (`Audit.lean`) | **500 / 500** theorems use only subsets of `[propext, Classical.choice, Quot.sound]` |
| Expanded standalone type check (`public_check.txt`) | Exact match to [`lean/PUBLIC.txt`](lean/PUBLIC.txt) |
| Independent kernel replay (`leanchecker -v`) | **66 / 66** implementation modules passed |
| Standalone numerical checks (`paper/check.py`) | Depth 0–11 exhaustive trees, 468 periodic checks, 276,876 integer partition inequalities, 4 targets × 2,401 recovered inputs passed |

---

## Reproduction

### Lean 4 Formalization

```bash
cd lean
lake exe cache get
python3 -B verify.py --build --kernel
```

`verify.py --build --kernel` verifies `SHA256SUMS`, scans all 68 Lean files for prohibited tokens, runs `lake build Ternary`, audits all 500 theorem declarations via `lake env lean Audit.lean`, checks the zero-custom-definition statement via `lake env lean --stdin < public_check.txt`, and replays all 66 implementation modules individually with `lake env leanchecker -v`.

### Finite Numerical Sanity Checks

```bash
cd paper
python3 -B check.py
```

---

## Repository Structure

```text
.
├── README.md
├── LICENSE
├── CITATION.cff
├── .github/workflows/verify.yml      # GitHub Actions CI: build + axiom audit + leanchecker + check.py
├── lean/                             # Self-contained Lean 4 project (with SHA256SUMS)
│   ├── lakefile.toml
│   ├── lean-toolchain
│   ├── Ternary.lean
│   ├── Audit.lean                    # #print axioms for all 500 theorems
│   ├── public_check.txt              # Zero-custom-definition theorem check
│   ├── verify.py                     # End-to-end audit, build, and leanchecker driver
│   ├── HANDOFF.md                    # Section-by-section proof-to-Lean map
│   ├── ENTROPY.md                    # Convolution and entropy-flattening notes
│   └── Ternary/                      # 66 proof modules (Statement.lean, LeafRecursion.lean, ...)
└── paper/
    ├── Uniform-growth.pdf            # 19-page mathematical manuscript
    ├── Uniform-growth.tex            # LaTeX source
    ├── check.py                      # Standalone finite numerical checks
    ├── checks.txt                    # Reference numerical output
    └── 中文复审.md                    # Chinese technical overview and review guide
```

---

## License

Released under the [MIT License](LICENSE).
