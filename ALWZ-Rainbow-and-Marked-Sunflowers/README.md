# Two random coloring consequences of the three-petal sunflower theorem

Minfeng Wu · The Hong Kong Polytechnic University · 27 December 2026

[English paper](pdf/Rainbow-and-Marked-Sunflowers.pdf) · [中文论文](pdf/Rainbow-and-Marked-Sunflowers-zh.pdf) · [Lean proofs](lean/README.md) · [Proof map](lean/PROOF_MAP.md) · [Verification report](VERIFICATION.md)

## Results

Alweiss, Lovett, Wu and Zhang ask in [Conjectures 5.1 and 5.2](https://arxiv.org/pdf/1908.08483#page=15) whether an exponentially large family of sets admits a sunflower with prescribed petal colors with high probability.

Let $N$ be the size of a nonempty family of distinct sets of size at most $w$. Fix an integer $b\ge 1$ such that for every $w$, a family of width at most $w$ without a three-petal sunflower has at most $b^w$ members. The three-petal case of [OpenAI's exponential sunflower bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf) supplies such a base by padding the sets to a common size.

| Experiment | Upper bound on failure probability | Sufficient size for failure probability at most $2^{-w}$ |
| --- | --- | --- |
| 5.1. Three petals in three prescribed colors | $(6b)^w/N$ | $N\ge (12b)^w$ |
| 5.2. A uniformly chosen target and two colored petals | $(2b)^w/N$ | $N\ge (4b)^w$ |

In 5.2 the target is independent of the coloring and its petal must be nonempty. The probability averages over **both** choices. A fixed target can fail for every coloring, for instance when it is the empty set.

Each high-probability assertion also implies the classical three-petal bound. The paper makes no claim of optimal bases or priority.

## Reading the proof

| Page | Argument |
| --- | --- |
| 1 | The two experiments and quantitative bounds |
| 2 | Comparison with one color and the recoloring map |
| 3 | Counting preimages by traces in 5.1 and by changing the target in 5.2 |
| 4 | The classical theorem, converse implications and Lean declarations |

The local Lean build and kernel replays cover the reduction and both converses. An [independent record](https://github.com/isitsolved/lean-receipts/blob/c3c86377ff82b2ec0511cbc7e5803d05c7c28360/receipts/06c1289c06c9-openai-math-erdosradosunflower/receipt.json) covers the classical input. The combined [Main.lean](lean/Main.lean) build has not been completed locally. See the [verification report](VERIFICATION.md) for the exact scope.

## 论文与验证范围

[《三瓣向日葵定理的两个随机染色推论》](pdf/Rainbow-and-Marked-Sunflowers-zh.pdf)给出两项猜想的定量上界及反向蕴含。第二项的概率同时对目标集合和染色取平均。归约与等价性已在本地通过 Lean 检查，经典定理另有独立验收记录。两部分的联合构建尚未在本地完成。

## Typesetting

Run pdfLaTeX twice on [main.tex](main.tex) for the English edition or XeLaTeX twice on [main-zh.tex](main-zh.tex) for the Chinese edition. Both sources include their references. The PDFs were built with TeX Live 2024, using newtx, Inconsolata, Fandol and TeX Gyre Termes Math.
