# Twelve holes suffice for packing cube nets in rectangles

**周逸轩 (Yixuan Zhou)** · Preprint v1 · 26 December 2026

[English preprint](CubeNets.pdf) · [中文预印本](CubeNets-zh.pdf) · [Atlas](CubeNets-Atlas.pdf) · [Complete Lean proofs](CubeNets-Lean.zip) · [All sources](CubeNets-Complete.zip)

Let $H(w,h)$ be the minimum number of uncovered cells in a $w\times h$ grid rectangle packed with copies of the eleven cube nets. Copies may be translated, rotated or reflected. Repetitions are allowed, and uncovered boundary cells count.

- **Uniform bound.** Over all integer side lengths $w,h\ge 2$, the maximum of $H(w,h)$ is $12$.
- **Width six.** For every integer $k\ge 1$, one has $H(6,6k)=12$. Equivalently, exactly $6k-2$ nets fit at the optimum.

These are [Question 1](https://andrewwinslow.com/papers/cube-lncs21.pdf#page=11) and [Conjecture 1](https://andrewwinslow.com/papers/cube-lncs21.pdf#page=12) of E. D. Demaine, M. L. Demaine, R. Uehara, Y. Uno and A. Winslow, [*Packing Cube Nets into Rectangles with O(1) Holes*](https://doi.org/10.1007/978-3-030-90048-9_12), LNCS 13034 (2021), pp. 152–164.

A translation recurrence reduces the construction to 52 templates and 146 finite cover checks. A width-six scan rules out any packing with fewer than twelve holes at the stated heights. A staircase packing attains equality. The paper does not settle the separate conjecture for boards whose shorter side is at least seven.

## Read and verify

| File | Contents |
|---|---|
| [English paper](CubeNets.pdf) · [中文论文](CubeNets-zh.pdf) | Each edition contains the article, an independent finite check, eight atlas sheets and a Lean proof guide. |
| [Atlas](CubeNets-Atlas.pdf) | The complete set of extension templates, also on pages 10–17 of both papers. |
| [Lean project](CubeNets-Lean.zip) | All 55 project modules, certificates, dependency pins, checking scripts, instructions and mathematical check results. |
| [Entry point](CubeNets.lean) · [Verification summary](audit.txt) | The joint theorem, check results and 112 axiom declarations. Build the entry point inside the full project. |
| [English TeX](CubeNets-TeX.zip) · [Complete distribution](CubeNets-Complete.zip) | Single-source English manuscript with figures, or both editions with all sources and proofs. |
| [Checksums](SHA256SUMS.txt) · [BibTeX](CITATION.bib) | Release file digests and a suggested citation. |

Unpack `CubeNets-Lean.zip` and enter the extracted `CubeNets-Lean` folder. The first check requires only Python 3.10 or later with assertions enabled. The remaining steps use Git, elan, Lean 4.33.1 and the pinned mathlib revision.

```sh
python -I -B verify_data.py
lake update
lake exe cache get
lake env python -I -B verify.py --fresh
```

The project checks `CubeNets.paper` and `CubeNets.max_nets`. The recorded local run rebuilt every project module, inspected 112 axiom reports and replayed the root module with its imports through the Lean kernel. The formal input is the explicit list of eleven free cube nets. A separate program cross-checks the folding classification. The source manifest inside the Lean archive has SHA-256 digest `5b7ea7d1af0226da22e52afefc26c86686aad58268f92fe9a7283de4b73ea2ad`, also printed on the last page of the paper.

## 中文摘要

用十一种立方体展开图拼放两边均至少为 2 的方格矩形，允许重复、旋转和翻面。本文证明，最少空格数的统一最优上界为 12。对每个正整数 $k$，宽 6、长 $6k$ 的矩形恰好最少空 12 格，最多能放 $6k-2$ 块。上界由可延伸的有限模板给出，下界由有限状态不变量证明。两项定理及所需的有限证书均已在 Lean 4 中形式化。

## Status and disclosure

This is a self-archived preprint. It makes no claim of peer review or publication priority. OpenAI Codex was used extensively in developing the proofs, constructing and checking the certificates, writing the Lean formalization and preparing the manuscript.
