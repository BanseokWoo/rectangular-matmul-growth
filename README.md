# Length and Growth Factor for Rectangular Matrix Multiplication

**Banseok Woo** · Preprint, 21 December 2026; revised 26 December 2026

[Paper](R3.pdf) · [Source](R3.tex) · [Proof map](PROOF_MAP.md) · [Lean](lean/R3ThreeTenths.lean) · [Verification](VERIFY.md) · [Citation](CITATION.cff) · [Research process](RESEARCH_PROCESS.md)

Can a short matrix multiplication formula keep its Frobenius growth factor small? For an $m \times n$ by $n \times w$ product, the classical formula has Frobenius growth factor $Dw = mnw$. When a real bilinear formula of length $r \ge D = mn$ has $r/D \to 1$, $w \to \infty$, and normalized Frobenius error $\varepsilon \to 0$, its growth factor must exceed $Dw$ by a **diverging factor**.

## Main results

Let $2 \le w \le \min(m, n)$, $D = mn$, $r \ge D$, and $\delta = (r - D)/D$. For a real bilinear formula $`\mathcal{D} = (A_\nu, B_\nu, C_\nu)_{\nu=1}^r`$ of length $r \ge D$ with coefficient tensor $\widehat{T}$, normalized Frobenius error $`\varepsilon = \|\widehat{T} - T_{m,n,w}\|_F / \sqrt{Dw} \le 1/4`$, and Frobenius growth factor $`\Gamma(\mathcal{D}) = \sum_{\nu=1}^r \|A_\nu\|_F \|B_\nu\|_F \|C_\nu\|_F`$, Theorem 1.1 gives $\Gamma(\mathcal{D}) \ge \frac{3}{10}Dw(w^{-2} + \delta + \varepsilon^2)^{-1/4}$.

- **Thin rectangular multiplication.** For exact real formulas multiplying $N \times N$ by $N \times \lfloor N^\beta \rfloor$ matrices ($0 < \beta < 1/2$) with $`r \le N^2(1 + C_\beta N^{-\lambda_\beta})`$ for fixed constants $`C_\beta > 0`$ and $`\lambda_\beta > 0`$, the inequality forces polynomial growth-factor inflation above $N^2 \lfloor N^\beta \rfloor$. Assuming Uznański’s Theorem 1.1, this applies to the real specialization of [his construction](https://github.com/izulin/thinmatmul/tree/e922bf6c181bb0025560e58036aafc817cf1a327).
- **Exact finite widths.** For $\varepsilon = 0$, $1 \le k \le w$, and $p = k(k+1)/2 - 1$, Section 6 gives $\Gamma(\mathcal{D})/(Dw) \ge \sqrt{k}(1 - p\delta)$, exceeding $1$ at $k = 2$ already for $w \ge 2$ when $\delta < (2 - \sqrt{2})/4$.
- **Secondary application to the perturbation budget.** In Liu’s independent box perturbation model, with exact linear maps and independent relative perturbation boxes $`[-2^{-b_i}, 2^{-b_i}]`$ of bit width $`b_i`$ at each product $i \in \{1, \dots, r\}$ and worst-case relative Frobenius coefficient error $0 < \xi \le 1/4$, Section 7 gives $`\sum_{i=1}^r (4^{b_i} - 1) \ge Dw \max\{\xi^{-2} - 1, 9/(100 \xi^2 \sqrt{a_\xi})\}`$ with $`a_\xi = w^{-2} + \delta + \xi^2`$. This sharpens the common bit-width lower bound from the common-width specialization of Liu eq. (26) exactly when $`(1 - \xi^2)\sqrt{a_\xi} < 9/100`$, and the additive gain diverges in the joint limit $w \to \infty$, $\delta \to 0$, and $\xi \to 0$.

## Relation to earlier work

Brent (1970) analyzed rounding errors in Strassen multiplication. For constant-free polynomial programs, [Miller (1974)](https://doi.org/10.1145/800119.803910) showed that simultaneous strong stability requires at least $n^3$ multiplications in the square case (Example 4.4). We observe that counting distinct input pairs in Section 4, Conclusion 2 gives $mnw$ in our rectangular setting. We use the conference paper for the argument and cite the [1975 journal abstract](https://doi.org/10.1137/0204009) only for the square case. We bound the normwise Frobenius growth factor at lengths near $mn$. [Bini and Lotti (1980)](https://doi.org/10.1007/BF01395989) use a stability factor based on term counts to bound entrywise roundoff errors in recursive square multiplication (Definition 2.1 and eq. (3.8)). Demmel et al. (2007) established normwise stability for a broad class of recursive algorithms. Ballard et al. (2016) observed performance and stability tradeoffs in a nonexhaustive $\langle 4,2,3\rangle$ search. Our inequality quantifies a related tradeoff in terms of length and Frobenius growth factor. Dumas, Pernet and Sedoglavic (2024) optimize on the fixed Strassen orbit. For square matrices, research notes by [Nielsen (December 2026)](https://github.com/kasper0406/math/tree/0868e3d71458ce8e4556e86b26c4e257de307850) give a strict additive penalty for the same growth factor at every length below $n^3$. Our bounds add nothing for exact square formulas, whose length is at least $5n^2/2 - 3n$ by Landsberg's rank bound; their exact applications are rectangular. An upper bound $`C_\alpha N^2`$ as in Lee alone cannot force divergence under our inequality. Among the works we examined we did not find an equivalent quantitative bound.

## Scope and Limitations

Section 7 uses the biased-endpoint construction from the proof of Liu Proposition 3 and makes no claim about physical floating-point rounding. No matching upper bound is proved for Uznański’s construction.

## Verification

At Git tag `v1`, [lines 5–32 of `lean/R3ThreeTenths.lean`](lean/R3ThreeTenths.lean#L5-L32) define `R3ThreeTenths.target_prop`, the fourth-power formulation of Theorem 1.1.

The primary machine-checked result is the [formal proof](lean/R3ThreeTenths.lean) of the fourth-power $3/10$ bound in Lean 4.33.1. Lean verifies the statement of Theorem 1.1 in this fourth-power form. The formal proof follows a different route from the printed proof in Sections 3 and 6 (for example, it splits at $y = 15/2$); Appendix A gives a paper derivation of the same inequalities. The proof imports [lean/R3.lean](lean/R3.lean) for shared lemmas. That module also retains the earlier $1/128$ bound. The general window theorem, the exact finite estimates, and all applications are proved only on paper and are outside the Lean formalization. See [VERIFY.md](VERIFY.md) for `make verify` and the axiom checks.

The separate module [lean/Sanity.lean](lean/Sanity.lean) checks the definitions used in the main theorem against the classical and Strassen matrix multiplication formulas, then shows how deleting one classical term changes the residual. It also gives a counterexample when the constant is increased from 3/10 to 2.

## AI disclosure

I selected rectangular matrix multiplication as the research area and supervised an automated research workflow. AI agents proposed the specific problem, developed the mathematical proofs, drafted and revised the manuscript, and produced the formalization. Separate automated reviewers examined the proof of Theorem 1.1 and its supporting lemmas. A proof assistant's kernel checked a formal proof of the fourth-power formulation of Theorem 1.1 (Appendix A).

I reviewed the hypotheses and conclusion of Theorem 1.1, the main ideas of its proof, and the scope of the formal verification. I checked that the formal statement corresponds to the theorem. I have not independently verified every step of the proofs in this paper. The formal verification reported here does not cover the applications in Section 4, the window bounds in Section 6, or the bit-width estimates in Section 7. I take responsibility for the contents of this paper and welcome corrections.

See [Research process](RESEARCH_PROCESS.md).

## Licensing

The [MIT License for code](LICENSE-CODE.md) covers all three Lean modules, the build configuration, Makefile, and verification scripts. The paper (PDF and LaTeX) and other documents carry no separate license. Please use the [citation information](CITATION.cff) when citing the result.
