# Proof Map

This guide links the [paper](R3.pdf), the [source](R3.tex), and the [verification instructions](VERIFY.md).

## Organization of the Paper

- **Section 1** introduces the growth-factor problem and states Theorem 1.1, $\Gamma(\mathcal{D}) \ge \frac{3}{10}Dw(w^{-2} + \delta + \varepsilon^2)^{-1/4}$ for $2 \le w \le \min(m, n)$, $D = mn$, $r \ge D$, $\delta = (r - D)/D$, and normalized Frobenius error $\varepsilon \le 1/4$.
- **Section 2** collects notation, basic Frobenius estimates, and a high-level roadmap of the proof.
- **Section 3** proves Theorem 1.1 using Theorem 6.1. The latter uses Lemmas 3.1 and 3.2 and is independent of Theorem 1.1.
- **Section 4** applies these bounds to thin rectangular matrix multiplication and, assuming Uznański’s Theorem 1.1, to the real specialization of [Uznański’s construction](https://github.com/izulin/thinmatmul/tree/e922bf6c181bb0025560e58036aafc817cf1a327).
- **Section 5** records scope, finite-size comparisons, and limitations.
- **Section 6** proves the general cyclic-window bound and the exact finite-width corollary.
- **Section 7** derives the perturbation budget and compares common bit widths with Liu eq. (26).
- Appendix A describes the formal verification of the fourth-power formulation of Theorem 1.1, and Appendix B provides the author's disclosure of AI assistance and verification scope.

## The paper proof in Sections 3 and 6

Visualizing the exact case first clarifies the structure of the argument. For a chosen window size $k$, normalize the factor pairs $B_\nu, C_\nu$ termwise and form window operators satisfying $U_H A = (\operatorname{tr} H) I_D + E_H$, setting $U = U_I$. In the exact case $UA = k I_D$, so the kernel $K = \ker U$ has dimension $r - D$. Let $Q$ be the orthogonal projection removing the span of $U_H K$ across a basis of $p = k(k+1)/2 - 1$ symmetric traceless matrices $H$. Decomposing $\mathbb{R}^r = \operatorname{im} A \oplus K$ implies $Q U_H = 0$ for every symmetric traceless $H$. Passing to an eigenbasis and applying Hölder's inequality gives the column bound $\|Q u_\nu\| \le 1/\sqrt{k}$, while $\operatorname{tr}(QUA) = k \operatorname{rank} Q$ yields the exact growth lower bound.

For approximate windows, center block errors via $R_{st}=F_{st}-\mathbf{1}_{s=t}E_I/k$, splitting $\rho=\|E_I\|_F^2/(Dk^2)$ and $\sigma=\sum_{s,t}\|R_{st}\|_F^2/(Dk)$ orthogonally as $\rho+\sigma=\eta^2$. Pruning $E_I$ at threshold $\tau k$ produces a compressed kernel $K$ with $\dim K \le D(\delta+\rho/\tau^2)$, so $p=k(k+1)/2-1$ symmetric trace-free matrices $H$ yield $S$ with $\dim S \le p\dim K$. Next prune the transpose of the stacked centered error map $\mathcal{R}$ at threshold $\alpha$, losing codimension at most $Dk\sigma/\alpha^2$ while preserving $\sum_{s,t} H_{st}R_{st} = E_H$ for traceless symmetric $H$. Because $\rho + \sigma = \eta^2$, the fractional rank loss is at most $p\delta + (p/\tau^2)\rho + (k/\alpha^2)\sigma \le p\delta + \max\{p/\tau^2, k/\alpha^2\}\eta^2$, while each projected column norm is at most $L(\alpha/(1-\tau))/\sqrt{k}$ with $L(t) = \sqrt{(1 + \sqrt{1 + 4t^2})/2}$. Averaging across all cyclic windows guarantees mean squared residual $w^{-1}\sum_u\eta_u^2 \le \varepsilon^2$, mean residual $w^{-1}\sum_u\eta_u \le \varepsilon$, and mean window growth at most $(k/w)$ times the full growth factor.

With $g=\Gamma(\mathcal{D})/(Dw)$, $a=w^{-2}+\delta+\varepsilon^2$, and $y=a^{-1/2}$, the baseline $g\ge 1-\varepsilon$ covers $y\le 25/3$ via $\varepsilon\le 1/4$ on $y\le 4$ and $\varepsilon\le 1/y$ on $4\le y\le 25/3$, giving $g/\sqrt{y}>3/10$. For $y>25/3$, choose $\tau=5/9$, $\alpha=4/9$, $k=\lfloor 9y/25\rfloor\ge 3$, and $z=k/y\in(27/100,9/25]$. Then $\alpha/(1-\tau)=1$, $L(1)=\sqrt{\varphi}$ with $\varphi=(1+\sqrt{5})/2<81/50$, and $g/\sqrt{y}\ge\sqrt{z}P(z)/\sqrt{\varphi}$ for $P(z)=1-z/3-729z^2/400$. Because $(\sqrt{z}P(z))'$ has the sign of the decreasing polynomial $1-z-729z^2/80$, the minimum of $\sqrt{z}P(z)$ on the closed interval $[27/100,9/25]$ occurs at an endpoint, and both endpoints exceed $(3/10)\sqrt{81/50}$, yielding $g>3\sqrt{y}/10$.

## The formal proof in Appendix A

The main text proves Theorem 1.1 with constant $3/10$ alongside the general window theorem and exact finite estimates using the paper's analytic cutoffs. The [formal proof](lean/R3ThreeTenths.lean) verifies the fourth-power form of Theorem 1.1 with constant $3/10$ through a separate Lean route with its own regime split at $y = 15/2$, window choice $k = \lfloor 2y/5 \rfloor$, and explicit rational constants.

In Section 3, $g=\Gamma/(Dw)$. In Appendix A and the Lean declaration, $g=\Gamma$ and $N=Dw$. The six rows below refer to the appendix, with the same L numbers as the final digits of the Lean names.

| Part | Manuscript | Formal declaration |
| --- | --- | --- |
| L1. Small-regime base bound | [L1085–1094](R3.tex#L1085-L1094) | [`auxB140000L1`](lean/R3ThreeTenths.lean#L601-L635) |
| L2. Averaged window inequality | [L1096–1121](R3.tex#L1096-L1121) | [`auxB140000L2`](lean/R3ThreeTenths.lean#L637-L680) |
| L3. Scale parameter | [L1123–1131](R3.tex#L1123-L1131) | [`auxB140000L3`](lean/R3ThreeTenths.lean#L682-L709) |
| L4. Small-$y$ regime | [L1133–1147](R3.tex#L1133-L1147) | [`auxB140000L4`](lean/R3ThreeTenths.lean#L711-L729) |
| L5. Polynomial bound | [L1149–1167](R3.tex#L1149-L1167) | [`auxB140000L5`](lean/R3ThreeTenths.lean#L731-L745) |
| L6. Window choice | [L1169–1181](R3.tex#L1169-L1181) | [`auxB140000L6`](lean/R3ThreeTenths.lean#L747-L786) |
| Theorem 1.1 | [L131–141](R3.tex#L131-L141) · [L355–409](R3.tex#L355-L409) | [`target_prop`](lean/R3ThreeTenths.lean#L5-L32) · [`target`](lean/R3ThreeTenths.lean#L788-L825) |

## Perturbation bounds and scope

Section 7 converts the growth-factor bounds into perturbation-budget and bit-width lower bounds via the biased-endpoint construction from Liu Proposition 3, making no claim about physical floating-point rounding. The asymptotic branch converts the $3/10$ bound of Theorem 1.1 directly into a common bit-width lower bound.

The primary machine-checked result is the [formal proof](lean/R3ThreeTenths.lean) of the fourth-power $3/10$ bound in Lean 4.33.1. The general window theorem, the exact finite estimates, and all applications are proved only on paper and are outside the Lean formalization.
