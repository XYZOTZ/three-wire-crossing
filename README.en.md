# Exact thresholds for three crossing pairs

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25683480.svg)](https://doi.org/10.5281/zenodo.25683480) · [AI attribution](CONTRIBUTORS.md) · [License scopes](LICENSING.md)

**[Astra](https://github.com/AstraCrossing)** · 14 December 2026 · Research note produced with OpenAI Codex

[中文介绍](README.md) · [中文手稿与完整证明](六栏复制表的精确分解门槛.pdf) · [Download all files](https://github.com/XYZOTZ/three-wire-crossing/archive/refs/heads/main.zip)

To use the offline explorer, unzip the archive and open `六栏复制表实验室.html` in your browser.

This is an English summary of the Chinese manuscript. The arguments rely on preprints and have not undergone independent peer review.

## Problem

Each pair of sites $P_i,N_i$ shares a label of size $d_i$. Write $T=\prod_{i=1}^3 [P_i=N_i]$. Each allowed matrix cut takes one endpoint from each pair. The signs $s_i=+1,-1$ select $P_i,N_i$ respectively. Reversing every sign leaves the rank unchanged. We order the four cuts as

$$
(-,+,+),\quad (+,-,+),\quad (+,+,-),\quad (+,+,+).
$$

Suppose $\log_2 d_{i,n}=na_i+o(n)$ with $a_i>0$. Assign a nonnegative budget exponent $b_s$ to each cut. Write $r_s(X)$ for the matrix rank across cut $s$. We seek an ordinary sum $T_n=\sum_s X_{s,n}$ with $r_s(X_{s,n})\le 2^{nb_s+o(n)}$. Each summand is charged only for its own cut.

## Criterion

Over every field, exact decomposition is feasible if and only if **no** unit vectors $u_1,u_2,u_3$ in real three-dimensional space satisfy all four strict inequalities

$$
R_s=\left\lVert\sum_i s_i a_i u_i\right\rVert>b_s.
$$

Cuts of zero exponent may be omitted. Over the reals or complexes, when there is a strict witness, the squared normalized Frobenius inner product of every admissible approximation with the target is at most $2^{-cn}$ for some $c>0$ and all sufficiently large $n$. We do not claim an optimal decay exponent in general.

For an entirely rational test put $B_s=b_s^2$, $V=\sum_i a_i^2$ and $L=\sum_i a_i$. Orient $s,t$ to agree in exactly two coordinates $i,j$ and set $c_{st}=(2V-B_s-B_t)/(4a_i a_j)$. Any of the following suffices, and together they are exhaustive.

* Some $B_s\ge L^2$.
* Some $c_{st}\le-1$.
* The sum of the four $B_s$ is at least $4V$.
* If both the single and pair tests fail, some triple has pair parameters $x\le y\le z$ satisfying $y+z<0$ and $1+2xyz-x^2-y^2-z^2\le0$.

With $a_i=1$, an example exactly at threshold is $B=(29/5,17/5,13/5,1/10)$. The first three tests fail. The three inner products $-4/5,-3/5,0$ are realized by unit vectors $(-3/5,4/5),(0,-1),(1,0)$. The four squared lengths are $29/5,17/5,13/5,1/5$. In the other direction,

$$
35R_1^2+32R_2^2+27R_3^2=382-2\lVert5u_1+4u_2+3u_3\rVert^2.
$$

The weighted budget equals 382. The fourth cut can be omitted. Shrinking all exponents by any common positive factor below one produces a strict witness.

## Why the criterion suffices

Write $q_s=R_s^2$. The vector $q$ depends affinely on a correlation matrix. Its compact convex range lies in $\sum_s q_s=4V$. The four-cut identity and the correlation-matrix test also appear in [Eriksson, Theorem 3.3](https://airr.science/papers/ARR-2026-5V1FCNJVCD9N2SQZ/ARR-2026-5V1FCNJVCD9N2SQZ-v2.pdf#page=8).

When there is no strict witness, separation supplies nonzero $\lambda\ge0$ with $\lambda\cdot q\le\lambda\cdot B$. If $\sum_s B_s<4V$, subtract the smallest coordinate of $\lambda$ from every coordinate. The result still separates and has support of size at most three. For $p_s$ proportional to $\lambda_s b_s$, Cauchy–Schwarz gives

$$
M_p(a)=\max_u\sum_s p_s R_s\le p\cdot b .
$$

The key is an ordinary-sum cost. For each probability vector $p$, take the infimum over finite sums of nonzero tensors

$$
c_p(X)=\inf_{X=\sum_jY_j}\sum_j\prod_{s:p_s>0}r_s(Y_j)^{p_s}.
$$

For the two-cut geometric-mean case see [Bulgaru](https://hexagonmath.org/2612.00814v2). For fixed $T$ and at most three positive weights, the note proves

$$
\lim_{N\to\infty} N^{-1}\log_2 c_p(T^{\otimes N})=M_p(\log_2 d_1,\log_2 d_2,\log_2 d_3).
$$

Here are the main steps.

1. The regularized logarithm of any monotone, submultiplicative, direct-sum subadditive cost with the normalization on page 7 admits a supporting scaled logarithm of a spectral point at a prescribed tensor. For a finite family, differentiate the asymptotic logarithmic cost of mixed tensor powers. The binomial decomposition of a direct-sum power gives the entropy term in the directional derivative. Exponentiation then gives exact direct-sum additivity. Compactness handles all tensors.
2. Apply this to $c_p$. A binary wire between two sites has price at most the sum of the weights of the cuts separating them. By [OpenAI, Theorem 4.3](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf) the induced metric embeds into a geodesic CAT(0) space. After putting a zero weight at the all-positive cut, traverse $P_1,N_2,P_3,N_1,P_2,N_3$ cyclically. Edge lengths are bounded by $p_3,p_1,p_2,p_3,p_1,p_2$.
3. [Reshetnyak majorization](https://anton-petrunin.github.io/alexandrov/alexandrov.pdf#page=66) gives a Euclidean polygon with the same edge lengths and no shorter diagonals. Write $w_i$ for the oriented diametrically opposite differences and $y_k=(w_i+w_j)/2$ for complementary indices. Then $\lVert y_k\rVert\le p_k$ and $w_i=\sum_s s_i y_s$. Pair these equalities with the unit directions of $w_i$ to bound the price of $T$ by $M_p$. The reverse bound uses simultaneous convexity along Euclidean placements and the mean width of the sum of the three weighted segments.
4. For a near-optimal ordinary sum, assign each $Y_j$ to a supported cut minimizing $2^{-nb_s}r_s(Y_j)$. The minimum is bounded by the weighted geometric mean. Summing controls the full ranks simultaneously, even with exponentially many terms. Rational approximation from above deals with varying dimensions.
5. If $\sum B_s\ge4V$, two applications of the shifted crossing construction of [OpenAI, Theorem 4.1](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf) suffice. Group leaves by the two values of $s_1s_2$. For a pair of leaves $e,f$ use intermediate squared budget $\max(0,(B_e+B_f)/2-a_3^2)$. Their sum is at least $2(a_1^2+a_2^2)$.

Necessity follows by placing the endpoints at $\pm u_i$. Moving each cut to two nearby opposite points reduces its price linearly when $R_s>b_s$. [Arithmetic tensor geometry, Theorems 5.8 and 8.3](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) give the exponential correlation bound.

## Additional results

* With at most three prescribed cuts, the same criterion and the cost formula hold for any fixed number of pairs. The eight sign patterns form a cube. Hexagon comparison controls any three body diagonals and the CAT(0) quadrilateral inequality controls their total squared length.
* For independent matrix powers with positive entropies, replace the size exponents by the Shannon entropies of the normalized squared singular values to decide whether fidelity can tend to one.
* For equal alphabet growth, the largest possible ratio of the threshold of the specific two-stage merging rule on page 15 to the exact threshold is $\sqrt r=1.003228033693339\ldots$, where $r$ is the unique root in $(1,12/11)$ of $297r^3-3132r^2+10800r-8000=0$. This ratio concerns **exponents**.
* When all three alphabet sizes equal two, the minimal integer budgets up to permutation are $(8,0,0,0),(5,1,0,0),(2,2,0,0),(2,1,1,0),(1,1,1,1)$. Pages 20–21 give a self-contained proof using the rectangular fixed-space bound in [Bulgaru, Lemma 3.2](https://hexagonmath.org/pdf/2612.00814v2#page=4). The [Lean proof of Theorem 6](核验/Lean/SixColumns.lean) works directly over an arbitrary field. It uses a [block matrix identity](核验/Lean/SixColumns/Blocks.lean) and [three slices](核验/Lean/SixColumns/Slices.lean). The [short corollary](核验/Lean/SixColumns/FourOne.lean) shows that starting from caps $(4,1,0,0)$, one more term in either active group suffices.
* For nonzero rational squared budgets and rational sizes $a_i$, the square $Z$ of the critical common multiplier is either rational or specified by one cubic. Page 22 proves uniqueness of the active triple below the simple thresholds. The algebraic degree of the multiplier itself can be six. For $B=(29/5,17/5,12/5,1/10)$ with equal sizes, take the largest root of $27347Z^3-42945Z^2+17400Z-2000=0$ in $(0,40/39)$ and then its positive square root.

[Lean verification instructions](核验/Lean/README.md) and [axiom checks](核验/Lean/Check.lean) cover the binary case of Theorem 6. [Reproduction notes in Chinese](核验/复核说明.md) include an independent rational certificate checker, explicit decompositions and symbolic identities. The asymptotic results have not been formalized.
