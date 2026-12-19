# Zilber–Pink for Geometric Hodge Loci, Level-Three Algebraicity, the Mumford–Tate Period Conjecture, and Polynomial Mixed Bounds

This release packages the paper *Zilber–Pink for Geometric Hodge Loci, Level-Three Algebraicity, the Mumford–Tate Period Conjecture, and Polynomial Mixed Bounds* together with its standalone Lean 4.36.0 + Mathlib v4.36.0 formalization (`ZilberPinkHodgePeriods`, 62 audited declarations, zero custom axioms).

## Headline Results

### Unconditional Results (classical published mathematics only)

- **Theorem D (Counterexamples to the torus-only residual criterion in Khelifa [v2]):** On $S = T \times C$ ($C$ a CM elliptic curve) — including a **compact projective base** constructed from the rank-$5$ hypergeometric variation over $K = \mathbb{Q}(\zeta_{11} + \zeta_{11}^{-1})$ with connected rational monodromy $\operatorname{Res}_{K/\mathbb{Q}}\operatorname{SO}(Q_K)$ of level $3$ equal to its generic derived group — the variation has graded monodromy of level $\ge 3$, $\mathfrak{p}^{-1,-1} = 0$, empty boundary, and no dominant regular map to $\mathbb{G}_m$, yet every torsion slice $T \times \{z\}$ ($z \in C_{\mathrm{tors}}$) is a transverse codimension-$1$ special subvariety. Both alternatives of Khelifa [v2, Theorem 1.19, Corollaries 10.4–10.5] fail because in Lemma 10.7 the intersection of kernels of rational characters of $\operatorname{Res}_{K/\mathbb{Q}}\mathbb{G}_m$ (for imaginary quadratic $K$) is the norm-one torus, strictly larger than the trivial derived group.
- **Theorem C(1)–(2) (Canonical low-level quotient and algebraic detection map outside $E$):** Outside the union $E$ of proper $\Delta$-optima, $\mathrm{HL}(\mathbb{V}) = E \cup \mathrm{HL}(\mathbb{V}_Q)$ for a canonical maximal quotient $Q = B \rtimes (G/L)$ with reductive level $\le 2$ and abelian unipotent radical of types $(-1,0)$, $(0,-1)$, and $(-1,-1)$. When $\mathrm{Lie}(H_0)$ has level $\ge 3$, a canonical class-$\le 2$ quotient $\pi\colon P \to Q_2$ recovers $M_x = \pi^{-1}(\pi(M_x))$ ($x \notin E$), and an algebraic map $f\colon S \to A \times \mathbb{G}_m^b$ detects $\mathrm{HL}(\mathbb{V}) \setminus E$ via torsion preimages (with $A$ of CM type when $H_0 = G^{\mathrm{der}}$).
- **Theorem F(1) (Uniform cusp norm bound and Hodge-locus degree sum):** Every integral Hodge vector $v \in W_0 \cap F^0$ in an admissible graded-polarizable mixed VHS satisfies $|v|_\infty \le C(1 + Q(\bar{v}, \bar{v}))$ uniformly on marked sectors (sharp for elliptic curves $\tau = i\sqrt{N}$), yielding an $O((1+L)^r)$ sum of degrees for Hodge loci and special closures of norm bound $L$.

### Conditional Results (assuming OpenAI's December 11, 2026 finite-precision comparison theorem)

- **Theorem A (Descent and uniform finiteness of optimal Hodge loci):** Every complex $\Delta$-optimum of a path-geometric variation over $\overline{\mathbb{Q}}$ descends to $\overline{\mathbb{Q}}$ via invariant differential equations on the period graph. Under the geometric restriction hypothesis (which includes all rational subquotient variations built from smooth projective families and complements of relative simple normal crossings divisors), every complex locally closed $X \subset S$ has only finitely many $\Delta$- and $\partial$-optima, with sum of degrees bounded uniformly in $\deg \overline{X}$ alone.
- **Theorem B (Zilber–Pink for geometric Hodge loci — BKU Conjectures 2.5 & 2.7 and Khelifa Conjecture 1.2):** Every closed complex subvariety contains only finitely many maximal $S$-special subvarieties; there are finitely many maximal numerically atypical special subvarieties (with no lower bound on period dimension, no simplicity assumption, and including singular-locus conventions); their union is proper closed algebraic; and any nonempty typical Hodge locus is analytically dense (pure case) / Zariski dense (mixed case).
- **Theorem C(3) (Level-three algebraicity — BKU Conjecture 3.5):** For every pure geometric variation of level $\ge 3$ (e.g., smooth quintic threefolds), the full Hodge locus $\mathrm{HL}(\mathbb{V}) = E$ is a finite union of proper special subvarieties.
- **Theorem E (Pointwise discrepancy rank, Mumford–Tate form of Grothendieck's period conjecture, and quantitative transcendence measure):** At every complex point $p = (x, c(x), w)$ on the comparison graph $\Gamma$, $\Omega_p(T_p D) = \mathrm{Lie}(M_X)_{\mathbb{C}}$, $D \cap \Gamma$ is smooth, and $\operatorname{trdeg}_{\overline{\mathbb{Q}}}\overline{\mathbb{Q}}(x, c(x), w) = \dim M_X + \dim_p(D \cap \Gamma)$. At an algebraic point $x \in S(\overline{\mathbb{Q}})$, the algebraic locus of $c(x)$ is the full Mumford–Tate comparison torsor $c(x) M_x$ and all Hodge tensors have algebraic de Rham images. Almost every point $a$ on $D \cap \Gamma$ (and $p$ itself if isolated) obeys $|P(a)| \ge \exp(-B^{C_a})$ for every nonzero polynomial $P$ of budget $B$.
- **Theorem F(2) (Polynomial arithmetic bounds in mixed Zilber–Pink):** In a fixed projectively embedded mixed Shimura variety, $\sum_{Z \in \mathcal{O}(X)} (\deg Z + \deg S_Z) \le B^{O(1)}$, and every optimum $Z$ and its special closure $S_Z$ have Chow complexity $B^{O(1)}$.

## Paper and Formalization

- **Paper:** [`papers/zilber-pink-for-hodge-loci-and-mumford-tate-periods/Zilber-Pink-for-Hodge-Loci-and-Mumford-Tate-Periods.pdf`](papers/zilber-pink-for-hodge-loci-and-mumford-tate-periods/Zilber-Pink-for-Hodge-Loci-and-Mumford-Tate-Periods.pdf) (source `.tex` alongside it)
- **Claim-by-claim proof audit:** [`papers/zilber-pink-for-hodge-loci-and-mumford-tate-periods/PROOF-AUDIT.md`](papers/zilber-pink-for-hodge-loci-and-mumford-tate-periods/PROOF-AUDIT.md)
- **Lean 4.36.0 library:** [`Lean/ZilberPinkHodgePeriods.lean`](Lean/ZilberPinkHodgePeriods.lean) and modules under [`Lean/ZilberPinkHodgePeriods/`](Lean/ZilberPinkHodgePeriods/) (62 audited declarations, zero `sorry`, zero custom axioms; see [`Lean/AXIOM-AUDIT.txt`](Lean/AXIOM-AUDIT.txt)).

**Lean status.** The Lean does not yet prove the headline theorems in full. For Theorems A, B, E and F(2), the main steps (OpenAI's finite-precision comparison theorem and classical results not yet in Mathlib) enter as `Prop` fields of the context structures in `Hypotheses.lean`, so the Lean assumes them. For Theorems C, D and F(1), the Lean checks the algebraic and combinatorial core, not the full geometric statement. Theorem E's pointwise coordinate-lifting step is proved in [`PointwiseCoordinates.lean`](Lean/ZilberPinkHodgePeriods/PointwiseCoordinates.lean): a full-rank coordinate minor on the discrepancy kernel gives a unique horizontal lift of coordinate velocities. The geometric discrepancy-image and local smoothness statements remain outside this lemma. A full Lean formalization is forthcoming.

## Verification

From a clean clone of this repository:

```bash
bash scripts/verify.sh
```

Inside the parent research repository (reusing the shared Mathlib cache):

```bash
bash scripts/verify.sh --shared-packages ../../tools/lean/.lake/packages
```

## Credit and AI Acknowledgement

Assisted by OpenAI Astra and Anthropic Claude.

---

Part of the `eidetic-arithmetic` release series.
