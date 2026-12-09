# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does majorization survive normalization within a common charge sector in finite dimensions?

## Original statement

    For any $n\in\mathbb N$, let $I_n=\{i\in\mathbb N:i<n\}$, let $c:I_n\to\mathbb Z$ be a common charge assignment, and let $r,s:I_n\to\mathbb R$ be probability vectors. They give the diagonal entries of two density matrices in a basis labelled by $c$.
    
    For $t=r$ or $s$, let $t^\downarrow$ be its full list of entries in descending order. For each $q\in\mathbb Z$, set $p_t(q)=\sum_{i\in I_n:\,c(i)=q}t_i$. If $p_t(q)>0$, let $\operatorname{sec}_q(t)$ be the descending list of all $t_i/p_t(q)$ with $c(i)=q$.
    
    Does the following implication hold for every such $n,c,r,s$?
    $$
    r^\downarrow\succ s^\downarrow
    \quad\Longrightarrow\quad
    \operatorname{sec}_q(r)\succ\operatorname{sec}_q(s)
    \quad\text{for every }q\in\mathbb Z\text{ with }p_r(q)>0\text{ and }p_s(q)>0.
    $$
    For equal-length descending lists $x,y$, the relation $x\succ y$ means $\sum_{j=1}^k x_j\ge\sum_{j=1}^k y_j$ for each prefix length $1\le k\le |x|$, with equal total sums.

## Source or original work

    Raúl Arias, Giuseppe Di Giulio, Esko Keski-Vakkuri and Erik Tonni, Probing RG flows, symmetry resolution and quench dynamics through the capacity of entanglement. arXiv:2301.02117v1, 5 January 2023. Journal reference JHEP 03 (2023) 175, DOI 10.1007/JHEP03(2023)175. arXiv:2301.02117v1, §7, p. 43, “Symmetry-resolved related issues,” opening paragraph. The charge-block decomposition is §6, Eq. (6.1), pp. 36–37. The majorization convention is §1, footnote 3, p. 5.

## Definitions and assumptions

    Each of $r,s$ has nonnegative entries and total mass one. The two states share the subsystem charge operator $Q_A=\operatorname{diag}(c(i))_{i\in I_n}$. Each normalized block uses its own state's sector weight, and its list includes zero eigenvalues with their multiplicities. This is the finite-dimensional spectral formulation of the comparison in §7 using Eq. (6.1).
