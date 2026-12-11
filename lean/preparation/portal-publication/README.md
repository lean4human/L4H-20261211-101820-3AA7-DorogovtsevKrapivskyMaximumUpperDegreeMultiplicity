# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Dorogovtsev–Krapivsky conjecture on the multiplicity of the maximum upper degree

## Original statement

    Let $C_n$ be the generation-$n$ complex defined below. A $d$-simplex is a face $\tau\in C_n$ with $|\tau|=d+1$. Its upper degree is the number of $(d+1)$-simplices containing it.
    $$
    k_n(\tau)=\#\{\,\rho\in C_n:\tau\subseteq\rho,\ |\rho|=|\tau|+1\,\}.
    $$
    For $0\le d<n$, let $M^{(d)}(n)$ be the maximum of $k_n(\tau)$ over the $d$-simplices of $C_n$. Let $D^{(d)}(k,n)$ count the $d$-simplices in $C_n$ whose upper degree is $k$.
    
    Does the following identity hold for every choice of labels described below and all integers $n,d$ with $n\ge 1$ and $0\le d<n$?
    $$
    D^{(d)}\bigl(M^{(d)}(n),n\bigr)=d+2.
    $$
    
    The paper prints $n\ge 1$ after Equation Fifty-Seven. The degree arrays used there cover the dimensions below the top dimension. At $d=n$, the unique $n$-simplex has upper degree zero, so the actual multiplicity is one. In particular, the equation fails at the top dimension even in generation one.

## Source or original work

    S. N. Dorogovtsev and P. L. Krapivsky, Deterministic simplicial complexes, Journal of Statistical Mechanics, 2025, article 123404. Section Two, subsection C, page six, Equation Fifty-Seven and the conjecture sentence following Equation Fifty-Eight. The growth rule is in Section Two, subsection A.

## Definitions and assumptions

    Use the unconstrained deterministic simplicial complex of Dorogovtsev and Krapivsky. Let $V$ be a set of vertex labels with a distinguished vertex $v_0$. Choose labels $v(s,\sigma)\in V$ that are distinct for distinct pairs $(s,\sigma)$ of a natural-number step and a finite vertex set and that all differ from $v_0$. Set $C_0=\{\{v_0\}\}$. At step $s+1$, give each nonempty face $\sigma$ of $C_s$ its own fresh vertex. Keep all earlier faces, and include the face obtained by adjoining the fresh vertex to each subset of $\sigma$, including the empty subset.
    $$
    C_{s+1}=C_s\cup\bigcup_{\sigma\in C_s}
    \bigl\{\,\{v(s+1,\sigma)\}\cup\beta:\beta\subseteq\sigma\,\bigr\}.
    $$
    The members of each $C_s$ are nonempty finite vertex sets.
