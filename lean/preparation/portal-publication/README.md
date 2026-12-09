# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hamiltonian cycles in associated Mersenne graphs (Wei–Yang, Question 6.1)

## Original statement

    For each integer $n\ge 0$, let $\mathcal M_n$ be the associated Mersenne graph. Its vertices are labelled binary words of length $n$ written on a circle, with every maximal block of $1$s immediately followed by a strictly longer block of $0$s. Two vertices are adjacent if their Hamming distance is $1$.
    
    Determine exactly which $n\ge 0$ give a Hamiltonian cycle in $\mathcal M_n$. The classification to prove is $\{n\ge 0 : \mathcal M_n\text{ has a Hamiltonian cycle}\}=\varnothing$.

## Source or original work

    Jianxin Wei and Yujun Yang, Associated Mersenne graphs, arXiv:2407.08237v1 (11 July 2024). Section 6, Question 6.1, p. 17, asks for the Hamiltonian-cycle classification. Section 1, pp. 3–4, defines the graphs.

## Definitions and assumptions

    Positions are labelled, so a rotation may give a different vertex. The all-zero word is allowed, with the empty word used at $n=0$ as in Section 1. A Hamiltonian cycle is a simple cycle of length at least $3$ that visits every vertex.
