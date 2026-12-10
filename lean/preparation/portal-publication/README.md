# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gottlieb–Krnc–Muršič Conjecture 2 on heavy Young intervals in 1-PNim

## Original statement

    In normal-play 1-PNim, a position is a single integer partition. A move deletes any nonempty subset of rows or any nonempty subset of columns from its Young diagram, then merges what remains. The empty diagram is terminal with Sprague–Grundy value $0$. For any position $\lambda$, let $G(\lambda)$ be its Sprague–Grundy value, the least nonnegative integer absent from the values of its one-move followers. A nonempty partition $\lambda=(\lambda_1,\dots,\lambda_r)$ is heavy when $G(\lambda)=\lambda_1+r-1$, the maximum length of a play from $\lambda$.
    
    For all integers $a,b$ with $0\le b\le a$, let $R_{a,b}=((a+1)^{b+1})$ denote the rectangle with $b+1$ rows of length $a+1$, and let $S_{a,b}=(a+1,a,\ldots,a-b+1)$. If $R_{a,b}$ is heavy, then every partition $\lambda$ in the closed Young interval $S_{a,b}\le\lambda\le R_{a,b}$ is heavy.

## Source or original work

    Eric Gottlieb, Matjaž Krnc, and Peter Muršič, Nim on Integer Partitions and Hyperrectangles, arXiv:2506.04991v1 (5 June 2025), DOI 10.48550/arXiv.2506.04991. §6, Conjecture 2, printed and PDF p. 14.

## Definitions and assumptions

    Partitions are finite weakly decreasing lists of positive integers. For $\lambda=(\lambda_1,\dots,\lambda_r)$ and $\mu=(\mu_1,\dots,\mu_s)$, the Young order $\lambda\le\mu$ means $r\le s$ and $\lambda_i\le\mu_i$ for every $1\le i\le r$. The exponent in $R_{a,b}$ denotes repetition. The requirement $0\le b\le a$ makes both displayed endpoints nonempty partitions.
