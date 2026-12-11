# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum and maximum degrees of hyperbolic Sombor minimizers

## Original statement

    For every pair of integers $n,\ell$ with $\ell\ge 2$ and $n>5(\ell-1)$, let $G$ be any finite connected simple graph with $n$ vertices and cyclomatic number $\ell$. Suppose $\operatorname{HSO}(G)\le \operatorname{HSO}(H)$ for every finite connected simple graph $H$ with $n$ vertices and cyclomatic number $\ell$. Must both the minimum degree $\delta(G)$ and the maximum degree $\Delta(G)$ belong to $\{2,3\}$?

## Source or original work

    Abeer M. Albalahi, Shibsankar Das, Akbar Ali, Jayjit Barman, and Amjad E. Hamza, On the hyperbolic Sombor index and its counterpart, Discrete Mathematics Letters 16 (2025), 108–115. DOI 10.47443/dml.2025.176. Section 4, page 115, Conjecture 4.2, the hyperbolic Sombor minimization branch.

## Definitions and assumptions

    The cyclomatic number of a graph is the minimum number of edges whose deletion leaves an acyclic graph. Write $d_G(u)$ for the degree of a vertex $u$ and $E(G)$ for the set of unordered edges. The hyperbolic Sombor index is
    $$
    \operatorname{HSO}(G)=\sum_{uv\in E(G)}
    \frac{\sqrt{d_G(u)^2+d_G(v)^2}}{\min\{d_G(u),d_G(v)\}}.
    $$
    Each edge is counted once.
