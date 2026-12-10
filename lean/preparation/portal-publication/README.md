# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Geometric Criterion for Primitive Affine Convex Geometries (Cantone et al., Problem 4.8)

## Original statement

    Give a geometric characterization of primitivity by proving the following pair criterion.
    
    For every $r\in Z$, consider each inclusion-minimal subset $C\subseteq Z\setminus\{r\}$ with $r\in\operatorname{conv}_{\mathbb R}(C)$. Form these implications on subsets of $Z$.
    
    - For each $s\in C$, use $\{r\}\Rightarrow s$.
    - For each $s\in C$ and $t\in Z$, use $\{s,t\}\Rightarrow r$ if $r\notin\operatorname{conv}_{\mathbb R}((C\setminus\{s\})\cup\{t\})$.
    
    A set satisfies an implication if it contains the conclusion whenever it contains all the premises. For $U\subseteq Z$, let $H(U)$ be the least subset of $Z$ containing $U$ and satisfying all the implications.
    
    Prove that the geometry on $Z$ is primitive if and only if $H(\{a,b\})=Z$ for every pair of distinct points $a,b\in Z$.

## Source or original work

    Domenico Cantone, Jean-Paul Doignon, Alfio Giarlotta and Stephen Watson, Resolutions of Convex Geometries, arXiv:2103.01581v1 (2 March 2021). Journal DOI 10.37236/10328. §4.1, Problem 4.8, printed p. 21 and PDF p. 21.

## Definitions and assumptions

    Let $d$ be a nonnegative integer and let $Z$ be a nonempty finite set of points in $\mathbb R^d$. For $A\subseteq Z$, the induced convex geometry has closure $\operatorname{cl}_Z(A)=Z\cap\operatorname{conv}_{\mathbb R}(A)$. The geometry is primitive if it admits no resolution with at least two base points and at least one fiber containing at least two points, in the sense of Definition 3.1.
