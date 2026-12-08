# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum common cycle length for five directed cycles with five attachment vertices

## Original statement

    Fix $p=s=5$ in Question 1.10. Determine the least common length $L\ge 3$ for which five disjoint directed $L$-cycles form an ornament with exactly five attachment vertices on some finite difference distance magic oriented base. Prove that the minimum is $L=4$. Show that every feasible attachment has $n\ge 5$ and $L\ge 4$, where $n$ is the base order. Show that length four works on every such base of order $n\ge 5$ with its given labeling, including the edgeless base of order five.

## Source or original work

    Aceska, Lort, Ripperger and Wilcher, arXiv:2611.10196v1, §1.2, Question 1.10 at p = s = 5. Definitions 1.1–1.2 specify difference distance magic labeling. Definitions 1.4–1.5 define the unshifted weighted sum and attachment. Theorem 1.7 gives the signed label balance criterion.

## Definitions and assumptions

    The base is a finite oriented graph whose given difference distance magic labeling is a bijection onto $\{1,\ldots,n\}$. There is no restriction on connectivity or isolated vertices. Each directed cycle has its arcs oriented in cyclic order. The cycle vertices are labeled bijectively by $\{n+1,\ldots,n+5L\}$. In the weighted sum of shift zero, both internal arc sets and labelings are retained. At a cycle vertex the internal weight is the predecessor label minus the successor label. Each nonzero magnitude $a$ must be a base label, so $1\le a\le n$. Weight $+a$ adds an arc to the base vertex labeled $a$. Weight $-a$ adds an arc in the reverse direction. The joined graph is oriented, its combined labeling is difference distance magic, and exactly five distinct base vertices are incident to the added arcs.
