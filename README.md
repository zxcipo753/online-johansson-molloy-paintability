# Online List Coloring of Triangle-Free, Clique-Free, and Locally Sparse Graphs

**Qian Peng** (corresponding author, qianpeng@student.unimelb.edu.au) and **Peiwei Wu**  
December 10, 2026 · Preprint v1.0.0  
[Read the paper](paper.pdf) · [TeX source](paper.tex) · [Qian Peng on ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu on ORCID](https://orcid.org/0009-0008-3096-1669)

In the painting game, Lister offers each new color to a set of uncolored vertices. Painter must immediately decide which independent subset will receive it. The paint number is the least number of offers per vertex that suffices against every adaptive Lister.

For a triangle-free graph of maximum degree $d$ with $\ln d\ge16$, we prove

$$
\chi_{\mathrm P}(G)\le
\left\lceil\frac{d}{\ln d-3\ln\ln d-3}\right\rceil .
$$

This gives leading upper coefficient one, uniformly in the number of vertices. If every open neighborhood is $q$-colorable for fixed $q$, we obtain $O_q(d/\ln d)$. In particular this answers Bradshaw and Zeng's Question 4.1 for every fixed chromatic number. [Bradshaw and Zeng, arXiv:2403.11888v4](https://arxiv.org/html/2403.11888v4)

| Graph class | Upper bound for the paint number |
| --- | --- |
| Bipartite | $\lceil d/(\ln d-2\ln\ln d-\ln 4)\rceil$ for sufficiently large $d$ |
| $K_s$-free, fixed $s\ge4$ | $O_s(d\ln\ln d/\ln d)$ |
| At most $d^2/f$ triangles at each vertex | $O_\eta(d/\ln f)$ for $(\ln d)^{2+\eta}\le f\le d^2$, fixed $\eta>0$ |
| Clique number $\omega\ge2$, $d\ge2$ | $\lceil d/2+(\ln d+2)/\ln(\omega/(\omega-1))\rceil$ |

The one-step theorem maintains the strict Shearer region by conditioning on the risks outside a closed neighborhood. Sampling a hard-core independent set on the current offer makes the conditional moment a ratio of two partition functions. A second proof for bipartite graphs determines the exact adaptive loss probability on a star by counting surjections. The correspondence game allowing at most one token per vertex per round has exactly the ordinary paint number. The unrestricted DP-painting game permits larger token batches.

**2020 Mathematics Subject Classification** — Primary 05C15, secondary 05D40.
