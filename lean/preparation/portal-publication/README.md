# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gcd and parity classification for distinct mixed-parity lengths

## Original statement

    The graph $\Theta_{a,b,c}$ consists of three paths of edge lengths $a,b,c$ with the same two terminals and disjoint interiors. Its edges are exactly the edges of those paths. For a graph $G$ with adjacency matrix $A$ and diagonal degree matrix $D$, put $M_e=D-eA$ for $e\in\{1,-1\}$. Thus $L=M_1$ is its Laplacian and $Q=M_{-1}$ its signless Laplacian. Multiplicity means algebraic multiplicity, the order of a real root of $\det(zI-X)$ for the matrix $X$, extended by zero at real numbers outside the spectrum. Write $\operatorname{mm}_X(G)$ for the largest algebraic eigenvalue multiplicity of the matrix $X$ on $G$. The metric dimension $\dim G$ is the minimum size of a set of vertices whose shortest-path distances distinguish every pair of vertices.
    
    Let $G=\Theta_{a,b,c}$ for integers $2\le a<b<c$ whose parities are not all the same. Put $d=\gcd(a,b,c)$. Then $d$ is odd and $\dim G=2$. For each sign $e\in\{1,-1\}$ the complete list of double eigenvalues of $M_e$ is the union of four pairwise disjoint lists.
    
    - The common-divisor list consists of $2-2e\cos(2\pi j/d)$ for integers $1\le j\le(d-1)/2$. It has $(d-1)/2$ entries.
    - For each unordered pair $\{r,s\}\subset\{a,b,c\}$, let $m$ denote the remaining length. Put $g=\gcd(r,s,m-1)$ and $(u,v,w)=(r/g,s/g,(m-1)/g)$. This pair contributes $2-2e\cos(k\pi/g)$ for integers $1\le k<g$ satisfying $k(u-v)\equiv0\pmod2$ and $e=(-1)^{k(w-u)}$.
    
    For that pair, the numbers of entries for $e=1$ and $e=-1$, respectively, are
    $n_+(r,s;m)=\lfloor(g-1)/2\rfloor+\mathbf{1}_{u,v,w\text{ all odd}}\lfloor g/2\rfloor$
    and $n_-(r,s;m)=\mathbf{1}_{u\equiv v\not\equiv w\pmod2}\lfloor g/2\rfloor$.
    Here an indicator is one when its subscript condition holds and zero otherwise, and the second indicator tests that $u$ and $v$ have the same parity and $w$ has the opposite parity. Write $n_e=n_+$ for $e=1$ and $n_e=n_-$ for $e=-1$. Every eigenvalue outside the four lists is simple, and the total number of double eigenvalues is $N_e=(d-1)/2+\sum_{\{r,s\}}n_e(r,s;m)$. The maximum multiplicity is two if $N_e>0$ and one if $N_e=0$. Thus $\operatorname{mm}_{M_e}(G)=\dim G$ exactly when $N_e>0$.

## Source or original work

    The cited manuscript, version 3.

## Definitions and assumptions

    $2\le a<b<c$ and the length parities are not all the same. The sign is $1$ or $-1$.
