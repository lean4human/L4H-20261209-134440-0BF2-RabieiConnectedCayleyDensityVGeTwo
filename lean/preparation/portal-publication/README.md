# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Connected intersection density for a rank-two primary factor and a coprime cyclic factor (Rabiei–Iranmanesh, v ≥ 2)

## Original statement

    Let \(p\) and \(q\) be distinct primes and let \(u,v,a\) be integers with \(1\le u\le v\), \(v\ge 2\), and \(a\ge 1\). Set \(G=(C_{p^u}\times C_{p^v})\times C_{q^a}\), \(Q=q^a\), \(N=p^{u+v}Q\), and \(W=p^vQ\). For each \(s\ne e\), put
    \[
     c_G(s)=\bigl|\{x\in G:\langle x\rangle\subseteq\langle sx\rangle\text{ or }\langle sx\rangle\subseteq\langle x\rangle\}\bigr|.
    \]
    The connected intersection density of the ordinary undirected power graph is
    \[
     \rho_{\mathrm{gen}}(G)=
     \max_{\substack{S=S^{-1}\subseteq G\setminus\{e\}\\\langle S\rangle=G}}
     \frac{\sum_{s\in S}c_G(s)}{|G|\,|S|}.
    \]
    
    Define \(E_{r,h}=p^{\min(r,(u-h)_+)+\min(r,(v-h)_+)}\), where \(x_+=\max(x,0)\). For \(1\le r\le v\) and \(1\le h<v\), put
    \[
     \mu_{r,h}=(E_{r,h}-E_{r-1,h})-(E_{r,h+1}-E_{r-1,h+1}),\qquad
     C_{r,h}=p^r+(p-1)p^{r-1}\sum_{j=1}^{h}p^{\min(j,u)+\min(j,v)}.
    \]
    Set \((\nu_0,\delta_0)=(1,0)\) and, for \(1\le b\le a\), set \((\nu_b,\delta_b)=((q-1)q^{b-1},q^{b-1})\). Write \(w_{r,h,b}=QC_{r,h}-2p^{r-1}\delta_b\), and let
    \[
     I=\{(r,h,b):1\le r\le v,\ 1\le h<v,\ 0\le b\le a,\ \mu_{r,h}>0\},\qquad
     L=\{N\}\cup\{w_{r,h,b}:(r,h,b)\in I,\ w_{r,h,b}>W\}.
    \]
    With both sums over the triples in \(I\) having \(w_{r,h,b}\ge t\), set
    \[
     M(t)=Q-1+\sum_{\substack{(r,h,b)\in I\\w_{r,h,b}\ge t}}\mu_{r,h}\nu_b,\qquad
     Z(t)=N(Q-1)+\sum_{\substack{(r,h,b)\in I\\w_{r,h,b}\ge t}}\mu_{r,h}\nu_b w_{r,h,b}.
    \]
    Let \(B\) consist of \((4,4W)\) and, when \(p=2\) and \(u=1\), also \((3,2W+2Q)\). Show that
    \[
     \rho_{\mathrm{gen}}(G)=
     \max_{(t,(k,\beta))\in L\times B}\frac{Z(t)+\beta}{N(M(t)+k)}
     \qquad\text{and}\qquad
     |L\times B|\le 2\bigl(1+v(v-1)(a+1)\bigr).
    \]

## Source or original work

    Zahra Rabiei and Mohammad A. Iranmanesh, Connected Cayley Approximation of Power Graphs of Finite Groups, arXiv:2611.26732v1 (2026). Unnumbered Open problem after Table 1 (printed p. 14), with the v ≥ 2 restriction. Definition 1.4 (printed p. 2).

## Definitions and assumptions

    Here \(C_n\) denotes the cyclic group of order \(n\). A connection set \(S\) omits the identity, is closed under inverses, and generates \(G\). Power adjacency of distinct vertices is comparability of their cyclic subgroups by inclusion. Proposition 1.2 counts each shared undirected edge twice in the sum over \((x,s)\), so the Cayley-edge proportion equals the displayed sum divided by \(|G|\,|S|\). The Lean group uses addition on the three residue class groups. The case \(u=v=1\) of the published question is covered by AFTD OP-2165.
