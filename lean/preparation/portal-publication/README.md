# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A closed formula for Rabiei and Iranmanesh’s connected intersection density problem

## Original statement

    Let \(p\) and \(q\) be distinct primes and let \(u,v,a\) be integers with \(1\le u\le v\) and \(a\ge 1\). Set \(G=(C_{p^u}\times C_{p^v})\times C_{q^a}\), \(Q=q^a\), \(N=p^{u+v}Q\), and \(W=p^vQ\). For each \(s\ne e\), put
    \[
     c_G(s)=\bigl|\{x\in G:\langle x\rangle\subseteq\langle sx\rangle\text{ or }\langle sx\rangle\subseteq\langle x\rangle\}\bigr|.
    \]
    The connected intersection density of the ordinary undirected power graph is
    \[
     \rho_{\mathrm{gen}}(G)=
     \max_{\substack{S=S^{-1}\subseteq G\setminus\{e\}\\\langle S\rangle=G}}
     \frac{\sum_{s\in S}c_G(s)}{|G|\,|S|}.
    \]
    
    Give a closed formula for \(\rho_{\mathrm{gen}}(G)\) in terms of the five parameters by proving the following two evaluations.
    
    When \(v=1\), the hypotheses give \(u=1\). Put \(k=2\) if \(p=2\) and \(k=4\) if \(p\) is odd. Show that
    \[
      \rho_{\mathrm{gen}}(G)=\frac{N(Q-1)+kpQ}{N(Q-1+k)}.
    \]
    
    When \(v\ge 2\), define \(E_{r,h}=p^{\min(r,(u-h)_+)+\min(r,(v-h)_+)}\), where \(x_+=\max(x,0)\). For \(1\le r\le v\) and \(1\le h<v\), put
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
      \max_{(t,(k,\beta))\in L\times B}\frac{Z(t)+\beta}{N(M(t)+k)}.
    \]

## Source or original work

    Zahra Rabiei and Mohammad A. Iranmanesh, Connected Cayley Approximation of Power Graphs of Finite Groups, arXiv:2611.26732v1 (2026). Unnumbered open problem after Table One in subsection Two of Section Seven, printed page fourteen. Printed page two, ordinary undirected power adjacency, Proposition One point Two and Definition One point Four, Equation Two.

## Definitions and assumptions

    Here \(C_n\) denotes the cyclic group of order \(n\). A connection set \(S\) omits the identity, is closed under inverses, and generates \(G\). Power adjacency of distinct vertices is comparability of their cyclic subgroups by inclusion. Proposition 1.2 counts each shared undirected edge twice in the sum over \((x,s)\), so the Cayley-edge proportion equals the displayed sum divided by \(|G|\,|S|\). The Lean group uses addition on the three residue class groups.

## Source attribution

Authors: Zahra Rabiei, Mohammad A. Iranmanesh

Location: arXiv preprint version one, printed page fourteen, the unnumbered open problem after Table One in subsection Two of Section Seven. The density is defined on printed page two in Definition One point Four.

Rabiei and Iranmanesh define the density, pose the full question, and give an exact search in Appendix A. The dossier credits AFTD OP-2165 with the elementary abelian square case. The Trureturing contributors prove the formula when the larger primary exponent is at least two.

Previous manuscript commit: `cf62e90cf7d9b32c52ccd565910fb6009c057c41`

## 中文题名

Rabiei 与 Iranmanesh 关于连通凯莱交集密度闭式公式的问题

## 中文题面

设 \(p,q\) 是不同的素数，整数 \(u,v,a\) 满足 \(1\le u\le v\) 和 \(a\ge 1\)。令 \(G=(C_{p^u}\times C_{p^v})\times C_{q^a}\)、\(Q=q^a\)、\(N=p^{u+v}Q\)、\(W=p^vQ\)。对每个 \(s\ne e\)，令
\[
 c_G(s)=\bigl|\{x\in G:\langle x\rangle\subseteq\langle sx\rangle\text{ 或 }\langle sx\rangle\subseteq\langle x\rangle\}\bigr|.
\]
普通无向幂图的连通交集密度定义为
\[
 \rho_{\mathrm{gen}}(G)=
 \max_{\substack{S=S^{-1}\subseteq G\setminus\{e\}\\\langle S\rangle=G}}
 \frac{\sum_{s\in S}c_G(s)}{|G|\,|S|}.
\]

用这五个参数给出 \(\rho_{\mathrm{gen}}(G)\) 的闭式公式，并证明以下两种情形的取值。

当 \(v=1\) 时，假设推出 \(u=1\)。若 \(p=2\)，令 \(k=2\)。若 \(p\) 为奇素数，令 \(k=4\)。证明
\[
  \rho_{\mathrm{gen}}(G)=\frac{N(Q-1)+kpQ}{N(Q-1+k)}.
\]

当 \(v\ge 2\) 时，令 \(E_{r,h}=p^{\min(r,(u-h)_+)+\min(r,(v-h)_+)}\)，其中 \(x_+=\max(x,0)\)。对 \(1\le r\le v\) 和 \(1\le h<v\)，令
\[
 \mu_{r,h}=(E_{r,h}-E_{r-1,h})-(E_{r,h+1}-E_{r-1,h+1}),\qquad
 C_{r,h}=p^r+(p-1)p^{r-1}\sum_{j=1}^{h}p^{\min(j,u)+\min(j,v)}.
\]
令 \((\nu_0,\delta_0)=(1,0)\)，并对 \(1\le b\le a\) 令 \((\nu_b,\delta_b)=((q-1)q^{b-1},q^{b-1})\)。记 \(w_{r,h,b}=QC_{r,h}-2p^{r-1}\delta_b\)，取
\[
 I=\{(r,h,b):1\le r\le v,\ 1\le h<v,\ 0\le b\le a,\ \mu_{r,h}>0\},\qquad
 L=\{N\}\cup\{w_{r,h,b}:(r,h,b)\in I,\ w_{r,h,b}>W\}.
\]
令
\[
 M(t)=Q-1+\sum_{\substack{(r,h,b)\in I\\w_{r,h,b}\ge t}}\mu_{r,h}\nu_b,\qquad
 Z(t)=N(Q-1)+\sum_{\substack{(r,h,b)\in I\\w_{r,h,b}\ge t}}\mu_{r,h}\nu_b w_{r,h,b}.
\]
令 \(B\) 含 \((4,4W)\)，并在 \(p=2\) 且 \(u=1\) 时再加入 \((3,2W+2Q)\)。证明
\[
  \rho_{\mathrm{gen}}(G)=
  \max_{(t,(k,\beta))\in L\times B}\frac{Z(t)+\beta}{N(M(t)+k)}.
\]

## 中文假设

\(C_n\) 表示 \(n\) 阶循环群。连接集 \(S\) 排除单位元、对取逆封闭并生成 \(G\)。普通幂图中两个不同顶点相邻，当且仅当它们生成的循环子群按包含关系可比较。命题 1.2 中每条共有无向边在 \((x,s)\) 的计数中出现两次，因此共有边占凯莱图边数的比例等于题面所列的和除以 \(|G|\,|S|\)。Lean 用三个剩余类群上的加法表示这个直积。

## 中文来源说明

Zahra Rabiei 与 Mohammad A. Iranmanesh，《有限群幂图的连通凯莱逼近》，arXiv:2611.26732v1，二〇二六年。印刷第十四页，第七节第二小节表一之后的未编号开放问题。印刷第二页，普通无向幂图的邻接关系、命题一点二、定义一点四和式二。

## Mathematical value

The two formulas evaluate the exact maximum proportion of edges of a connected Cayley graph that belong to the ordinary undirected power graph for every group in the paper’s question.

## 中文价值说明

两个分支覆盖论文所问的全部群，给出连通凯莱图中也属于普通无向幂图的边所占比例的精确最大值。
