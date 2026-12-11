# A closed formula for Rabiei and Iranmanesh’s connected intersection density problem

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

# Lean4Human Proof Workspace

**English** · [简体中文](#简体中文)

Use this template to host one mathematical proposition `P`. The target registry starts empty. A maintainer registers the source, its exact location and the Lean statement. Contributors can then submit a proof of either `P` or `¬ P`. To see which versions of the Books template and the Mathesis layer are installed, run `./tbook template status` from the repository root.

Browse the Lean4Human problem catalog. [English catalog](https://lean4human.org/en/problems) · [简体中文题库](https://lean4human.org/zh/problems)

## Set up a workspace

The template already contains the proof workflows and pinned Lean environment. If you used **Use this template** to create a repository, bind the empty registry and both tool configuration files to its repository name before registering a target. Then check the installed layout from the repository root. [Instance setup](PROJECT.md#merge-rules-for-proof-prs) · [How to register a proposition](lean/PROPOSITION.md)

```sh
bash docs/layer-mathesis/mathesis check --layout-only
```

The layout check reads `lean/targets.json`. With an empty registry, it reports `workspace-installed` and `research_ready: false`. Proof submissions open once the maintainer registers the target and marks it ready. The proposition is undecided while there is no verified solution, including after a failed build. A verified proof of the proposition gives `proved`. A verified proof of its negation gives `disproved`.

A proof can opt into the official trureturing library. The proof workflow resolves the version requested in the solution. [Choose an upstream version](lean/PROOF_SUBMISSION.md#use-a-theorem-from-trureturing)

## Try the examples

- Copy the Mathesis LaTeX manuscript to your writing directory and supply your authors, statement and references. [Sample manuscript](docs/layer-mathesis/manuscript/note.tex)
- With Lean installed, run `lake exe cache get && lake build Solution` inside `lean/demo/` to compile a proof of the binomial square identity for all integers. The demo is a standalone practice exercise. [Demo statement](lean/demo/Target.lean) · [Worked proof](lean/demo/Solution.lean)

## Submit a proof

1. Find the ready target ID and source location in `lean/targets.json`. Read the exact proposition in `lean/targets/<id>/Target.lean`.
2. To prepare a local editor workspace, run `bash docs/layer-mathesis/mathesis harness paper-prepare . <id>` from the repository root, using the registered ID.
3. Import `Target` in `lean/proofs/<id>/Solution.lean`. To prove the proposition, declare `wishpool_solution : wishpool_target_prop`. To disprove it, declare `wishpool_disproof : ¬ wishpool_target_prop`. If you have a counterexample, use it to derive the negation in Lean. Place any helper modules under `lean/proofs/<id>/Modules/`.
4. Enable Actions in your fork and push the branch containing your solution and helpers. In your fork’s Actions tab, open the **Paper target contribution** run for the commit you pushed and check the **Fork proof precheck** job. Once it passes for your latest commit, open a pull request against `main`. If you opened one early, close it and open a new PR from the same branch. You can also reopen the original PR to keep its discussion. Read **Mathesis paper proof** on the current PR commit. Open the linked run to see the original proof receipt. In a Lean4Human topic, the portal records whether Lean verified the proposition or its negation.

For a worked submission and the repository's branch and PR conventions, see the [proof submission guide](lean/PROOF_SUBMISSION.md) and [contributing guide](PROJECT.md#contributing). Contributors confirm CC BY 4.0 for original proof contributions in the PR body. [Content contribution terms](PROJECT.md#content-contribution-terms)

In a Lean4Human topic repository, the first verified proof or disproof merged into protected `main` settles the proposition. Lean4Human permanently records the author's GitHub identity in its ledger using the account's immutable numeric ID, and the author becomes the topic maintainer. After that merge, only the first author or users with write, maintain, or admin access to the topic repository may submit CI-verified updates. Lean4Human automatically closes PRs targeting `main` from other authors. [Attribution and merge rules](https://github.com/the-omega-institute/lean4human/issues/133)

Learn how Lean4Human verifies and credits proofs, and see who contributed the first accepted solutions. [Lean4Human Story](https://lean4human.org/en/story) · [Community Honors Leaderboard](https://lean4human.org/en/leaderboard)

Link the GitHub account you use to submit proofs to see your first accepted solutions and later verified PRs under **My verified solutions**. [Account](https://lean4human.org/en/account)

To correct credit for a proof or disproof, select **Report an attribution error on GitHub (public)** on its problem page.

In the A008365 example, the maintainer registered Detlefs's conjecture and a contributor used 17 as a counterexample. The solution-only PR received a `disproved` receipt. GitHub blocked a separate PR that also changed the target. [Registered proposition](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/2) · [Verified disproof](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/4) · [Rejected target change](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/5)

## 简体中文

[English](#lean4human-proof-workspace) · **简体中文**

这个模板为每个下游项目接收一个命题 `P`。模板自带空的目标登记表。创建项目后，维护者提交命题原文、出处和 Lean 陈述，贡献者可以用 Lean 证明 `P` 或 `¬ P`。克隆后，在仓库根目录用 `./tbook template status` 查看书库和 Mathesis 两层的安装状态。

可在 Lean4Human 题库浏览命题。[简体中文题库](https://lean4human.org/zh/problems) · [English catalog](https://lean4human.org/en/problems)

### 初始化与本地检查

模板已包含证明工作流和固定版本的 Lean 环境。手动从模板建仓后，先将空的命题登记表和两份工具配置绑定到新仓，再从仓库根目录检查布局。[实例初始化](PROJECT.md#命题-pr-的合并规则) · [命题准备指南](lean/PROPOSITION.md)

```sh
bash docs/layer-mathesis/mathesis check --layout-only
```

布局检查读取 `lean/targets.json`。登记表为空时，安装报告为 `workspace-installed`、`research_ready: false`。维护者登记并开放唯一命题后才接受证明。登记后，解答可以暂空，结论为待定。Lean 验证原命题后记为成立（`proved`），验证同一命题的否定后记为不成立（`disproved`）。编译失败时仍为待定。

解答可以按需启用 trureturing 官方库。证明工作流在验证本次提交时解析解答指定的版本。[选择上游版本](lean/PROOF_SUBMISSION.md#使用-trureturing-定理)

### 本地样稿与 Lean demo

- `docs/layer-mathesis/manuscript/note.tex` 是 Mathesis 的 LaTeX 样稿。复制到自己的写作目录，填写实际作者、陈述和参考文献。
- `lean/demo/` 是初始化安装的独立 Lean 练习。已安装 Lean 的贡献者可以在该目录运行 `lake exe cache get && lake build Solution`，编译对任意整数成立的完全平方公式。这个练习的命题与解答只用于演示。[命题](lean/demo/Target.lean) · [解答](lean/demo/Solution.lean)

### 提交证明

1. 从 `lean/targets.json` 找到已开放的命题 ID 与原文定位，并阅读 `lean/targets/<id>/Target.lean`。
2. 可在仓库根目录运行 `bash docs/layer-mathesis/mathesis harness paper-prepare . <id>` 生成供编辑器使用的 Lake 工作区。将 `<id>` 换成登记表中的 ID。
3. 在 `lean/proofs/<id>/Solution.lean` 导入 `Target`，选择一个方向。证明原命题时声明 `wishpool_solution : wishpool_target_prop`，否证时声明 `wishpool_disproof : ¬ wishpool_target_prop`。给出反例时，用它推出原命题的否定。需要辅助模块时放在 `lean/proofs/<id>/Modules/`。
4. 在自己的 fork 启用 Actions，推送只包含解答及辅助模块的分支。在 fork 的 Actions 页面打开本次提交的 **Paper target contribution** 运行，确认最新提交的 **Fork proof precheck** 通过后，向题仓的 `main` 发起 PR。如果已经提前开了 PR，关闭后从同一分支新开一个即可。想保留讨论，也可以重新打开原 PR。查看当前提交的 **Mathesis paper proof** 检查结果。打开对应运行可查看原始回执。在 Lean4Human 题仓中，门户记录 Lean 验证的是原命题还是其否定。

具体示例见 [Mathesis 解答提交指南](lean/PROOF_SUBMISSION.md)。提交人在 PR 正文确认对原创证明贡献采用 CC BY 4.0。[内容共创协议](PROJECT.md#内容共创协议) · [贡献与协作规范](CONTRIBUTING.md)

在 Lean4Human 题仓中，首个通过验证并合入受保护 `main` 分支的证明或否证确定命题的结论。Lean4Human 用作者 GitHub 账号不可变的数字 ID 将其身份永久记入账本，作者成为题仓维护者。此后，只有首证作者或拥有该题仓 `write`、`maintain` 或 `admin` 权限的用户可以提交经 CI 验证的更新。Lean4Human 会自动关闭其他作者发往 `main` 的 PR。[署名与合并规则](https://github.com/the-omega-institute/lean4human/issues/133)

了解 Lean4Human 如何核验证明和记录署名，也可以查看首证贡献者。[Lean4Human 的故事](https://lean4human.org/zh/story) · [社区荣誉榜](https://lean4human.org/zh/leaderboard)

绑定提交证明时使用的 GitHub 账户，即可在「我的已验证解答」中查看获接纳的首解和后续通过验证的 PR。[用户中心](https://lean4human.org/zh/account)

如需更正证明或否证的署名，请在对应题页选择「向 GitHub 公开反馈署名错误」。

A008365 示例先固定 Detlefs 猜想，再用 17 构造反例。只提交解答的 PR 得到了 `disproved` 回执；另一条 PR 同时改动了目标文件，GitHub 阻止了合并。[登记命题](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/2) · [提交否证](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/4) · [拒绝改题](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/5)
