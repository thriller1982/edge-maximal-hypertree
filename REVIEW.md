# Independent review notes / 独立审查文档

## 1. Exact claim / 结论边界

Let f(n) be the minimum number of edges in an edge-maximal 3-uniform
hypertree in the original sense. We prove 40m+15n≥5n², a matching
asymptotic upper bound at **every sufficiently large order**, and
f(n)/n²→1/8. The shared-cell construction gives upper error O(n^(3/2)).
The independent sphere construction has error O(n^(3/2) exp(C sqrt(log n))) for an absolute C. For every fixed L, all sufficiently large orders admit
counterexamples to m≥n(n−1)/4−Ln. The lower bound also applies without
chain-connectivity if the graph is semicycle-free and semicycle-saturated.

We also prove quantitative structure near the minimum. With excess
E=40m+15n−5n², a partition has squared imbalance at most (E+6n)/3,
ordered full-shadow error at most (21E+168n)/6, and at most
500(E+n) mixed hyperedges.

论文确定首项，不确定精确次项或有限阶最小值。上界不是由小尺寸搜索外推的，
也没有把链连通弱化成共属普通连通分量。

## 2. Literature / 文献对照

- Katona–Szabó, *Discrete Mathematics* 339 (2016), 1884–1891,
  [DOI 10.1016/j.disc.2016.01.004](https://doi.org/10.1016/j.disc.2016.01.004),
  [arXiv:1404.6430](https://arxiv.org/abs/1404.6430). Definition 7 and
  published Conjecture 10 concern the chain-connected, semicycle-free
  model. The earlier preprint can differ in numbering; the conjecture
  referred to here is the n(n−1)/4−O(n) lower bound.
- Szabó, *Discussiones Mathematicae Graph Theory* 36(2) (2016), 259–278,
  [journal DOI 10.7151/dmgt.1855](https://doi.org/10.7151/dmgt.1855).
  The **journal** Conjecture 21 is the same as the Discrete Mathematics
  Conjecture 10. Journal Theorems 20 and 22 give respectively an even-order
  construction with n(n−2)/4 edges and the lower bound n(n−2)/12 at uniformity three.
  In [arXiv:1406.2714v5](https://arxiv.org/abs/1406.2714v5), the same items
  are **Conjecture 9 and Theorems 12 and 13**, respectively.
- Szabó, *Discussiones Mathematicae Graph Theory* 42 (2022), 315–316,
  [official corrigendum](https://www.dmgt.uz.zgora.pl/publish/pdf.php?doi=2253).
  It corrects only the proof of **DMGT journal Theorem 10**, an upper bound
  for 2-hypertrees (every chain has at most two edges). It does not amend
  the Discrete Mathematics Conjecture 10, DMGT Conjecture 21, or DMGT
  Theorems 20 and 22. A 2-hypertree here does not mean 2-uniform.
- F. A. Behrend, *PNAS* 32 (1946), 331–332,
  [DOI 10.1073/pnas.32.12.331](https://doi.org/10.1073/pnas.32.12.331).
  The classical sphere construction supplies the arithmetic digit set;
  the hypergraph construction and its completion are separate. The
  largest-layer argument and arithmetic-no-carry input are re-proved
  in the enclosed Lean source.
- Repeated searches on 6–7 December 2026 combined author/title, exact
  conjecture text, semicycle, induced matching and the coefficient 1/8.
  No prior resolution in this model was located. This is not a proof of
  novelty. Berge, loose, linear and spanning tight-tree results were not
  counted as evidence about this model.

未把勘误的“定理 10”和原文的“猜想 10”混同。原来的 1/4 构造和 1/12
下界仍成立，但没有用作本文的前提；被推翻的是 1/4 渐近下界猜想。

## 3. Definition audit / 定义对齐

1. Finite vertices are relabelled by the integers below n. An unordered
   edge is represented by its unique strictly increasing triple.
   ModelAudit verifies that Has is equivalent to literal set membership
   for three distinct vertices, and that valid trails stay in range.
2. Every window shifts one position and is a distinct hyperedge.
   Semicycles have equal endpoints, with no extra distinctness
   condition on interior vertices. Chains have different endpoints.
   Chain-connectivity concerns two vertices on a common chain,
   not necessarily its endpoints.
3. Addition preserves chain-connectivity; edge-maximality of a hypertree
   is precisely that every new triple creates a semicycle. The lower
   proof uses only saturation, but the upper proof formally restores
   chain-connectivity with a fresh-pair star.
4. Full reversal preserves validity. The proof does not rotate a
   semicycle, which could insert a nonedge. Canonical triples may of
   course be permuted as sets.
5. The upper automaton uses ordered overlaps and overapproximates
   transitions. Concrete edge-to-state translation, table completeness,
   matching endpoint roles and contradictions for every possible return
   word are checked separately in Lean. The table is not a trusted input.

## 4. Adversarial audit / 主动找错

- wedge_budget.py、threshold_weights.py、linear_error.py：两套独立半圈识别，
  小阶穷举饱和、随机极大扩张、精确分数与加权能量预算交叉检查，以及故意
  破坏常数或度数不平衡条件的负对照。日志保留规模与随机种子。
- role_certificate.py 与 port_automaton.py：用独立的静态位置约束构造转移，
  与 Lean 源码表格逐项比较。覆盖 96² 个有序状态对、104 种转移与八条候选
  回程；删除一条转移必须触发失败。另用按秩动态计数独立核对回程数量。
- portal_nowrap.py：与正文一致的非模坐标实现，五组不同规模和随机选择，
  3,664 个缺失旧三元组全部被封住。核验单端口部件见证，标出四个容许例外。
  两种半圈搜索分别在每个测试实例中发现故意加入的同色交叉格所产生的半圈。
  研发时另以模坐标独立实现压测至 88 个旧顶点；交付的是贴合正文的非模版本。
- completion_audit.py：至 5 个顶点穷举核验自由点对；40 个独立饱和例经
  公共点对星形结构恢复链连通和完全饱和，其中 1 个原不链连通。移除跨侧格
  会让混合旧三元组可加入；故意让部件影子与底图重合的 24 个测试都产生
  半圈；三均匀完全超图 K₄ 无自由点对。另查 1,944 组阶数和容量边界。
- sphere_audit.py：枚举向量与平方范数动态规划两种计数完全一致；
  对等范数层中的 612,615 对编码检查中点。允许进位及混合不同范数层
  的负对照均出现等差数列，其中 80 个不安全进位层被检出。
  另验证 320 个大阶数的尺度边界、端口容量和边数预算。
- diagonal_audit.py：逐项检查共享格点的 96 个角色状态、108 个转移和 8 个候选回程；
  故意删除一个插头到插头转移时，验证失败。核对 11,898 个阶数和整数平方误差；
  错余数为负对照。23 个构造经两种算法确认，13,612 个旧三元组已封闭，
  其中 364 个另用实际加边后的直接搜索复核；加入同色交叉格产生半圈。
  diagonal_failures.py 另查 360 次错误复用同一臂边点对（四窗口半圈）
  和 140 次臂边方向翻转（六窗口半圈），其中 70 次再用直接搜索核对。
  这说明共享格点不等于共享整组接口，本构造不能靠继续合并接口直接压低端口数。
- clipped_weights.py：57,600 个度数点对、1,194 个穷举及随机图和
  56 个饱和超图；不截断倒数的负对照触发逐边能量界的失败。
- stability_audit.py：14,769 个每边至多属于一个三角形的图、360 个随机
  二部图、45 个饱和超图；另核对 17,248 个紧分量的部内影子预算及 6 个
  较大饱和系统（实际触及 6 个小分量影子点对）。故意去掉紧相邻条件和
  用完全图破坏“每边至多一三角形”两个负对照均失败。
- 一条早期公共点对捷径被否定：双向或反向扇边会共享不该共享的点对，
  允许错误的同侧回程。该失败方案不作任何证明前提。

Python checks are disconfirmation tests with explicitly bounded coverage,
not trusted components of the universal proof.

## 5. What Lean certifies / 内核范围

- ClippedMain: the strongest finite lower inequality and the shadow tradeoff.
  Natural numbers and a common positive denominator replace rational weights.
- PortNetwork through PortSkeleton: matching geometry exists using digits;
  dense relabelling has a verified inverse on used labels; actual windows
  translate to checked states; all return words are impossible; every
  omitted old triple is sealed. The count is for the actual modeled base.
- ReuseGuard through DiagonalUpper: shared-cell eligibility, revised overlap table,
  no returning trails, sealed triples, degree and edge budgets, and the integer-square
  error bound at every order n>2601; no progression-free set needed.
- GadgetSeal, SparseUpper, StarExtension: private gadgets are semicycle-free
  with disjoint shadows; closure witnesses and the free-pair count are
  verified; a maximal extension exists; the universal star restores
  chain-connectivity and maintains maximality.
- SharpAsymptotic: an actual minimizer satisfies the rational squeeze
  |8f(n)/n²−1|≤1/C for each positive integer C, eventually.
  conjecture10_false has the exact original denominator cleared.
- QuantitativeUpper: an integer power certificate for every pair u,v
  with 3^u≤6^v. For u>0 this gives upper error exponent 1+v/u.
  The real-exponent rate in the papers also follows directly from
  the audited scale-dependent integer estimate. 
- SphereDigits and SphereUpper formalize the denser supply, generic
  port construction and all-order scale choice. In particular
  sphere_completed gives the exact order, two neighboring scale bounds
  and an explicit integer edge budget; sphere_power_upper also verifies
  the natural-power bound for every rational exponent above 3/2.
  sphere_subexp_error separately checks a squared-excess bound in terms
  of the integer s whenever n≤2^(s²).
- PartitionStability through EdgeStability give finite structural
  inequalities for all semicycle-saturated systems. The proof partitions
  the shadow by actual tight components, charges small components to
  a reciprocal-weight deficit, and uses the counted within-part shadow
  in each component. The 500(E+n) edge bound holds for the same
  partition as the balance and shadow estimates.

Lean 4.14.0 builds everything from an empty module directory with
--trust=0, using only project sources and Init. The allowed standard
axioms are propext, Classical.choice and Quot.sound. Module times and
peak resident memory are recorded. The LaTeX PDFs are rendered and
checked page by page. No private progress notes are necessary for replay.
