# 联合割不等式与有条件的五行到四行归约

**一般归约与贪心最优性仍待证明。本次没有找到严格反例。** 在[上一阶段](Reduction.md)的基础上，证明了两种条件下可以把五条例外行的严格反例降到四行局部反例或直接得到目标反例。四行局部反例的实际例外行恰为指定的四行，但仍可能只违反局部上界。主要入口为 [FiveToFour.lean](RestrictedAddition/FiveToFour.lean)、[RefinedFour.lean](RestrictedAddition/RefinedFour.lean) 和 [TightReduction.lean](RestrictedAddition/TightReduction.lean)。

## 一、怎样检查原始历史

顶点集为 $V$，历史为 $g$。每行初始只含自己的标签，按时间执行 $x\to y$ 时将 $x$ 的当前标签并入 $y$。每一无序对最多操作一次，禁止自环。记 $w_i$ 为最终宽度，$d_i$ 为直接入度。如果 $x\ne y$ 且 $y$ 最后拥有 $x$ 的标签却没有直接操作 $x\to y$，则称 $(x,y)$ 为隐藏有序对，称 $y$ 为例外行。

将顶点分为指定行 $R$ 和普通行 $L$，所有实际例外行都须在 $R$ 中。可以直接取 $R$ 为所有实际例外行。记 $r=|R|$，$H$ 为两端均在 $R$ 的隐藏有序对数，$H_x$ 为其中以 $x$ 为起点的数量。对 $i\in L$ 记 $a_i$ 为来自普通行的入度，$b_i$ 为来自指定行的入度。于是 $w_i=1+d_i=1+a_i+b_i$。

给定正整数 $h$，记实际超额为

$$
D=|g|-\sum_{j=0}^{|V|-1}\min(j,h-1)-\sum_{i\in V}(w_i-h)_+.
$$

原始统一集合模型有 $w_i\le h$，最后的溢出项为零。以下原始历史的结论也允许有溢出。若 $D>0$，称为严格反例。保留下列普通行

$$
C=\{i\in L:a_i+r\ge h,\quad b_i<r\}.
$$

另记 $P=\{i\in L:w_i\ge h\}$。对 $x\in R$，令 $I_x$ 为从 $(R\setminus\{x\})\cup P$ 直接发给 $x$ 的操作数。注意 $C$ 和 $P$ 的定义不同。

| 条件 | 已证明的结论 |
|---|---|
| 任意 $r\le h$ 且 $D>0$ | $|C|\ge2$。故 $|C|\le1$ 可以直接判定原始上界成立，见 [actual_two](RestrictedAddition/ActualExtra.lean) 和 [uniform_one_active](RestrictedAddition/FiveToFour.lean) |
| $r=4$ 且 $D>0$ | 仅保留 $R\cup C$ 上的操作，$R$ 中所有点仍在同一静态强连通分量。对每个 $x\in R$ 都有 $I_x\ge D+H_x$，见 [four_strong](RestrictedAddition/ActualComponent.lean) 和 [full_inputs](RestrictedAddition/ActualJoint.lean) |
| $r=4$ 且 $D>0$，每个 $I_x\le1$ | 必有 $H=0$，可得到目标反例，见 [compress_single_inputs](RestrictedAddition/RefinedFour.lean) |
| $r=5$ 且 $D>0$，删行后 $R$ 不再强连通 | 得到四行零隐藏的实际反例或四行局部反例，见 [five_separated](RestrictedAddition/FiveToFour.lean) |
| $r=5$ 且 $D>0$，$H>0$ 且每个 $I_x\le1$ | 同样降到上述四行问题，见 [five_single_inputs](RestrictedAddition/FiveToFour.lean) |

强连通性使用有向边，路径不要求时间递增。这里删除普通行只是为了检验连通性，不能据此断言删行后的历史仍严格超界。

## 二、为什么能降行

令 $t=h-1$。对任意 $A\subseteq R$，记 $s_A(i)$ 为来自 $A$ 的直接入度，定义

$$
q_A(i)=\min(|A|-s_A(i),(t-d_i)_+),\qquad
u_A(i)=|A|-s_A(i)-q_A(i).
$$

假设指定行数小于 $r$ 的所有局部模型均满足局部不等式。$r=4$ 时这条假设已无条件证明。把指定行分成非空的 $A,B$，另将普通行任意分成 $X,Y$。记 $H_{A\to B}$ 为起点在 $A$、终点在 $B$ 的隐藏有序对数。新的[联合割不等式](RestrictedAddition/ActualJoint.lean)给出

$$
D+H_{A\to B}+\sum_{i\in X}q_A(i)
\le
\sum_{v\in A}s_{B\cup X}(v)
+\sum_{i\in Y}\min\{s_{B\cup X}(i),u_A(i)\}.
$$

证明先在无溢出的局部模型上分别估计保留 $A$ 的费用和同时删除 $B,X$ 的费用，再把不等式带回原始历史。详见 [JointCut.lean](RestrictedAddition/JointCut.lean)。当 $A=\{x\}$ 时，取 $X=P$，则每个 $i\in Y$ 的 $u_A(i)=0$，右边只剩 $I_x$。

若 $D>0$，对每个非平凡分割，都必须能由 $B$ 走到 $A$，中途只经过 $u_A(i)>0$ 的普通行。这些点都在 $C$ 内。否则把普通行按是否能沿这种路径走到 $A$ 分成两组，右端两项都会消失。由此得到上述强连通性。见 [ActiveComponent.lean](RestrictedAddition/ActiveComponent.lean)。

反过来，若强连通性或输入下界 $I_x\ge1+H_x$ 失败，就不能再假设所有较小局部模型都满足局部不等式。[descend](RestrictedAddition/TightReduction.lean) 证明，此时若尚无目标反例，则存在指定行数严格更小的极小局部反例。当 $r=5$ 时，已有下界排除了少于四行的可能。

## 三、四行还需要解决什么

局部模型要求宽度至多 $t+1$，并按普通行的直接边给 $L$ 排拓扑序。局部超额为

$$
\delta=\sum_{x\in R}d_x-\binom r2-\sum_{i\in L}q_R(i).
$$

[RowRetention.lean](RestrictedAddition/RowRetention.lean) 证明，若某条指定行没有隐藏输入，可把它降为普通行、重新排序，且局部超额不减。因此，局部超额严格为正且指定行数最少时，指定行集合恰好就是实际例外行集合。[RobustLocal.lean](RestrictedAddition/RobustLocal.lean) 还证明，删掉任意少于 $\delta$ 条以指定行为目标的操作，指定行仍然全是例外行。

不过，局部超额与实际超额仍有差异。令 $\operatorname{idx}_L(i)$ 从 0 开始，记普通行的缺口总量为

$$
G=\sum_{i\in L}\left(\min(\operatorname{idx}_L(i)+r,t)-\min(a_i+r,t)\right).
$$

对上述极小局部模型，原历史在阈值 $t+1$ 的实际超额为 $\delta-G$。因此，得到四行局部反例还不保证得到四行实际反例。令 $P_{\rm omit}$ 表示前一阶段安全补点省去的操作数。[SaturatedGap.lean](RestrictedAddition/SaturatedGap.lean) 证明选取边数极大的局部反例后有 $G\le P_{\rm omit}$。若 $G\ge\delta$，先前的两种构造都会受阻，且缺少普通前驱与缺少指定行输入的现象可在同一普通行上出现。

对于**实际**四行反例，取普通行拓扑序，令

$$
F=\sum_{i\in L:q_R(i)>0}u_R(i),\qquad
V_{\rm miss}=\sum_{y\in R:w_y<h}(4-|T_y\cap R|),
$$

其中 $T_y$ 是最终标签集。由 [HiddenBudget.lean](RestrictedAddition/HiddenBudget.lean) 得

$$
3(D+G)+F+H+V_{\rm miss}\le6.
$$

特别地，$H>0$ 时 $D=1$、$G=0$，且 $F+H+V_{\rm miss}\le3$。$H=3$ 时每个未达到阈值的例外行都已拥有四个例外标签。这里的 $G$ 用原始阈值 $t=h-1$ 计算。

## 四、其他一般性结果和证明入口

* [HighClique.lean](RestrictedAddition/HighClique.lean) 用逐步消去发送点的方法构造一个互不配对、合计持有全部标签的点集，再对完全配对的子集计数。[ActualExtra.lean](RestrictedAddition/ActualExtra.lean) 把相应上界带回允许溢出的原始模型，证明了 $|C|\ge2$。
* [RootOrder.lean](RestrictedAddition/RootOrder.lean) 允许每个直接输入源独立选择接收点，放宽了此前的排序判据。[RootCircuit.lean](RestrictedAddition/RootCircuit.lean) 证明任意行数的零内部隐藏反例中都存在一对双向时间不可达的指定点，并且有一个普通输入源满足 MissedRoot 的全部限制。
* [BareLocal.lean](RestrictedAddition/BareLocal.lean) 证明可同时选取操作数极大、前缀刚性且不能在指定改写条件下严格缩小可达关系的局部见证。这些条件与前一阶段的最短历史和另一份极值历史可以同时保留，三份历史可不同。
* [TightReduction.lean](RestrictedAddition/TightReduction.lean) 中的 RA.uniform_reduction_iff_tight 给出当前待证的等价命题 $\mathrm{TightObstruction}\Rightarrow\mathrm{UniformFourFailure}$。仍需处理所有删行和输入检验都通过的大规模反例、四行有隐藏对的情形，以及四行局部超额被缺口抵消的情形。

## 五、复核

[工程目录](README.md) 使用 Lean 4.37.1。相对上次提交，本次新增 24 个证明模块、140 个公开定理或引理，原有 498 个证明模块均未修改。[验证记录](verification-cuts.txt) 包含主库构建、审计和补充证明的 1,001 项公理检查，仅依赖 Lean 标准公理或其子集。[重放记录](replay-cuts.txt) 覆盖全部 24 个新增模块，未对旧模块执行全库 --fresh 重放。在本目录运行

~~~powershell
lake build
lake env lean Audit.lean
lake env lean -o .lake/build/lib/lean/TwoMissing.olean TwoMissing.lean
$modules = Get-Content replay-cuts.txt | ForEach-Object { $_ -replace '^replaying ', '' }
lake env leanchecker -v $modules
~~~
