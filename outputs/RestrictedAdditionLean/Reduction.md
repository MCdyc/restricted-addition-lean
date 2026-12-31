# 一般反例能否归约到四条例外行且零内部隐藏标签？

**还未证明这条归约，也未找到严格反例。** 本次用 Lean 4 证明了保留实际例外行的无溢出化、一般集合猜想的等价局部不等式、两个可把局部反例转为目标反例的充分条件，以及归约失败时必须同时出现的几种极值结构。前一阶段的四行定理见 [Four.md](Four.md)。

## 原问题与证明状态

顶点集合为 $V$，大小为 $n$。每行起初只含自己的标签，操作 $x\to y$ 把当时 $x$ 的标签并入 $y$。禁止自环，每一无序对最多使用一次。历史记为 $g$，第 $i$ 行最终的标签集为 $T_i$，宽度为 $w_i$。固定正整数 $h$，定义

$$
U(n,h)=\sum_{j=0}^{n-1}\min(j,h-1),\qquad
O_h=\sum_{i\in V}(w_i-h)_+,\qquad
D_h=|g|-U(n,h)-O_h .
$$

若 $x\ne y$、$x\in T_y$ 而历史中没有 $x\to y$，就称 $(x,y)$ 是一个隐藏有序对。所有这类 $y$ 组成实际例外行集合 $E$。记 $r=|E|$，$H$ 为两端都在 $E$ 的隐藏有序对数。$H=0$ 仍允许普通标签间接进入例外行。

| 命题 | 状态和 Lean 入口 |
|---|---|
| 有 $D_h>0$ 的历史就有 $r=4,H=0$ 的严格超界历史 | 待证定义 [RA.ReduceToFour](RestrictedAddition/ReductionGoal.lean) |
| 要求顶点连续编号、所有 $w_i\le h$，使用原始上界 $U(n,h)$ 的同一归约 | 待证定义 [RA.UniformReduction](RestrictedAddition/NumberedFour.lean)。两种归约等价已经证明 |
| 四行且零内部隐藏时一律不超界 | 待证的 RA.Quad.ZeroStatement。若四行之间至少有四条直接操作，已由前一阶段证明 |
| 一般集合不等式等价于「上述归约成立且四行零隐藏上界成立」 | 已证 [RA.uniform_iff_reduction](RestrictedAddition/ReductionGoal.lean)。两者合起来可由 RA.positive_of_reduction 推出正整数模型的贪心最优性 |

归约是存在性命题，允许改变顶点数、历史和阈值。它没有要求每一步都保持超界，也没有给出一列始终可行的局部删改操作。要推翻这条归约，需证明存在一般反例且不存在目标反例。仅发现一条无法通过某种指定操作简化的历史，无法推翻它。

## 对原始反例的直接结论

1. **可以消除全部溢出，同时保留实际例外行列表和 $H$。** [RA.Realize.actual_rows](RestrictedAddition/ActualRows.lean) 追加一个只以新增点为发送源的尾段。原标签之间的直接边和时间可达关系不变，新增行全是普通行，新的超界步数至少等于原来的 $D_h$。顶点数和阈值可以变大。若目标已是四行零隐藏，[RA.Numbered.reindex](RestrictedAddition/NumberedFour.lean) 还可将顶点连续编号，得到原始 RowBound 模型的严格反例。
2. **任意严格反例都有 $r\ge4$。若实际 $r=4,H>0$，则 $D_h=1$、$1\le H\le3$。** 每个例外点作为隐藏对起点或终点的总次数至多为 2。有向的两条相反隐藏对计两次。见 [RA.Realize.actual_four](RestrictedAddition/ActualProjection.lean)。例如，若只有四条例外行却超出两步，便已能归约到四行零隐藏。
3. **任意行数下的一组充分条件。** 若可排列指定行集 $R\supseteq E$，使每个前后有序对都满足 General.Strong，则上界成立。该条件要求存在一个操作前缀同时符合 Gate.Link 与 Gate.Miss。在 $H_R=0$ 时只需同一顺序下每对都有 Gate.Points。证明见 [GeneralBound.lean](RestrictedAddition/GeneralBound.lean)，连续编号版本见 [RA.uniform_compatible](RestrictedAddition/ReductionLocal.lean)。这是附加条件，未证明所有反例都具有这种排序。

## 等价的局部不等式

在局部模型中，指定 $R$ 和普通行 $L$ 分割顶点，$R$ 可以包含额外的普通行。令 $s=|R|$，$H_R$ 为 $R$ 内的隐藏对数。所有行宽度至多 $t+1$，$s\le t+1$，$L$ 以普通行间直接边的拓扑顺序排列。记 $d_i$ 为总入度，$b_i$ 为来自 $R$ 的入度，$a_i$ 为来自 $L$ 的入度。置

$$
q_i=\min(s-b_i,t-d_i),\qquad
\delta=\sum_{v\in R}d_v-\binom{s}{2}-\sum_{i\in L}q_i .
$$

[RA.Realize.uniform_iff_local](RestrictedAddition/LocalEquiv.lean) 证明一般集合猜想等价于对所有这样的局部模型都有 $\delta\le0$。由一般反例能得到 $\delta>0$。反过来，对局部反例附加 $t+1-s$ 个辅助点，先让 $R$ 发送给辅助点，再执行原历史，随后由辅助点补足普通行，最后在辅助点内加入完整的一组操作。[RA.Realize.realize](RestrictedAddition/RealizeCore.lean) 证明所得历史无溢出，恰好多出 $\delta$ 步。

**这两个方向的保留性质不同。** 从实际反例投影时可以完整保留例外行。反方向的辅助点带着 $R$ 的标签，普通接收行可能因此变成新的例外行。即便局部 $s=4,H_R=0$，也不能直接宣称已获得实际 $r=4,H=0$ 的反例。

## 何时能完成最后一步

取局部反例中 $s$ 最小者，再固定 $R,t$ 取 $|L|$ 最小者，记作 [Critical](RestrictedAddition/LocalMinimum.lean)。已证明 $s\ge4$ 且 $s$ 不超过任何实际反例的例外行数。令

$$
p_i=t-d_i-q_i=(t-s-a_i)_+,\quad
G=\sum_{i\in L}\min(p_i,\operatorname{idx}_L(i)-a_i),\quad
P=\sum_{\substack{i\in L\\ b_i<s}}p_i .
$$

下标从 0 开始。对 $s=4,H_R=0$，下列两条路线任意一条成功就够。

| 判据 | 已验证的构造 |
|---|---|
| $G<\delta$ | [gap_balance](RestrictedAddition/PadGap.lean) 给出精确恒等式 $\lvert g\rvert+G=U(s+\lvert L\rvert,t+1)+\delta$。原历史已严格超界，可直接取为目标反例 |
| $P<\delta$ | [safe_realize 与 safe_four](RestrictedAddition/SafePadding.lean) 仅向已直接接收所有 $R$ 标签的普通行补点。所有普通行保持普通，$R$ 内不出现隐藏对，准确保留 $\delta-P$ 步超额 |

若这两条都失败，则 $G,P\ge\delta$。由 [Critical.residual](RestrictedAddition/ReductionLocal.lean) 可知 $t\ge5$，$R$ 内直接边至多三条。有一条 $p_i>0$ 的普通行缺少前面某个普通点的直接边，还有一条 $p_i>0$ 的普通行缺少某个指定点的直接边。两行未必相同。[pad_targets](RestrictedAddition/LocalDelete.lean) 说明每条 $p_i>0$ 的普通行必须向至少 $\delta$ 个不同的普通行 $j$ 发送，且 $a_j+s>t$。

## 任意指定行数的约束

对上述极小局部反例，令 $F=\sum_{i:q_i>0}(s-b_i-q_i)$。由 [Critical.global 和 Critical.split](RestrictedAddition/LocalMinimum.lean) 得

$$
(s-1)\delta+F+H_R\le\binom{s}{2}.
$$

任意二分 $R=A\sqcup B$，两边非空。令 $H_{A,B}$ 为起终点分属两边的隐藏有序对数，$q_i(A)$ 用 $A$ 替代 $R$ 计算，保留原总入度和阈值。则

$$
\delta+H_{A,B}+
\sum_{i\in L}\bigl(q_i(A)+q_i(B)-q_i(R)\bigr)\le |A||B|.
$$

因此 $s=4$ 时只可能 $\delta=1$ 且 $F+H_R\le3$，或者 $\delta=2$ 且 $F=H_R=0$。对于更大的 $s$，这两式仍不足以排除 $\delta=1$。例如 $s=5,\delta=1,H_R=F=0$ 时整体不等式只要求 $4\le10$。这只说明数值估计还有余量，没有断言该组参数能实现。

另有 [excess_subset](RestrictedAddition/DebitGeneral.lean)。对原始历史的任意指定行集 $R\supseteq E$，若 $D_h>\binom{s-2}{2}+k$，其中 $k$ 为非负整数，则 $R$ 有至少 $4+k$ 个点组成的子集，其中任取四点都没有内部隐藏对且至多有三条内部操作。该结论只保证四点的结构，未证明取出它们后还能保住严格超额。

## 待证的精确命题

[RA.compress_uniform](RestrictedAddition/NumberedFour.lean) 证明有一般反例时，或者得到目标反例，或者得到 [RA.Joint](RestrictedAddition/ReductionJoint.lean) 中的三份见证。

* 在反例顶点数最小的集合上选取操作数最少的历史。它恰好多出一步，至少五行宽度恰好等于阈值，且满足一系列删点、删边和割条件，见 [Short.lean](RestrictedAddition/Short.lean)。
* 在同一顶点集上另取超额最大、其次操作数最多的极值历史，再减少可达关系并重排。每个前缀中跨静态强连通分量的时间可达关系都有直接边。每个隐藏对都在其传播窗口内有一条时间反向的回程路径，见 [HiddenSync.lean](RestrictedAddition/HiddenSync.lean) 和[严格 Hall 不等式说明](../../work/time-normal/README.md)。不能把这份历史与前一份当作同一份使用。
* 第三份是指定行数最小的局部反例。它与前两份有数量上的联系，未要求是其中某一份的诱导子图。剩余局部形态为 $s\ge5$，或 $s=4,H_R>0$，或 $s=4,H_R=0$ 且两种构造都受阻。

**仍需证明的蕴含**为 $\text{ObstructionToFour}\Rightarrow\text{UniformFourFailure}$。这与用户要求的归约等价，Lean 定理名为 RA.uniform_reduction_iff_joint。仅证明所有四行零隐藏历史的上界，还需排除上述三份见证同时存在的可能。

## 一个取等例对归约方法的限制

[StrictExample.lean](RestrictedAddition/StrictExample.lean) 中有 8 点、18 步、阈值 4 的历史，所有行宽度都恰为 4，$r=6$，内部隐藏对为 $(0,4),(3,0),(4,5)$。这里 $18=U(8,4)$，所以 $D_4=0$。

* 对任何非空真子集与其补集构成的有序割，项目里的割不等式都严格成立。限制到任何子集均不能产生超界。删去任何一个顶点后，对所有正阈值都严格低于含溢出项的上界。
* [StrictCap.lean](RestrictedAddition/StrictCap.lean) 证明，对这 18 条有向操作做任意排列，只要仍满足每行宽度至多 4，所有可达关系和 $(r,H)=(6,3)$ 都不变。证明覆盖所有排列。
* [Python 复查脚本](../../work/gen-search/audit.py) 独立计算标签、隐藏对、子集与割，另演示翻转最后一条边会改变可达关系。脚本不负责证明任意排列的结论。

这个例子反驳了把“删一个点或仅重排既有有向操作，保持取等且降低例外行数”推广到所有取等历史的做法。它没有违反原不等式，也没有否定只针对严格反例的归约。集合并集会去重，因此不能直接把它当作整数加法的可行方案。

## 验证

工具链固定为 Lean 4.37.1。本次保留上一版的 442 个证明模块并新增 56 个，另有总入口、审计和独立补充文件，共 501 个 Lean 文件。进入本目录即可运行以下命令。

~~~powershell
lake build
lake env lean Audit.lean
lake env lean -o .lake/build/lib/lean/TwoMissing.olean TwoMissing.lean
$modules = Get-Content replay-reduction.txt | ForEach-Object { $_ -replace '^replaying ', '' }
lake env leanchecker -v $modules
~~~

[构建与公理记录](verification-reduction.txt) 包含 861 项公理检查，覆盖新增模块的 252 个公开定理或引理。依赖仅涉及 Lean 标准的 propext、Classical.choice、Quot.sound 或其子集。[重放记录](replay-reduction.txt) 覆盖所有 56 个新增模块。本次没有对旧模块做全库 --fresh 重放。运行 Python 脚本时请保留断言。
