# 三条例外行与单个强连通分量的归约

> 本文是上一阶段的记录。[最新证明](Missing.md) 已去掉三对均有操作的条件，覆盖三条例外行的所有缺边形状。

**一般猜想仍待证明，本轮没有找到反例。** 下文的三个无条件结论、两个等价归约和两个取等例子均已用 Lean 4 形式化。原始加法问题、排序与展开的关系见 [README](README.md)。模型的前期证明见 [Uniform.md](Uniform.md) 和 [SCC.md](SCC.md)。

## 1. 本轮结论

起初第 $i$ 行只含标签 $i$。一步 $x\to y$ 表示 $T_y\gets T_y\cup T_x$，每个无序对至多使用一次。设每行最终的标签数不超过 $m\ge1$，令 $t=m-1$，操作数为 $E$。目标上界为

$$
U(n,m)=\sum_{i=0}^{n-1}\min(i,m-1).
$$

标签从 $x$ 到达 $y$，当且仅当存在时间严格递增的有向路径。行 $y$ 最终知道某个非自身、也未直接向它发送的标签时，称它为例外行。静态强连通分量忽略操作时刻。**计算一个分量的内部例外行时，先删掉两端不都在该分量内的操作，再按原顺序计算标签。**

| 已证结论 | Lean 入口 |
|---|---|
| 恰有三条例外行，三对均用过，则 $E\le U(n,m)$。三个方向及所有操作的先后顺序均不受限制。其余行普通即可，三条指定行也允许有普通行。 | [uniform_three_complete](RestrictedAddition/CompleteThree.lean) |
| 每个强连通分量内部至多三条例外行，恰有三条时三对均用过，则 $E\le U(n,m)$。全局例外行数不受限制。 | [uniform_complete_components](RestrictedAddition/CriticalLoss.lean) |
| 若每个分量内部例外行数不超过 $r$，则 $E\le U(n,m)+\binom{\max(r-1,0)}{2}$。因此每个分量至多三条时，无论是否缺边，距目标最多一步。 | [uniform_component_gap](RestrictedAddition/CriticalLoss.lean) |

表中后两条实际只要求检查下文所说的临界分量。取 $r$ 为全局例外行数也有同一误差界，见 [uniform_allocation](RestrictedAddition/AllocationBound.lean)。当 $r>m$ 时还可以使用之前仅依赖 $m$ 的界。

[weighted_allocation 和 weighted_complete_components](RestrictedAddition/ThreeObstruction.lean) 将上界转回排序后的合法加法历史，判据检查的是展开后的集合历史。对原始输入的任意反例，[input_strong_core](RestrictedAddition/RemainingThree.lean) 给出对应的单分量反例。这里没有假设贪心一定最优。

## 2. 为什么三个指定行只可能多一步

把行分成指定行 $R$ 与普通行 $L$，其中 $|R|=r$。普通行之间的直接操作存在拓扑序。令 $d_v$ 为总入度，$s_i$ 为从 $R$ 到普通行 $i$ 的直接操作数。在没有直接向 $i$ 发送的指定行中，任意选出

$$
q_i=\min(r-s_i,t-d_i)
$$

个不同的行来标记 $i$。令 $M_v$ 为各普通行选中指定行 $v$ 的次数，令 $g_v=d_v-M_v$。当 $r\le m$ 时，排在普通行拓扑序第 $j$ 位的行（从零起算）满足 $d_i+q_i\le\min(j+r,t)$。于是

$$
E\le U(n,m)-\binom r2+\sum_{v\in R}g_v .
$$

[单行和双行投影](RestrictedAddition/AllocationLocal.lean) 给出每种标记下同时成立的约束

$$
g_v\le r-1,\qquad g_v+g_w\le 2r-3\quad(v\ne w).
$$

所以至多一行能取 $r-1$，其余至多 $r-2$。代入后，$r\ge1$ 时误差至多 $\binom{r-1}2$。$r=0$ 已由普通行拓扑序处理。$r>m$ 则使用已证的 $\binom{m-1}2$ 界。

特别地，$r=3$ 且超界时，必恰好多一步，**任意**标记下三个得分都为 $(2,1,1)$ 的排列。下面是取等时的进一步约束。

- [Rigid](RestrictedAddition/Rigid.lean) 和 [Peak](RestrictedAddition/Peak.lean) 证明了指定行之间的直接图无有向环。指定行之间所有仅间接到达的标签都必须来自最高分行。最高分行不能参加传递三角形。
- 若有三个不同的指定行，先有 $a\to b$，再有从 $b$ 到 $c$ 的时间递增路径，而没有 $a\to c$，则排除超界。中间路径可以经过普通行。证明见 [TriVia](RestrictedAddition/TriVia.lean) 和 [TriResult](RestrictedAddition/TriResult.lean)。
- 普通行 $i$ 在 $0<q_i<r-s_i$ 时有多个标记方案。[交换论证](RestrictedAddition/Flex.lean) 表明，超界时至多一个普通行能这样选择，且它恰好有一个可选行未选。若确有这样的普通行，指定行之间就不能有仅间接到达的标签。综合结论见 [three_obstruction](RestrictedAddition/ThreeObstruction.lean)。

以上关于超界的断言针对三条指定行。对更多指定行，同类限制适用于达到新误差上界的情形，不能直接套用于任意超过目标一步的历史。

## 3. 三对全部使用的证明

有向三环由上一节的无环性排除。剩下的方向重新命名后是 $a\to b,\ b\to c,\ a\to c$。以下是 [uniform_transitive](RestrictedAddition/CompleteThree.lean) 的思路。

1. 按 $a$ 向另两行发送的两个时刻，把所有普通行向 $a$ 的发送分成三段。向 $b$ 的发送可按 $b\to c$ 分成两段，向 $c$ 的发送为一段。每段取直接发送者及在相应发送之后沿普通行静态边能到达该发送者的普通行，得到六个区域。某些情况下中间行的前段可取空。详见 [TourSource](RestrictedAddition/TourSource.lean) 与 [TourBuild](RestrictedAddition/TourBuild.lean)。
2. 每个普通行 $i$ 用六个布尔值记录所属区域，用三个布尔值记录其标签最终到达 $a,b,c$ 中的哪些行。再用四个布尔值记录 $a$ 两次发送的先后次序及三个反向可达关系。根据这些信息定义三个集合 $Y_a,Y_b,Y_c$，具体公式在 [TourLayer](RestrictedAddition/TourLayer.lean)。
3. 设 $F_v$ 是 $v$ 知道的全部普通标签，$\partial Y$ 是不在 $Y$ 内却向 $Y$ 直接发送过的普通行。对每个普通标签核验一次不等式，再求和，得到普通行向三个指定行的操作数至多为
$$
\sum_{v=a,b,c} \min(|Y_v|,\ |F_v|-|\partial Y_v|).
$$
边界上的扣减按有符号整数计算。各行的标签容量给出 $|F_v|\le t-k_v$，其中 $k_v$ 是该行知道的另外两个指定标签的个数。
4. 在各 $Y_v$ 中按普通行拓扑序取前 $\min(|Y_v|,(t-k_v-|\partial Y_v|)_+)$ 个。区域禁发条件保证同一行 $i$ 被取的次数不超过 $q_i$。加上指定行间恰好的三次操作，就得到 $\sum_{v\in R}d_v\le3+\sum_i q_i$，消去余量即得目标。

[TourTables](RestrictedAddition/TourTables.lean) 用 Lean 的 `decide +kernel` 核验了 $16\times64\times8=8192$ 条逐标签不等式和 $16\times64=1024$ 组余量条件。[TourPoint](RestrictedAddition/TourPoint.lean)、[TourCount](RestrictedAddition/TourCount.lean) 与 [TourCharge](RestrictedAddition/TourCharge.lean) 负责把有限逻辑与任意长度的历史接起来。表格仅枚举每个标签的局部布尔状态，不限制顶点数或操作数。搜索这些公式的程序不属于证明的可信基础。

## 4. 为什么只需控制一个完整分量

设一个前驱封闭的顶点集违反 $E\le U+k$。沿静态强连通分量逆序剥去末尾分量 $B$，令剩余前缀为 $D$，大小为 $d$。若 $d\ge m-1$，则 $B$ 各行入度至多 $m-1$，恰与上界增加的额度相同，剥去它后仍然超界。若 $|D|+|B|\le m$，无序对总数已经足以证明上界。因此必找到一个完整分量满足

$$
d<m-1,\qquad d+|B|>m.
$$

[CriticalFind](RestrictedAddition/CriticalFind.lean) 还证明了 $D$ 和 $D\cup B$ 都前驱封闭，$B$ 是极大的强连通分量。[StrongInduced](RestrictedAddition/StrongInduced.lean) 证明保留 $B$ 的内部操作后仍然强连通。

保留 $B$ 的内部历史 $g$。设行 $i\in B$ 原有 $d_i$ 个来自前缀的直接发送者。这些标签与内部标签不相交，因此内部标签数 $w_i$ 满足 $w_i+d_i\le m$。现在先运行 $g$，然后给每个 $i$ 补入 $d_i$ 个不同的前缀标签，最后按固定顺序用尽前缀内每个无序对。补入时每个前缀行都只含自己，不会引入额外标签。前缀变成普通行，内部的普通行仍是普通行，操作数不减。见 [pad_rows 和 attach_block](RestrictedAddition/AttachBlock.lean)。

这样，原本按全局例外行数计算的误差，只需按这一个分量内部的例外行数计算。[critical_loss_at](RestrictedAddition/CriticalLoss.lean) 对任意非负误差额度 $k$ 证明了这一点。

## 5. 一般猜想的等价形式

记 $b=|B|$，$g$ 为任意只包含 $B$ 上的操作且静态强连通的历史，仍要求无自环、无序对不重复。令 $w_i$ 为行 $i$ 的最终标签数，**此处不设统一容量上限**。写 $z_+=\max(z,0)$。Lean 已证明 `UniformSet` 与下列命题等价。

$$
\boxed{\quad |g|\le U(b,h)+\sum_{i\in B}(w_i-h)_+
       \quad (2\le h<b).\quad}
$$

- 若统一上界失败，取上一节的 $B,D$，令 $h=m-d$。由 $d_i\le d-(w_i-h)_+$、前缀至多 $\binom d2$ 次操作，以及 $U(d+b,m)=\binom d2+bd+U(b,h)$，可知盒中不等式失败。
- 反过来，若盒中不等式失败，新增 $b$ 个前缀行，统一容量定为 $b+h$。给每个 $i$ 补入 $b-(w_i-h)_+$ 个前缀标签，最后用完前缀内部所有无序对。得到 $2b$ 行的统一集合反例，超界量保持不变。

[uniform_iff_strong_overflow](RestrictedAddition/Overflow.lean) 形式化了双向推导。由于 $U(b,h)+\binom h2=b(h-1)$，也可以把目标写成

$$
\sum_{i\in B}\big[(w_i-1-d_i^{\rm in})+(h-w_i)_+\big]\ \ge\ \binom h2,
$$

其中 $d_i^{\rm in}$ 为 $g$ 中的直接入度。左端的两项分别是间接独有标签数、行大小距阈值的不足量。

### 下一步只需排除哪些情形

令 $L(j)=|\{i:w_i\le j\}|$，$F(h)=U(b,h)+\sum_i(w_i-h)_+$。有 $F(h+1)-F(h)=L(h)-h$。若存在超界，取最小的极小值点，即取使 $F$ 达到全局最小值的最小正整数 $h$。[best_threshold](RestrictedAddition/Threshold.lean) 证明 $L(h-1)+2\le h\le L(h)$，所以至少两行恰有 $h$ 个标签。

[StrongCore 和 uniform_iff_remaining_three](RestrictedAddition/RemainingThree.lean) 进一步证明，只需在同时满足下列条件时证明盒中不等式。

1. 图本身强连通，$4\le h$ 且 $b\ge h+3$。
2. $L(h-1)\le h-2$ 且 $L(h)\ge h$。
3. 例外行数满足 $3\le r<\binom h2$。上限来自每条例外行至少有一个间接独有标签。
4. 若 $r=3$，必须至少缺一对，三行间的直接图必须无环，还须满足 [SharpRows](RestrictedAddition/Peak.lean) 的来源和传播限制。

形式化中的 $n$ 只是标签编号的上界，用于计算例外行列表。$h$ 是在分量上重新选出的阈值，不必等于原历史的 $m$。`RemainingThree` 仍是待证命题，名字中的 Three 也不表示只剩三行的情况。特别是三行缺边以及更多例外行的一般情形仍未解决。

## 6. 两个取等例子

两个例子均有 $n=7,m=4,E=15=U(7,4)$。

- [有向三环](RestrictedAddition/TriExample.lean) 的例外行为 $0,1,2$，含 $0\to1\to2\to0$。三条在同一分量内部仍为例外行。
- [传递三角形](RestrictedAddition/TransitiveExample.lean) 的例外行为 $0,1,6$，含 $0\to6,\ 6\to1,\ 0\to1$。全部七个顶点在同一分量中。按时间顺序的操作如下。

```text
(5,2) (0,3) (0,5) (0,6) (4,2) (4,5) (1,4) (6,5)
(1,3) (0,1) (3,6) (0,4) (2,0) (4,3) (6,1)
```

[Audit.lean](Audit.lean) 会打印这两组历史的例外行、操作数、目标值与反例判定，还会打印第二例的每个最终标签集。复核命令见 [README](README.md)。
