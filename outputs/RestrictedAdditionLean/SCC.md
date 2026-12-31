# 同一强连通分量内的多条例外行

> 本页记录上一轮结果。后续关于三条例外行与一般情形的新归约见 [Three.md](Three.md)。

**已证明每个强连通分量内部至多两条例外行时的精确上界。** 还证明了两种允许同一分量有更多例外行的判据。对任意多条例外行，旧误差项中的每一对可以再省一步。一般情形仍开放，尚未找到反例。

## 1. 命题与结果

初始第 $i$ 行只有标签 $i$。按历史顺序执行 $x\to y$，把第 $y$ 行替换为它与第 $x$ 行的并。每个无序对至多用一次。设行数为 $n$，标签数上限为 $m\ge1$，操作数为 $E$，记 $t=m-1$。目标为

$$
 E\le U(n,m)=\sum_{i=0}^{n-1}\min(i,t).
$$

[已有构造](RestrictedAddition/Remaining.lean)总能达到右端。令 $T_v$ 为最终标签集，$P_v$ 为给 $v$ 直接发送过的点集。若 $T_v\setminus(\{v\}\cup P_v)$ 非空，称 $v$ 为例外行，其余称普通行。全局例外行数记为 $r$。**静态可达**忽略各次操作的时刻，用来划分强连通分量。**时间可达**要求路径的操作时刻严格递增，刻画实际标签传播。

| 已由 Lean 证明的结论 | 入口 |
|---|---|
| 全图至多两条例外行，允许它们处在同一强连通分量 | [at_most_two](RestrictedAddition/ComponentBound.lean) |
| 每个强连通分量只保留内部操作后，至多两条例外行 | [uniform_components](RestrictedAddition/ComponentBound.lean) |
| 例外行可按下文的规则分成若干一人组或两人组 | [uniform_ordered](RestrictedAddition/UniformPlan.lean) |
| 只由例外行组成的干扰图，每个强连通分量至多两点 | [uniform_interactions](RestrictedAddition/RemainingSCC.lean) |
| 没有结构限制时，$E+\lfloor r/2\rfloor\le U(n,m)+\binom r2$ | [uniform_paired](RestrictedAddition/UniformPlan.lean) |
| 加权历史经辅助点展开后应用上述结论 | [weighted_components、weighted_paired](RestrictedAddition/UniformPlan.lean) |

第二行允许任意多条来自先前分量的输入。Lean 用 [InternalTriple](RestrictedAddition/LocalTriple.lean) 表示同一强连通分量内存在一个诱导子集，限制到该子集仍有至少三条例外行。若某个内部标签只通过间接路径到达，在放回同一分量的其他点后，这条路径仍存在，而且不会补出原来两端之间的直接边。因此这个表述与检查整个分量一致。

## 2. 双行证明怎样省下一步

先考虑整图只有 $a,b$ 两个可能的例外行。其余点集 $L$ 依照普通点之间的边排成拓扑序。记普通点 $i$ 的普通直接前驱数为 $\alpha_i$，全部直接前驱数为 $d_i$。若把 $a,b$ 放在列表开头，下标从零开始的第 $j$ 个普通点满足 $d_i\le\min(j+2,t)$。前两个位置合计只有一个名额。因此需要从普通行的余量中找回 $d_a+d_b-1$ 个名额。以下设 $t\ge1$，$t=0$ 时没有合法操作。

### 由操作时刻确定区域

对每次普通点 $p\to v$，在这一步之后的后缀中，只保留普通点之间的边。从 $p$ 沿边反向遍历，把所有能静态到达 $p$ 的普通点加入集合，包含 $p$ 自身。对选定的一批 $p\to v$ 取并，称为它们的区域。全部取入时记为 $A_v$。对普通点集 $X$，记 $\partial X$ 为不在 $X$ 内且向 $X$ 有直接边的普通点。

[PairArea](RestrictedAddition/PairArea.lean) 证明了两个关键事实。第一，$v$ 不会给区域内的点直接发送。第二，若 $i\in\partial X$，则存在一个选定的 $p\to v$，在这一步之前已经有 $i\to p$。第二个事实给出了确切的时间顺序，因而可在后续操作中继续传播标签 $i$。

### 选择分界时刻

若两点间有边，把它记为 $a\to b$。若没有边，可以调换两点名称。总使 $b\to a$ 不存在。

* 若 $b$ 已经时间可达 $a$，令 $k=1$，把 $a$ 的普通输入全放在晚组。标签 $b$ 已经占用 $a$ 的一个名额。
* 其余情况取 $k=0$。若有 $a\to b$，用它分界。若没有这条边，但有一方向另一方区域发送，选择这种发送中最后一次，交换名称使其为 $a\to x$，其中 $x\in A_b$。若两点没有直接边而存在时间可达关系，优先调换方向使用上一种情形。
* 若两个方向都没有这种发送且没有直接边，令早组为空。

记 $a$ 的早、晚两组输入对应的区域为 $P,Q$，记 $V=A_b$。早组的直接前驱及 $\partial P$ 的点在分界前就能到达 $a$。再经过分界操作，它们必在 $V$ 中或能时间到达 $b$。当 $k=0$ 时，$b$ 不可能给 $Q$ 中的点发送。否则 [area_cross](RestrictedAddition/PairArea.lean) 会给出一次更晚的 $b$ 向 $A_a$ 的发送。有直接边时，这会让普通点从 $b$ 收到 $a$ 的标签，迫使 $a$ 向其直接发送，矛盾。没有直接边时则与最后一次的选取矛盾。具体证明见 [PairSplit](RestrictedAddition/PairSplit.lean) 与 [PairOrient](RestrictedAddition/PairOrient.lean)。

### 两次标记与一次抵消

构造两个可以相交的点集

$$
Y=P\cup V,\qquad Z=Q\cup(P\cap V).
$$

令 $p$ 为 $a,b$ 收到的普通直接输入总数，若有 $a\to b$ 则 $\delta=1$，否则为零。令 $F=T_b\cap L$，$G=T_a\cap L$。对每个普通标签逐一检查它属于哪些点集，[pair_count_slots](RestrictedAddition/PairUnion.lean) 得到

$$
\begin{aligned}
p &\le |Y|+|Z|,\\
p+|\partial Y| &\le |F|+|Z|,\\
p+|\partial Z| &\le |Y|+|G|,\\
p+|\partial Y|+|\partial Z| &\le |F|+|G|.
\end{aligned}
$$

例如，同时给两行发送的点属于 $Y\cap Z$。而 $\partial Z$ 中若有点不在 $G$，它必在 $Y\cap F$ 且没有直接给 $b$ 发送。这使同一个标签可以在上面四种计数中分别找到足够的名额。

利用 $|F|+\delta\le t$ 和 $|G|+k\le t$，定义

$$
c_Y=\min\{|Y|,(t-1-|\partial Y|)_+\},\qquad
c_Z=\min\{|Z|,(t-k-|\partial Z|)_+\}.
$$

分别展开两个最小值的四种组合，得到 $d_a+d_b=p+\delta\le c_Y+c_Z+1$。这里 $z_+=\max(z,0)$。

在拓扑序中分别标记 $Y$ 的前 $c_Y$ 个点和 $Z$ 的前 $c_Z$ 个点。若标记 $Y$ 中的某点，它的普通前驱只能是更早的已选点或外部前驱，故 $\alpha_i\le t-2$。同理，$Z$ 中被标记的点满足 $\alpha_i\le t-k-1$。

| 某行被标记的情况 | 缺少的例外发送者数至少为 | 全部入度上界 |
|---|---:|---:|
| 仅 $Y$ | 1 | $t-1$ |
| 仅 $Z$ | $2-k$ | $t-1$ |
| 两组都选中 | 2 | $t-2$ |

当 $k=1$ 时，$P$ 为空，交叠点必同时属于 $Q$ 和 $V$，所以仍然缺两个发送者。每次标记在下标界和标签容量界中都能各省一个位置。对普通行求和再加上两条例外行，就得到 $E\le U(n,m)$。见 [PairMark](RestrictedAddition/PairMark.lean)、[PairCharge](RestrictedAddition/PairCharge.lean)、[PairBound](RestrictedAddition/PairBound.lean)。

### 先前分量的贡献

已有 $s$ 个点在前面的分量中。设 $d_i^{\rm out}$ 是来自这些点的直接输入数。它至多为 $s$，并且这些标签与区块内部标签不重合。[project_block](RestrictedAddition/PairProject.lean) 保留内部操作的原顺序，将这些外部输入从各行的标签容量中扣除。

若 $s\ge t$，每个新增位置的上界都是 $t$。否则用 $t-s$ 作为内部阈值，普通行的总入度至多是 $s+\min(d_i^{\rm in},t-s)$。两条例外行的外部输入数可以不同，[pair_offset](RestrictedAddition/PairOffset.lean) 对两者分别计数。由
$U(s+b,m)-U(s,m)=bs+U(b,m-s)$
可以追加整个大小为 $b$ 的分量。最后 [last_component](RestrictedAddition/Components.lean) 逐次剥离没有边指向剩余点的末分量。

## 3. 同一分量超过两条例外行

将例外行分组，每组 $B$ 有一行或两行。令 $A$ 表示已经排在前面的例外行，$F$ 表示后面的例外行。令 $s=|A|$，$s_D(i)$ 表示 $D$ 中给 $i$ 直接发送的行数。组的区域是保留 $B\cup L$ 的内部操作后，各 $v\in B$ 的区域 $A_v$ 的并。

[Ordered](RestrictedAddition/GroupOrder.lean) 要求 $F$ 不向 $B$ 及其区域发送。另一种检验是只对例外行建图。若 $x$ 给 $v$ 或 $A_v$ 中的某点直接发送，就画 $x\to v$。每个强连通分量至多两点时可以按分量顺序安排各组。[ZoneOrder](RestrictedAddition/ZoneOrder.lean) 为便于从末分量开始归纳，将此图的所有边反向存储，强连通分量不变。

更一般地，可选 $h\ge s$，使组中及其区域内每个点都满足 $s+s_F(i)\le h$。这个组的代价为 $|B|h+\binom{|B|}{2}$。任一普通点能为本组贡献的余量是

$$
g_B(i)=\min\big\{|B|-s_B(i),\ (t-\alpha_i-s-s_B(i)-s_F(i))_+\big\}.
$$

双行证明在保留的子历史中适用。把各组的余量累加时不会重复使用同一个名额。具体地，设 $M_A(i)=\min(|A|-s_A(i),t-d_i)$，则
$M_A(i)+g_B(i)\le M_{A\cup B}(i)$。当 $g_B(i)>0$ 时，将 $d_i=\alpha_i+s_A(i)+s_B(i)+s_F(i)$ 代入即可验证。见 [room_step](RestrictedAddition/GroupRoom.lean)。

总成本为 $w$ 的分组满足 $E+\binom r2\le U(n,m)+w$。若各组都取 $h=s$，成本之和恰为 $\binom r2$。若完全不限制组间发送，将例外行任意两两配组，剩余一行单独分组，取 $h=r-|B|$。此时 $w=2\binom r2-\lfloor r/2\rfloor$。结合先前结论与每条例外行至少少一次直接输入的事实，[uniform_four_bounds](RestrictedAddition/UniformPlan.lean) 给出

$$
E-U(n,m)\le\min\left\{
\binom{m-1}2,\
\binom{(n-m-1)_+}2,\
\binom r2-\lfloor r/2\rfloor,\
\left(\binom m2-r\right)_+
\right\}.
$$

## 4. 一个三条例外行的紧例

$n=7,m=4$，下标从零开始，依次执行

```text
1→3  6→5  0→1  4→0  2→3
0→2  6→0  2→6  1→2  5→0
1→5  4→1  4→6  4→2  3→4
```

静态环 $0\to1\to2\to3\to4\to6\to5\to0$ 经过所有点。三条例外行的情况如下。

| 行 | 直接发送者 | 最终标签 | 只间接到达的标签 |
|---|---|---|---|
| 4 | 3 | 1, 2, 3, 4 | 1, 2 |
| 5 | 6, 1 | 0, 1, 5, 6 | 0 |
| 6 | 2, 4 | 0, 2, 4, 6 | 0 |

将 $[4]$ 放在 $[5,6]$ 前面。第 4 行只在最后一步接收，区域只有 3。第 5、6 行均未给 4 或 3 发送，故分组有效。Lean 验证了结构假设，又独立核对了 $15=U(7,4)$。见 [GroupExample](RestrictedAddition/GroupExample.lean) 和 [by_groups](RestrictedAddition/RemainingSCC.lean)。这是上界取等的实例。

## 5. 剩余情形与搜索结果

[uniform_iff_remaining_scc](RestrictedAddition/RemainingSCC.lean) 证明了原猜想与排除以下历史等价。取长度恰为 $U(n,m)+1$ 的前缀，检查的所有条件都针对这个前缀。

* $m\ge4$，$n\ge m+3$，$3\le r<\binom m2$。
* 至少一个强连通分量有三条内部例外行。
* 对每个把所有例外行放到 $R$ 中的划分，干扰图都有至少三个点属于同一强连通分量，无法形成上述有序分组。任意可行的分组成本都严格大于 $\binom{|R|}2$。

这些是必要条件。尚缺的是解决这种互相干扰的三个或更多例外行，或给出满足容量限制而超过上界的实际历史。[input_scc_obstruction](RestrictedAddition/RemainingSCC.lean) 说明原加权问题若有反例，排序并展开后的同一个历史也必须满足这些结构条件。

### 定向搜索的范围

[cycle.py](cycle.py) 用布尔可满足性求解器搜索长度至少 $U(n,m)+1$ 的历史。固定三个候选例外行之间形成有向三角形，并按拓扑序编号其余普通点。程序为无序对引入全序变量，沿早于下一步的边传播标签，得到可覆盖所有实际标签的变量集合。候选例外行的覆盖集合允许多放标签。若求解成功，程序会正向重放真实操作并检查长度与容量。这里的有向三角形只覆盖干扰图存在三点强连通分量的一部分情形。

主搜索还要求每点至少与 $m$ 个点配对。$(10,5),(10,6),(11,5),(11,6),(11,7),(12,6)$ 六组均达到每组约 24 万次冲突的预算，结果为 `None`。去掉最低度限制后，两组较小参数 $(7,4),(8,5)$ 返回不可满足，$(9,5)$ 达到预算。三组把目标调回 $U$ 的对照搜索都产生了可重放的历史。详见 [主搜索](cycle.log)、[小实例](small-cycle.log) 和 [对照](control.log)。搜索输出均独立于 Lean 证明，不作一般结论的依据。

### 复核

使用工程固定的 Lean 4.37.1。进入解压目录，运行以下命令。

```powershell
lake build
lake env lean Audit.lean
lake env leanchecker --fresh --verbose RestrictedAddition
```

可选的搜索使用装有 python-sat 的 Python 环境。重跑三份日志所用的命令如下。

```powershell
python cycle.py 240000
python -c "from cycle import search; search(7,4,40000,False); search(8,5,40000,False); search(9,5,40000,False)"
python -c "from cycle import search; search(7,4,30000,False,0); search(8,5,30000,False,0); search(9,6,30000,False,0)"
```
