# 统一集合模型的 Lean 4 续证（前一阶段）

> 后续已补齐每个强连通分量内至多两条例外行的情形，并改进一般误差界。参见 [多条例外行续证](SCC.md)。

**一般上界仍未完全证明，暂未找到反例。** 这次得到一个适用于任意 $n,m$ 的分块定理，给出三个可同时使用的误差界，并将剩余问题写成和原命题等价的 Lean 命题。

## 1. 精确目标和当前结果

共有 $n$ 行，初始第 $i$ 行只有标签 $i$。一次操作 $x\to y$ 将第 $y$ 行替换为两行的并，其他行不变。每个无序下标对至多用一次。$m\ge1$，每行最终至多包含 $m$ 个不同标签。集合只会增大，因此终态约束也保证过程中的约束。操作总数记为 $E$。

设 $T_y$ 为第 $y$ 行最终 的标签集，$P_y$ 为直接给 $y$ 发送过的点集。若 $T_y\setminus(\{y\}\cup P_y)$ 非空，称 $y$ 为**例外行**。同一个标签经过多条路径到达，只要还存在直接发送，就不属于这个差集。记例外行数为 $r$。设 $d=\max(n-m,0)$，$t=m-1$，目标为

$$
E\le U(n,m)=\sum_{i=0}^{n-1}\min(i,m-1).
$$

若 $m\le n$，右端为 $nt-\binom m2=\binom n2-\binom{d+1}2$。若 $m>n$，右端为所有下标对的总数。这个次数总能达到，见 [uniform_attained](RestrictedAddition/Remaining.lean)。

| 已证范围 | 对应定理 |
|---|---|
| $m\le3$，任意点数 | [small_rows_three](RestrictedAddition/SmallRows.lean) |
| $n\le m+2$，任意上限 | [uniform_two](RestrictedAddition/UniformTwo.lean) |
| $n\le6$，任意上限 | [uniform_six](RestrictedAddition/UniformCheck.lean) |
| $r\le1$，允许多个环相交 | [uniform_one_row](RestrictedAddition/OneRow.lean)、[at_most_one](RestrictedAddition/UniformCheck.lean) |
| 可分成若干有序块，每块内部至多一条例外行 | [uniform_blocks](RestrictedAddition/Blocks.lean) |

[uniform_three_bounds](RestrictedAddition/UniformCheck.lean) 对任意历史证明了

$$
E-U(n,m)\le\min\left\{
\binom{m-1}{2},\
\binom{\max(d-1,0)}{2},\
\binom r2\right\}.
$$

所有组合数上项不足二时取零。下面给出三条证明的要点。

## 2. 例外行的时间顺序与分块定理

首先证明一条关于直接发送的引理。若某组点中每个通过时间递增路径到达另一个点的标签也都直接送过，则组内操作图无环。事实上，取第一条组内边 $a\to b$。若有 $b\to z$，它一定更晚，故 $a$ 能到达 $z$，而 $z=a$ 会重复使用配对。因此有直接边 $a\to z$。删去 $b$ 后，其余有组内前驱的点仍有组内前驱。以此归纳得到源点。对每个子集也可重复同一论证，从而得到拓扑序。见 [Direct](RestrictedAddition/Direct.lean) 和 [DirectOrder](RestrictedAddition/DirectOrder.lean)。

### 只有一个目标 $v$ 可以有间接传入的新标签

将其余点按拓扑序排成 $L$，下标从零开始。令 $p=|P_v|$。若暂时把 $v$ 放在第一位，则 $L$ 中第 $j$ 点至多接收 $\min(j+1,t)$ 次。这些上界之和正好是 $U(n,m)$，但尚未计入 $v$ 收到的 $p$ 次。下面找出 $p$ 个不同的点，每点能在该估计上再少算一次。

对每次 $a\to v$，只看它**之后**的边，取所有能沿有向边到达 $a$ 的点，包括 $a$ 自身。这里路径上的边无需时间递增。取这些点集的并，记为 $A$。所有 $v$ 的直接发送者都在 $A$。

1. $v\notin A$。否则对某个 $a\to v$，有使用后续边的路径 $v\to y\to\cdots\to a$，且离开 $v$ 后不再经过它。如果 $y=a$ 就重用了同一对。否则 $a\to v\to y$ 按时间递增，因而有 $a\to y$，在 $L$ 中产生有向环。
2. 若 $z\notin A$ 且有 $z\to x$、$x\in A$，则 $z\ne v$，且 $z$ 是 $v$ 的间接标签。取见证 $x\to\cdots\to a$。边 $z\to x$ 必早于 $a\to v$，否则 $z\in A$。故 $z$ 可以随见证链的第一条边传播，迫使 $z$ 向链上的下一点也有直接边。这条直接边仍须早于 $a\to v$。沿链重复，得到 $z\to a$ 早于 $a\to v$。所以 $z$ 到达 $v$，且 $z=v$ 会重用配对。$z$ 没有直接给过 $v$，否则 $z\in A$。见 [before_cut](RestrictedAddition/LateCut.lean)。

在 $L$ 中取 $A$ 最早的 $p$ 个成员。每个成员在 $A$ 内至多有 $p-1$ 个直接发送者。来自 $A$ 外的发送者都是 $v$ 的间接标签，至多 $t-p$ 个。因此该成员至多接收 $t-1$ 次。此外 $v$ 不能直接发给它，故至多接收 $j$ 次。与原来的 $\min(j+1,t)$ 相比，每点节省至少一次，抵消了 $v$ 的全部 $p$ 次。

### 多条例外行

取任意包含所有例外行的点集 $R$，其余点按拓扑序排成 $L$。此节记 $r=|R|$。对 $v\in R$，只用 $L\cup\{v\}$ 的内部历史构造刚才的 $A_v$。令

$$
b_v=(|P_v|-(r-1))_+.
$$

因为其他 $r-1$ 个例外点总共只能向 $v$ 直接发送至多 $r-1$ 次，$A_v$ 在 $L$ 中至少有 $b_v$ 个成员。选取其中最早的 $b_v$ 个。设 $L$ 中的点 $i$ 被 $k$ 个例外点选中。

这些例外点都不能给 $i$ 发送，所以 $|P_i|+k\le j+r$，这里 $j$ 是 $i$ 在 $L$ 中的下标。还要证明 $|P_i|+k\le t$。若 $k>0$，任选一个选中了 $i$ 的 $v$。把 $i$ 的发送者分成三部分来估计。

- $L\cap A_v$ 中至多 $b_v-1$ 个。
- $L\setminus A_v$ 中至多 $t-|P_v|$ 个，因为它们都是 $v$ 的间接标签。
- $R$ 中至多 $r-k$ 个。

三项相加恰好是 $t-k$。这一步允许多个例外行选择同一个 $i$，见 [MultiCut](RestrictedAddition/MultiCut.lean) 和 [MultiSlot](RestrictedAddition/MultiSlot.lean)。

当 $r\le m$ 时，按 $R$ 在前、$L$ 在后的顺序逐项求和，得到更强的 [uniform_multi_sharp](RestrictedAddition/Multiple.lean) 不等式。

$$
 E+\binom r2\le U(n,m)+\sum_{v\in R}\min(r-1,|P_v|).
$$

因此只要右侧求和不超过 $\binom r2$，就已得到精确结论。用 $r(r-1)$ 粗估该求和给出误差 $\binom r2$。若 $r>m$ 可直接使用第 3 节的上界。

### 任意多个有序块

把顶点分成有序块，跨块的边都从较早块指向较晚块。每个块内部，至多有一行 $v$ 能从本块收到非直接传入的新标签，来自前面各块的标签不受此限制。边的执行时刻可以跨块交错。

若前面已有 $a$ 行，将新块的 $v$ 排在本块第一位。前面各行的操作已由归纳计数。现在只给 $v$ 选取 $(|P_v|-a)_+$ 个点，其他点的计数与多行证明相同。这样 $v$ 还要计入的次数至多为 $\min(a,t)$，正是这个位置的贪心额度。每次追加一块都不产生额外误差。[Blocks](RestrictedAddition/Blocks.lean) 直接证明了这一形式。

## 3. 从满行得到的上界

每行至多接收 $t$ 次。接收恰好 $t$ 次的行必然没有额外间接标签。若存在满行，在这些行的拓扑序中取第一个，其 $t$ 个直接发送者全都不是满行。若没有满行且 $n\ge m$，也有至少 $t$ 个未满行。于是 $E\le nt-t=U(n,m)+\binom{m-1}2$。小于 $m$ 个点时直接数全部无序对即可。见 [uniform_gap](RestrictedAddition/UniformFull.lean)。

[weighted_gap](RestrictedAddition/Remaining.lean) 还把这一界通过原来的辅助点归约传回了加权问题。

## 4. 从未用对得到的上界

记 $q=\binom n2-E$。当 $d\ge1$，已证明 $q\ge 2d-1$。目标是 $q\ge \binom{d+1}2$，两者相差 $\binom{d-1}2$。

若某点关联至少两条缺边，删去它并在其余点上对 $d-1$ 归纳。否则缺边组成匹配。设匹配有 $q$ 对，剩余全邻接点组成 $U$。每对选一端，加上 $U$，得到一个所有配对均已使用的团。由[团引理](RestrictedAddition/UniformClique.lean)，每个这样的团均有一行包含它的全部标签。

若每个包含整个 $U$ 的行都至少漏 $d$ 个端点，覆盖 $2^q$ 个选择需要至少 $2^d$ 个这样的行。另一方面，删去一个全邻接点并对 $|U|$ 归纳，可为每个 $u\in U$ 各找出一行，包含 $U\setminus\{u\}$ 但漏掉 $u$。最后一次操作使发送行包含于接收行，因此所有见证可以避开这一个发送行。若 $2^d\ge2q$，就需要至少 $2q+|U|$ 行，矛盾。$q\le1$ 时直接用团引理。若 $d\ge2$ 且 $q\le2d-2$，有 $2q\le 4(d-1)\le2^d$，因此得到所需线性下界。

代码见 [MatchingCount](RestrictedAddition/MatchingCount.lean)、[MatchingGap](RestrictedAddition/MatchingGap.lean) 和 [UniformGap](RestrictedAddition/UniformGap.lean)。当 $d\le2$，该方法已经给出精确结论。

## 5. 已确认的缺口和复核方法

[Remaining.lean](RestrictedAddition/Remaining.lean) 中的 `uniform_iff_remaining` 证明了 `UniformSet ↔ Remaining`。只要存在一个反例，就可取其长度 $U(n,m)+1$ 的前缀。这个前缀仍满足所有配对与标签限制，并且必须同时满足

- $m\ge4$ 且 $n\ge m+3$。
- 至少两条例外行。
- 不存在上面所述的有序分块。

这列出的是本工程中已经由 Lean 推出的必要条件。原先的手写证明和程序枚举可排除更多小规模情况，尚未全部移入 Lean。

[UniformExamples](RestrictedAddition/UniformExamples.lean) 给出两个九点、标签数上限五的例子，均经内核验证，均有 26 步。

- `overlapping` 中有四个有向三角形共享顶点 0，例外行只有 0。
- `dense` 的例外行为 4 和 7。标签 3 间接到达 4，标签 4 间接到达 7。定理 `dense_no_blocks` 证明两个例外行无法在有序分块中分开。它达到 $U(9,5)=26$，没有超过该值。

[UniformCheck](RestrictedAddition/UniformCheck.lean) 给出可执行检查器 `refutes`，由 `refutes_spec` 证明其返回真当且仅当传入序列构成统一集合反例。以下示例可以放在项目根目录并用 `lake env lean Try.lean` 运行。

```lean
import RestrictedAddition
open RA

#eval exceptions 9 UniformExamples.dense
#eval refutes 9 5 UniformExamples.dense
example : refutes 9 5 UniformExamples.dense = false := by decide +kernel
#check RA.disprove
#check RA.uniform_iff_remaining
```

候选成功时，`RA.disprove` 直接从检查等式导出 `¬ UniformSet`。单次返回假只排除该序列。

### 工程外的独立计算

反向集合搜索覆盖 120 组参数，共 211,831,200 次退火提案，没有发现反例。这是启发式搜索，提案可能重复。另对 $n=9,m=5$ 检查了全部 223 个经过剪枝和同构去重的候选缺边图，重新运行得到每个 27 步模型均不可满足。该结论依赖此前的八点等小规模结果、图枚举及 SAT 求解器，未转成 Lean 不可满足性证书。脚本和数据在单独的 `UniformSearch` 目录，未被证明工程导入。
