# 三条例外行缺边时的精确上界

**三行的全部情形已通过 Lean 4 证明。** 这次消去了原来多出的一步。三对之间可以只用两对、只用一对，也可以一对都不用。直接操作的方向、先后次序，以及标签是否会沿间接路径传递，都没有额外限制。

## 结论及使用范围

最初第 $i$ 行只有标签 $i$。每一步 $x\to y$ 把 $x$ 当时的全部标签并入 $y$，每个无序对至多用一次。若一行最终收到某个非自身标签，且该标签的出发点没有直接向它发送，则称这行为例外行。静态强连通性只看有向边，标签传播还要求时间递增。计算一个分量的**内部例外行**时，只重放两个端点都在该分量内的操作，保持原有次序。

设 $m\ge 1$，最终各行至多有 $m$ 个标签。若每个静态强连通分量内部至多有三条例外行，则

$$
 E \le U(n,m)=\sum_{j=0}^{n-1}\min(j,m-1).
$$

这里 $E$ 为操作总数。即使把不同分量的例外行合起来远多于三条，结论依然成立。用全局例外行集合与分量取交集，也能给出充分条件，因为内部例外行必是全局例外行。

以下定理在 [RemainingFour.lean](RestrictedAddition/RemainingFour.lean) 中，命名空间为 `RA`。

| 入口 | 适用条件或结论 |
|---|---|
| `uniform_three` | 可任取三条指定行，要求其余行普通。三条指定行本身允许是普通行。 |
| `uniform_three_exceptions` | 全局例外行至多三条。 |
| `uniform_three_per_component` | 每个完整强连通分量的内部例外行至多三条。 |
| `uniform_three_components` | 实际只需检查 `CriticalBlock` 所指定的分量。 |
| `weighted_three_components` | 排序后原题的一条合法操作历史，若其展开所得集合历史满足上述分量条件，长度不超过贪心值。 |
| `input_four_core` | 原始输入若有更长合法方案，排序并展开后必出现单分量反例，其中至少四条内部例外行。 |
| `uniform_iff_remaining_four` | 一般集合猜想和下文的 `RemainingFour` 等价。 |

`weighted_three_components` 的判据检查展开后的历史。要断言给定输入上贪心最优，需要排除该输入的所有更长合法历史。**一般贪心最优性仍未解决。**

## 证明主线

记 $t=m-1$。$m\le3$ 已由 `small_rows_three` 处理。将三个指定点记为 $A,B,C$，其余普通点按静态拓扑序组成 $L$。把一条普通输入 $p\to v$ 对应的区域定义为 $p$ 和在此次操作以后只沿普通边能静态到达 $p$ 的普通点。将指向 $v$ 的这类区域合并得到 $X_v$。有两条关键性质。

1. $v$ 不会向 $X_v$ 中的点发送。
2. 区域外的普通点若直接发给区域内的点，它的标签就会随该区域的一次输入到达目标。对特定见证链应用此性质时，可以固定同一次输入。

见 [PairArea](RestrictedAddition/PairArea.lean)、[GatePass](RestrictedAddition/GatePass.lean) 及 [EarlyWitness](RestrictedAddition/EarlyWitness.lean)。

### 第一步　给缺边选择分界时刻

有实际边时取那次操作。无实际边时，考察两端向对方区域发送的最后一次操作。若没有这类操作，可以用空前缀。`Gate.Arrow` 记录的是一个满足传播与禁发条件的前缀，它可以由接触时刻给出。**定向没有往原历史里增加任何操作。**

- 三对可以按传递顺序定向时，[GateOrder](RestrictedAddition/GateOrder.lean) 将普通输入分成六组。标签计数和普通行剩余容量逐项核验，见 [GateTables](RestrictedAddition/GateTables.lean)。
- 若三个指定点中每次实际到达都有同向直接操作，即 `Gate.Clear`，即使接触成环也可取最后一个关键事件，再用六组区域计数。见 [GateChoose](RestrictedAddition/GateChoose.lean)、[WheelBuild](RestrictedAddition/WheelBuild.lean)、[WheelCount](RestrictedAddition/WheelCount.lean)、[GateClear](RestrictedAddition/GateClear.lean)。
- 若有间接而无直接的传递，原先的标记上界迫使其来源唯一。两个不同目标的情形由 `Gate.sink` 排除。若唯一的间接传递与接触方向同向，目标多占用一个标签位置，改进的双行估计可省下一步，见 [GateAlong](RestrictedAddition/GateAlong.lean)。

### 第二步　只剩一种逆向循环

假设仍然超界。[GateReverse](RestrictedAddition/GateReverse.lean) 和 [GateResidue](RestrictedAddition/GateResidue.lean) 允许重新命名三条指定行，使接触环为

$$
 A\to B,\qquad B\to C,\qquad C\to A,
$$

而唯一间接到达、没有同向直接操作的有序对为 $C\to B$。此时 $B$ 不能到达 $A$，$A$ 不能到达 $C$。对每条缺边，`Gate.gap_of_forced` 还给出某次普通输入以及严格更晚的接触，所以可选出三个真实的分界时刻 $T_{AB},T_{BC},T_{CA}$。

[RemainingOrders](RestrictedAddition/RemainingOrders.lean) 将三行命题等价地拆为两支，两支都已有证明。

| 条件 | 已证定理 | 方法 |
|---|---|---|
| 存在实际边 $A\to B$，或 $T_{BC}\le T_{AB}$ | [Five.other_orders](RestrictedAddition/FiveFinish.lean) | 把 $A,C$ 的普通输入各分早晚两组，$B$ 不分组。按 $C\to A$ 的接触位置分两类，对五个区域给出两套计数。|
| $A,B$ 缺边且 $T_{AB}<T_{BC}$ | [Early.early_missing](RestrictedAddition/EarlyFinish.lean) | 用最早高点的普通前驱集合和两次严格计数推出矛盾。|

五区域部分共有 $2\times 2^5\times 2^3=512$ 个标签状态，由 [FivePoint](RestrictedAddition/FivePoint.lean) 在 Lean 内核中核验。这里枚举的是每个标签的局部状态，点数和操作数没有上限。

### 第三步　最后一支为什么不可能超界

这里 $A,B$ 缺边且 $T_{AB}<T_{BC}$。若普通点 $i$ 的普通入度 $h_i\le t-3$，称它为低点，否则称为高点。在超界假设下，低点由所有没有向它直接发送的指定点标记，高点没有标记且总入度为 $t$。记 $M_v$ 为 $v$ 标记的点，$P_v$ 为直接送给 $v$ 的普通点，$D_v$ 为 $v$ 获得但没有直接送给它的普通标签，令 $J_v=M_v\cup D_v$。将指定点的总入度减去标记数，三个差依次为 $1,1,2$。所以

$$
 |J_A|\le t-1,\qquad
 |M_B|+|D_B|\le t-2,\qquad |M_C|+|D_C|\le t-2 .
$$

对 $B$ 用到隐藏的 $C$ 标签另占一格。见 [EarlyScore](RestrictedAddition/EarlyScore.lean)。

取 $X_B,X_C$ 中拓扑序最早的高点 $q_B,q_C$。它们存在，因为 $|P_v|>|M_v|$。$q_v$ 至少有 $t-2$ 个普通前驱，且这些前驱都在 $J_v$ 里。上述容量不等式迫使等号成立，$J_v$ 正好是全部普通前驱，另外两个指定点都直接发给 $q_v$。尤其，$D_v$ 的标签必通过 $q_v$ 的同一条见证输入到达 $v$。见 [EarlyRich](RestrictedAddition/EarlyRich.lean)、[EarlyWitness](RestrictedAddition/EarlyWitness.lean)。

三组高点两两不交。先从最早公共高点的前驱数排除 $X_B,X_C$ 的交叠，进而由 $T_{AB}<T_{BC}$ 推出 $q_B$ 早于 $q_C$。所有在 $T_{AB}$ 前直接送给 $A$ 的点都早于 $q_C$。这就能先后排除 $X_A$ 与另外两个区域有公共高点。再将两条见证输入的发送点同时放进 $D_A$，利用 $|J_A|\le t-1$ 得到 $D_C\subseteq J_A$。见 [EarlyTime](RestrictedAddition/EarlyTime.lean)、[EarlyDisjoint](RestrictedAddition/EarlyDisjoint.lean)、[EarlyContain](RestrictedAddition/EarlyContain.lean)。

最后取 $G$ 为 $T_{CA}$ 前直接送给 $C$ 的高点，$O=M_C\setminus J_A$。则 $G\subseteq J_A$。考察 $C$ 晚区域是否有高点，若有就数最早高点的普通前驱，两种情况均给出 $|G|>|O|$。于是

$$
 N=(J_A\setminus G)\cup O,\qquad |N|\le t-2 .
$$

$D_B$ 和 $B$ 的早组直接发送点均属于 $N$。若 $B$ 的晚区域还有高点，最早者缺少 $A,B$，至少要有 $t-1$ 个普通前驱，而这些前驱都属于 $N$，不可能。因此晚组直接发送点也都在 $N$ 中。但 $|P_B|+|D_B|=t-1$，且两者不交，与 $|N|\le t-2$ 矛盾。完整计数见 [EarlyEnd](RestrictedAddition/EarlyEnd.lean)。

### 第四步　接回全局

[EarlyFinish](RestrictedAddition/EarlyFinish.lean) 合并两支得到 `RA.three_bound`。[RemainingOrders](RestrictedAddition/RemainingOrders.lean) 借助 `attach_block` 将临界分量和前缀合在一起，附加的行仍然普通。代入已证的两个分支，即得到 [RemainingFour](RestrictedAddition/RemainingFour.lean) 的分量定理。中间文件 `RemainingThree`、`RemainingMissing`、`RemainingChain` 保留了先前归约，最新入口为 `RemainingFour`。

## 一般情形的剩余问题

若统一集合不等式有反例，则存在单个强连通分量 $B$，其内部历史 $g$ 在某个整数阈值 $h$ 满足

$$
 |g|> U(|B|,h)+\sum_{i\in B}\max(w_i-h,0),
 \quad h\ge4,\quad |B|\ge h+3,\quad
 4\le r < \binom h2 .
$$

这里 $w_i$ 是重放 $g$ 时第 $i$ 行的最终宽度，$r$ 是这次重放的例外行数。还可要求宽度至多 $h-1$ 的行不超过 $h-2$ 条，宽度至多 $h$ 的行至少有 $h$ 条。以 $h=4$ 为例，剩下的 $r$ 仅可能为 4 或 5。`RemainingFour` 中的 Four 表示下界，仍含更多例外行的情形。`positive_of_remaining_four` 显式保留这个尚未证明的前提。

## 取等与复核

[MissingSeeds](RestrictedAddition/MissingSeeds.lean) 给出五种缺边形状的单分量取等样例和五个带超额的样例。[MissingExamples](RestrictedAddition/MissingExamples.lean) 将前五个样例接入定理。例如 `RA.MissingHunt.NoneSeed` 的 10 个点在同一个强连通分量内，只有第 0、1、2 行例外，这三行之间没有直接操作，$m=4$ 时恰有 $24=U(10,4)$ 步。[MissingEdit](RestrictedAddition/MissingEdit.lean) 证明了搜索中的删边剪枝引理。搜索程序不参与三行定理的证明。

在工程根目录执行

```powershell
lake build
lake env lean Audit.lean
lake env leanchecker --fresh --verbose RestrictedAddition
```

检查 `Audit.lean` 中的 `#print axioms RA.three_bound`、`#print axioms RA.uniform_three_per_component`、`#print axioms RA.input_four_core` 及其他定理。三行上界的证明不需要将统一集合猜想设为公理。
