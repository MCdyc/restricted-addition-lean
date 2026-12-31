# 四条例外行，零隐藏标签，至多缺两对

**已用 Lean 4 证明四行间至少有四条直接操作时的上界。** 包括所有四边的方向和时间顺序，也包括某些只有三条直接操作的历史。一般猜想仍未解决。前一阶段见 [Zero.md](Zero.md)。

## 结论与适用范围

在顶点集 $V$ 上，每行起初只含自己的标签。一次操作 $a\to b$ 将 $a$ 当时持有的全部标签并入 $b$。禁止自环，每一无序对至多使用一次。记历史为 $g$，最终集合为 $T_i$，宽度为 $w_i=|T_i|$，$n=|V|$。若 $T_i$ 中有非自身标签 $x$ 而历史中没有 $x\to i$，则称 $i$ 为例外行。

取 $R$ 包含全部例外行，$L=V\setminus R$。写 $g[R]$ 为两端都在 $R$ 的操作子序列，$e_R=|g[R]|$。记 $H$ 为 $R$ 内满足 $x\ne y$、$x\in T_y$ 且 $x\to y$ 未操作的有序对数量。

当 $|R|\le4,\ H=0,\ e_R\ge4$ 时，对任意正整数 $h$ 有

$$
 |g|\le U(n,h)+O_h(g),\qquad
 U(n,h)=\sum_{i=0}^{n-1}\min(i,h-1),\qquad
 O_h(g)=\sum_{i\in V}\max(w_i-h,0).
$$

若每行宽度都不超过 $h$，右端就只剩 $U(n,h)$。普通行的数量没有上限，整个历史允许静态强连通。四行之间缺失的两对可以共用端点。这里 $H=0$ 只限制指定行之间的标签传播，普通标签仍可间接进入指定行。

| 用途 | Lean 入口 |
|---|---|
| 带溢出项的主定理 | [RA.Quad.overflow_dense](RestrictedAddition/QuadDense.lean) |
| 从实际例外行出发的统一容量定理 | [RA.uniform_quad_dense_exceptions](RestrictedAddition/QuadDense.lean) |
| 两对缺边无公共端点的直接判据 | [RA.uniform_quad_matching](RestrictedAddition/QuadMatching.lean) |
| 按原图或单向图的相关强连通分量逐一使用 | [RA.uniform_quad_dense_components、RA.uniform_quad_dense_forward](RestrictedAddition/QuadDenseBlocks.lean) |
| 正整数问题中满足相应分量判据的合法方案 | [RA.weighted_quad_dense_forward](RestrictedAddition/QuadDenseBlocks.lean) |

分量判据中必须在每个相关分量的诱导历史内重新计算例外行和 $H$。用单向图选分量时，检验的是分量内全部原始操作。正整数推论使用展开历史和定理列出的前缀、排序、合法性等条件。

## 四边证明

五条和六条已由 [QuadBound](RestrictedAddition/QuadBound.lean) 处理。四边的关键是先证明分类完备，再逐类处理普通行的作用。

$H=0$ 保证 $R$ 内直接边可按拓扑序排列。由 [QuadPatterns](RestrictedAddition/QuadPatterns.lean) 的 `count_forward`，六个向前位置的指示量之和恰好是 $e_R$。恰有四条时共有 15 种位置组合。[QuadShapes](RestrictedAddition/QuadShapes.lean) 的 `four_shapes` 对每种组合明确给出行的重排。下表用 $AB$ 表示 $A\to B$，字母是重排后的局部名称。

| 代表图 | 四条操作 | 对应位置组合数 |
|---|---|---:|
| [Flat](RestrictedAddition/QuadShapes.lean) | AC、AD、BC、BD | 1 |
| [Diamond](RestrictedAddition/DiamondBound.lean) | AB、AC、BD、CD | 1 |
| [Cross](RestrictedAddition/CrossBound.lean) | AB、AD、BC、CD | 1 |
| [Fan](RestrictedAddition/FanBound.lean) | AB、AC、BC、BD | 2 |
| [Reflex](RestrictedAddition/ReflexBound.lean) | AB、AC、BC、DB | 2 |
| [Tail](RestrictedAddition/TailBound.lean) | AB、AC、BC、DA | 1 |
| [Apex](RestrictedAddition/ApexBound.lean) | AB、AC、AD、BC | 3 |
| [Basin](RestrictedAddition/BasinBound.lean) | BA、CA、DA、BC | 3 |
| [Spire](RestrictedAddition/SpireBound.lean) | AB、AC、BC、CD | 1 |

前三种是无向四环的不同定向，后六种是传递三角形附带一条边。分类只约束四行之间的直接边，未把普通行引起的接触预设成某个固定顺序。

### 从区域估计到总步数

[PairGraph](RestrictedAddition/PairGraph.lean) 中的 `Pays` 要求只要指定行的有向边保持，就对任何符合条件的普通行和操作顺序给出估计。在补齐后的 `Setup` 里，容量是 $t+1$，$d_i$ 为直接入度，$s_i$ 是来自 $R$ 的直接入度。需证的局部目标是

$$
 \sum_{i\in R}d_i\le 6+\sum_{i\in L}\min(4-s_i,t-d_i).
$$

右端的差按自然数截断。通过 `Scored.finish` 和 `Pays.overflow`，这个估计传回原历史的带溢出项不等式。补齐只在历史末尾添加操作，原顶点不会成为新增操作的源，因此四行内部的有向边保持不变。

具体证明为普通输入划分时间区间。每次输入 $p\to A$ 的区域包括 $p$ 和该操作后在普通静态图上可以走到 $p$ 的普通点。先证明哪些指定行不能向区域发送、哪些标签必须被携带，再把每个普通点所在区域记作布尔向量 $s$，该点标签到达的指定行记作 $k$。对各区域组合给出四个布尔值组成的 $F(s)$。除了单调性和容量限制，还验证

$$
 |\mathrm{parents}(s,k)|+
 |F(\mathrm{more}(s,k))\setminus k|\le |F(s)|.
$$

这里 $\mathrm{parents}$ 记录可能的直接输入目标，$\mathrm{more}$ 加入携带条件要求的区域。上式用于支付直接输入和穿越区域边界的代价。可对照 [SpireDefs](RestrictedAddition/SpireDefs.lean)、[SpireCert](RestrictedAddition/SpireCert.lean)、[SpireTable](RestrictedAddition/SpireTable.lean)、[SpirePay](RestrictedAddition/SpirePay.lean)。有限枚举的是单个普通点的区域状态。由相应引理对全体普通点求和，所以没有假设 $n$ 有界。

### 最后一类的难点

以 $AB,AC,BC,CD$ 为例，缺少 $AD$ 和 $BD$。[SpireCases](RestrictedAddition/SpireCases.lean) 首先判断 $A$ 能否按 `Points` 指向 $D$。能且 $B$ 也能指向 $D$ 时，已有共同顺序。能但 $B$ 不能时由 [FallBuild](RestrictedAddition/FallBuild.lean) 处理。

若 $A$ 不能指向 $D$，则对 $B,D$ 使用 [Tail.total](RestrictedAddition/TailSelect.lean)。它保留某次具体接触的见证，或在没有反向接触时使用空前缀。由 $D$ 指向 $B$ 的一支由 [SpireBuild](RestrictedAddition/SpireBuild.lean) 再分四类。另一支按 $AB$ 先于 $AC$ 且 $D$ 向两次操作之间的 $A$ 输入区域发送这一条件分开。不满足时用 [DropBuild](RestrictedAddition/DropBuild.lean)，满足时用 [OverhangBuild](RestrictedAddition/OverhangBuild.lean) 做额外分割。最后由 [SpireBound](RestrictedAddition/SpireBound.lean) 接回同一个局部估计。这样也覆盖了六个分界不能同时排序的情况。

## 只有三条内部操作时

若能在历史的某一位置插入一条未用的指定行间操作，保持其余行普通、$H=0$ 和无序对不重复，且 $O_h$ 增量至多 1，就得到

$$
 |g|+1\le U(n,h)+O_h(g')\le U(n,h)+O_h(g)+1.
$$

因此原历史也满足上界。[QuadSaturated](RestrictedAddition/QuadSaturated.lean) 的 `overflow_of_insertion`、`overflow_endpoint` 和 `uniform_quad_endpoint` 给出了这个结论及下列两个只检查原历史的充分条件。设 $a,b\in R$ 不同，两个方向都未操作。

* **开头插入** $a\to b$。对每个 $i\ne b$，若 $b\in T_i$ 则 $a\in T_i$。这样除了 $b$，没有别的行得到新标签。见 [FirstPair](RestrictedAddition/FirstPair.lean)。
* **末尾插入** $a\to b$。每个曾直接发给 $a$ 的指定行也曾直接发给 $b$，且 $|T_a\setminus T_b|\le\max(h-w_b,0)+1$。前一项保持指定行内部无隐藏标签，后一项控制溢出增量。见 [LastPair](RestrictedAddition/LastPair.lean)。

[InsertExample](RestrictedAddition/InsertExample.lean) 从旧四边例中删去 $8\to5$，得到 $n=10,h=5$ 的 29 步历史。实际例外行为 $0,1,5,8$，三条内部操作为 $8\to0,1\to0,1\to8$。全图及单向图均强连通，且不存在共同分界顺序。可在开头插入 $0\to5$。定理 `via_endpoint` 只用补边判据推出上界，无需用已知步数作数值比较。这里 $U(10,5)=30$，未超界。

## 剩余问题

[QuadInsertion](RestrictedAddition/QuadInsertion.lean) 的 `saturated_witness` 证明若有四行零隐藏反例，可在允许补边和取诱导子历史的过程中保留指定行。每次补边增加一条内部操作，随后取子历史不会删去这条操作，因而该过程终止。所得到的反例可能改变了历史和阈值。

[QuadSaturated](RestrictedAddition/QuadSaturated.lean) 的 `zero_iff_saturated` 将四行零隐藏问题等价归约到同时满足以下限制的反例。

1. 满足 [ZeroCore](RestrictedAddition/QuadZero.lean) 的全部限制，包括单向图强连通、所有真子集满足上界、无共同分界顺序等。
2. 内部直接操作至多三条。
3. 在任何时刻插入任何指定行间操作，只要仍满足 `ClearFour`，溢出量就必须至少增加 2。若没有可行插入，此条件自动成立。

一般集合猜想的等价归约是 `RA.uniform_iff_saturated`。它还要求解决 `RemainingOther` 中的其他情形，包括更多例外行及四行有隐藏标签时尚未排除的情形。`RA.positive_of_saturated` 是带有这两项前提的正整数推论。当前没有一般证明，也没有找到反例。

## 复核范围

工程使用 Lean 4.37.1。执行 [README](README.md) 中的构建和审计命令即可复查。本次 [构建和公理记录](verification-four.txt) 包括主审计 596 项和旧补充证明 13 项，未引入额外公理。`leanchecker` 单独对 [列出的 23 个模块](replay-four.txt) 做了重放，包括补充证明。此次未进行全工程 `--fresh` 重放。布尔证书的验证在 Lean 内核中完成，构建不依赖 Python 或 SAT 求解器。

独立的 [十点搜索记录](../../work/zerohunt/ten.md) 结合此前结果，在 $n\le10, r\le4,H=0$ 的范围没有找到违反溢出不等式的历史。该搜索未保存可独立核验的不可满足性证书，未计入 Lean 证明。另附 [局部证书脚本检查记录](../../work/forkhunt/checks-four.log)。
