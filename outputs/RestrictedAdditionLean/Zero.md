# 四条例外行且 H = 0

> 以下是上一阶段的记录。最新结果见 [Four.md](Four.md)。四条直接边的所有情形均已解决，剩余反例条件也有加强。

**已证明至多缺一对时的精确上界。** 对于缺两对或更多的历史，只要六个分界能按共同顺序定向，或能按下述条件切开，也已证明。部分缺两对的强制环已有独立证明，见 [TwoMissing.md](TwoMissing.md)。剩余情形尚未解决。这里的缺边数只在四条例外行之间计算，普通行的数量不受限制。前一阶段的结果见 [Next.md](Next.md)。

## 结论

设 $g$ 是操作历史。初始时每行只含自己的标签，每个无序点对至多操作一次。执行 $x\to y$ 时把 $x$ 当时的全部标签并入 $y$。记 $T_i$ 为最终集合，$w_i=|T_i|$。若 $T_i$ 含有某个非自身标签 $x$，却没有直接操作 $x\to i$，则 $i$ 是例外行。记其集合为 $R$，其他行记为 $L$。对 $g$ 和 $V$ 的限制 $g[X]$ 只保留两端在 $X$ 中的操作。本文用
$$
r=|R|,\qquad H=\#\{(x,i)\in R^2:x\ne i,\ x\in T_i,\ (x,i)\notin g\},\qquad e_R=|g[R]|.
$$

当 $r=4,\ H=0$ 时，下列条件中有任意一个成立，就对每个正阈值 $h$ 有
$$
 |g|\le U(n,h)+O_h,\qquad U(n,h)=\sum_{i=0}^{n-1}\min(i,h-1),\qquad
 O_h=\sum_{i\in V}\max(w_i-h,0).
$$

1. $e_R\ge 5$，即六个无序对中至多一对未操作。见 [QuadBound](RestrictedAddition/QuadBound.lean) 中的 `RA.Quad.overflow_five`。
2. 例外行可以按 `Gate.Points` 排序，允许任意数目缺边。见 [QuadTransitive](RestrictedAddition/QuadTransitive.lean) 中的 `RA.Quad.overflow_transitive`。
3. 有划分 $V=Y\sqcup X$，两边各含至少一条例外行，且跨组操作总数不超过 $\sum_{x\in X}|T_x\cap Y|$。见 [QuadZero](RestrictedAddition/QuadZero.lean) 中的 `RA.Quad.separating`。删掉另一边后两边各只剩至多三条指定行，所以可应用三行结果。

三条定理也适用于预先指定四行，要求其余行普通且指定行彼此没有隐藏标签。若 $w_i\le h$ 对所有行成立，就有 $O_h=0$。直接使用实际例外行的入口是 [RA.uniform_quad_five_exceptions](RestrictedAddition/QuadComponents.lean)。

## 分量内应用

静态强连通允许沿边行走时忽略时间。标签到达则必须有时间严格递增的路径。先选强连通分量 $B$，在 $g[B]$ 上重新计算 $R,H,e_R$。分量外的路径不用来判断这三项。

* `RA.uniform_quad_components` 在原图的相关强连通分量上使用新判据。
* `RA.uniform_quad_forward` 在 `forwardOnly` 的相关强连通分量上使用判据。分解前先删掉每条目标能按时间到达源的操作，分解后恢复分量内部全部原操作。`RA.weighted_quad_forward` 将这一判据应用于正整数问题的展开历史。
* 以上三个入口使用 `Quad.Solved`，它包括旧的 `Enough` 判据及上面第 1、2 条。第 3 条另由 `separating` 给出。各分量的位置条件见 [CriticalBlock](RestrictedAddition/CriticalBlock.lean)。

## 证明的关键步骤

普通行可按直接边作拓扑排序。$H=0$ 使指定行之间的直接边也可作拓扑排序。这不要求全图无环。固定一个例外行 $a$ 的普通输入 $p\to a$，在该操作之后的普通边上，从 $p$ 沿反向边可到的普通点构成一个区域。这里沿反向边时忽略彼此的时间顺序。

对例外行 $a,b$，[GateDefs](RestrictedAddition/GateDefs.lean) 的 `Points` 要求不存在反边 $b\to a$，且有一个时刻分界。早输入所携带的普通标签全部到达 $b$，或全部到达 $b$ 的某个固定区域点。晚输入的区域不接受 $b$ 的发送。后一条件使用了 $H=0$。直接边一定给出对应方向的分界。未配对时至少有一个方向可用。

### 可以排序时

将六个分界同时向前的顺序记作 $A,B,C,D$。[QuadVec](RestrictedAddition/QuadVec.lean) 选用有理向量
$$
 (1,3,3,1),\quad(0,1,2,1),\quad(0,0,1,1),\quad(0,0,0,1).
$$
按 $D,C,B,A$ 的顺序给输入区域配向量，对每个普通点取包含它的区域所对应向量的线性包。按最后一个非零坐标分层。区域禁发条件限定了各层能用的位置，区域外输入携带的标签支付穿越边界的代价。见 [QuadRoutes](RestrictedAddition/QuadRoutes.lean) 的 `Frame.via_routes`、[QuadPay](RestrictedAddition/QuadPay.lean) 及 [QuadCharge](RestrictedAddition/QuadCharge.lean)。

### 缺一对且排序失败时

按直接边的拓扑序记四行为 $A,B,C,D$。若缺的是相邻对，可按该对可用的方向交换相邻两行。全配对也直接得到共同顺序。[QuadFive](RestrictedAddition/QuadFive.lean) 的 `five_order` 用 Lean 检查了分类的完备性。剩下只有以下三类。表中的预留数按 $A,B,C,D$ 排列，分别是每行能接收的指定行直接输入数的上界，合计恰好为 6。

| 唯一缺对 | 排序失败时使用的方向 | 预留数 | 证明入口 | 逐点证书 |
|---|---|---|---|---|
| $A,D$ | $D\to A$ | 0,1,3,2 | [OuterBound](RestrictedAddition/OuterBound.lean) | [OuterTable](RestrictedAddition/OuterTable.lean) |
| $A,C$ | $C\to A$ | 0,2,1,3 | [InnerBound](RestrictedAddition/InnerBound.lean) | [InnerTable](RestrictedAddition/InnerTable.lean) |
| $B,D$ | $D\to B$ | 0,1,3,2 | [SideBound](RestrictedAddition/SideBound.lean) | [SideTable](RestrictedAddition/SideTable.lean) |

表中反向分界取自两边最后一次向对方区域的发送，证明不在历史里添加操作。例如缺 $A,D$ 时，$H=0$ 迫使 $B\to D$ 早于 $A\to B$，也迫使 $C\to D$ 早于 $A\to C$。由普通行的直接性和区域禁发条件，$D$ 接触 $A$ 的位置只能落在两个分界之前的区域里。缺 $A,C$ 时则保留两个可能的落点。

对每个普通点用十个布尔量表示区域归属 $s$，用四个布尔量 $k$ 表示其标签到达了哪些指定行。`parents` 给出可能直接接收该点的行，`more` 给出其普通后继可能属于的区域，`ban` 给出不能向它发送的行。四层的选择函数 $F$ 保持包含关系，且满足
$$
 |\mathrm{parents}(s,k)|+ |F(\mathrm{more}(s,k))\setminus k|\le |F(s)|.
$$
若某层预留数为 $c$，点在该层中还必须有至少 $4-c$ 个禁发者。逐点证书采用 `decide +kernel` 等内核可检查的证明，覆盖所有布尔状态。它们只处理局部不等式。将任意长历史转成这些状态以及求和的步骤同样在 Lean 中证明。以 $A,D$ 为例，见 [OuterFirst](RestrictedAddition/OuterFirst.lean)、[OuterLast](RestrictedAddition/OuterLast.lean)、[OuterCert](RestrictedAddition/OuterCert.lean) 和 [OuterPay](RestrictedAddition/OuterPay.lean)。

## 为什么强制环不能略过

[QuadExample](RestrictedAddition/QuadExample.lean) 给出了具体历史 `forced`，`forced_tight` 验证从十个 1 出发、上限为 5 的整数加法也合法，整个单向图强连通。例外行是 $\{0,1,5,8\}$，$H=0$，内部五条直接边，唯一缺对是 $\{1,5\}$。`forced_cycle` 和 `forced_not_transitive` 证明存在环 $1\to8\to0\to5\to1$ 且没有任何共同分界顺序。该例完成 $30=U(10,5)$ 步，是取等例。

## 仍需排除的反例

[QuadZero](RestrictedAddition/QuadZero.lean) 的 `zero_iff_remaining` 给出带溢出项的四行零隐藏问题的等价归约。若存在超界历史，`zero_witness` 可在原历史中选取一组顶点 $X$，其中原四条例外行全部保留。在 $g[X]$ 上重新选取阈值 $j$，得到的超界例必须同时满足以下限制。

* 实际例外行仍恰好为原来四行，$H=0$，直接边至多四条，六个分界没有共同顺序。
* 即便只保留单向边，静态图仍强连通。对每个非平凡有序划分，跨组操作数严格大于相应的跨组标签数。
* $4\le j\le |X|-3$，宽度小于 $j$ 的行至多 $j-2$ 条，宽度不超过 $j$ 的行至少 $j$ 条。每个顶点至少参与 $j$ 次操作。[QuadDegree](RestrictedAddition/QuadDegree.lean) 给出更强的局部限制。
* 所有真子集上，对所有正阈值都满足带溢出项的上界。

另一个归约 [fixed_gap](RestrictedAddition/QuadSelect.lean) 保持 $d=n-h$ 不变。若有超界历史，就存在仍超界的诱导子历史，满足 $|X|-j=d$，且
$$
 |X|\le 4d+2.
$$
这个版本不要求子历史同时满足前述所有最小性条件。证明对每个顶点删点，并将阈值减一。各操作恰在 $n-2$ 份重放中保留。令 $p$ 为宽度至少 $h$ 的行数，删点后溢出量之和至多 $(n-2)O_h+dp$。普通行的拓扑序给出 $p\le d+1+r$。对每个单点删除均不再超界的历史，[deletion](RestrictedAddition/QuadDeletion.lean) 得到
$$
 (n-2)(|g|-U(n,h)-O_h)\le dr.
$$
正超出量至少为一，代入 $r=4$ 即得大小限制。

一般猜想的最新等价归约为 [uniform_iff_quad_core](RestrictedAddition/QuadReduced.lean)。上述四行专用限制在相应前提下使用，一般问题还包括其他 $r,H$。

## 复核

在本目录按 [README](README.md) 的命令编译和重放。[Audit.lean](Audit.lean) 包含 513 项公理依赖检查。布尔证书已直接嵌入 Lean 源码，构建无需外部求解器。独立的 SAT 搜索记录只用于寻找反例，不参与这里的形式证明。
