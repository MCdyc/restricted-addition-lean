# 四条例外行与一般情形的新约化

**一般情形尚未解决。** 下文列名的定理已在 Lean 4 中证明。`UniformSet` 和 `PositiveGreedy` 仍是待证命题。搜索未发现反例。先前的三行结果见 [Missing.md](Missing.md)。

## 可直接使用的结论

记操作历史为 $g$。每个点初始只有自己的标签，操作 $x\to y$ 把当时 $x$ 的整个集合并入 $y$，每个无序对至多操作一次。令 $T_i$ 为最终的标签集合，$w_i=|T_i|$。集合模型的猜想是在所有 $w_i\le m$、$m\ge1$ 时
$$
 |g|\le U(n,m)=\sum_{j=0}^{n-1}\min(j,m-1).
$$
例外行是含有非自身、且未直接向它发送过的标签的行。对一个顶点集 $B$，只保留两端都在 $B$ 中的操作得到 $g[B]$。下面的 $R$ 是 **重放 $g[B]$ 后** 求出的例外行集合，$r=|R|$。$H$ 是 $R$ 中满足 $x\ne y,\ x\in T_y,\ (x,y)\notin g[B]$ 的有序对数，$T_y$ 在此也只用 $g[B]$ 计算。若两个方向都符合就计两次。

对于原历史，或从原历史中删去每条满足 $y\in T_x$ 的 $x\to y$ 后的图，可以分别做强连通分解。后者记为 `forwardOnly`，删边只用于分解。判断反向可达时用原历史的时间递增路径，判断强连通时忽略时间。计算分量内部 $R,H$ 时要恢复分量内全部原操作。

若 $|g|=U(n,m)+\Delta$ 且 $\Delta>0$，则**两种分解各自**至少有一个完整的强连通分量满足
$$
 r\ge4,\qquad (r-1)\Delta\le (r-3)\left(\binom r2-H\right).
$$
这两个分量可以不同。对 `forwardOnly` 还要求存在排在该分量之前的前驱封闭集合 $D$，使 $4\le m-|D|\le |B|-3$。因此只需检查满足此位置限制的分量。原图相应的精确条件由 `CriticalBlock` 给出。

| 分量内的情况 | 正超出量 $\Delta$ 受到的限制 |
|---|---|
| $r\le3$ | 该分量不能承担超出量 |
| $r=4,\ H=0$ | 至多 2 |
| $r=4,\ 1\le H\le3$ | 至多 1 |
| $r=4,\ H\ge4$ | 该分量不能承担超出量 |
| $r=4$ 且某行作为起点或终点共涉及至少 3 个上述有序对 | 该分量不能承担超出量，包括 $H=3$ 的相应情况 |
| $r\ge4$ | 若 $(r-3)(\binom r2-H)<r-1$，该分量不能承担超出量 |

如果一种分解的所有相关分量都不能承担超出量，精确上界就成立。若只知道原图各相关分量内的例外行数至多 $q\ge3$，则
$$
 |g|\le U(n,m)+\binom{q-1}{2}-1.
$$
这里的误差按最大行数计算，无需对各分量求和。

对应的 Lean 入口为 [uniform_triple_gap](RestrictedAddition/TripleGap.lean)、[sparse_critical](RestrictedAddition/SparseRows.lean)、[forward_critical](RestrictedAddition/ForwardCritical.lean) 和 [forward_sparse、uniform_enough、uniform_forward_test](RestrictedAddition/ForwardTest.lean)。所有主定理均在 `RA` 命名空间中。

## 为何三行结论能对任意行数起作用

更一般地，允许 $w_i$ 超过阈值 $h>0$，记 $O_h=\sum_i(w_i-h)_+$。取任意指定行集 $R$，只要求其余行普通。令 $H(A,B)$ 为从 $A$ 到 $B$ 的上述间接有序对数。对至少三个顶点的历史，[overflow_charges](RestrictedAddition/SparseRows.lean) 构造了同一个非负整数向量 $s$，满足
$$
 |g|+\sum_{i\in R}s_i\le U(n,h)+O_h+\binom r2,
 \qquad
 \sum_{i\in B}s_i\ge\binom{|B|}2+H(R\setminus B,B)\quad(|B|\le3).
$$
这组约束同时成立，求和时没有改变向量。主要步骤如下。

1. [PadAny](RestrictedAddition/PadAny.lean) 添加一组新标签，把溢出问题改写成统一容量问题，保持超出量。普通行按拓扑序排列。每行按原有分配法留下可用位置，分给没有向该行发送过的指定行。$s_i$ 是 $r-1$ 加上分给 $i$ 的位置数，再减去 $i$ 的入度。
2. [FullProject](RestrictedAddition/FullProject.lean) 投影到至多三个指定行及全部普通行。每个被保留的指定行都为外部传来的每个不同标签留出一个位置，包括只有间接路径的标签。[PadScore](RestrictedAddition/PadScore.lean) 和 [TripleScore](RestrictedAddition/TripleScore.lean) 使三行定理在这个投影上仍可用。[Debit](RestrictedAddition/Debit.lean) 将结果转回 $s$。
3. [TripleAverage](RestrictedAddition/TripleAverage.lean) 汇总全部三元组。每行出现 $\binom{r-1}{2}$ 次，每个间接有序对被计入 $\binom{r-2}{2}$ 次，得到
$$
 (r-1)\sum_i s_i\ge r(r-1)+(r-3)H.
$$
与第一条总量预算结合即得上面的超出量限制。
4. 四行时，[FourProfile](RestrictedAddition/FourProfile.lean) 证明若存在超出量，排序后的向量只能为 $(1,1,1,1)$、$(0,1,2,2)$、$(1,1,1,2)$。对每个 $i$，指向它的间接有序对数至多为 $s_i$，从它发出的有序对数至多为 $\sum_j s_j-3-s_i$。这就是表中的单行限制。

## 允许切开强连通分量的证明方法

把顶点分为 $Y,X$，记跨组使用的无序对数为 $c$。只要
$$
 c\le\sum_{i\in X}|Y\cap T_i|,
$$
就能分别证明两组的溢出不等式，再合并。$Y$ 用原阈值 $h$，$X$ 用 $\max(1,h-|Y|)$。这是总数条件，允许部分从 $X$ 到 $Y$ 的操作没有反向路径。证明见 [OneWay.aggregate](RestrictedAddition/OneWayCut.lean)。沿着单向图的强连通分量次序切分时，跨组操作必满足这个条件。计算中始终保留原历史的可达性，转到分量内时再用限制操作只会减少标签数的性质。

[CutProof](RestrictedAddition/CutProof.lean) 允许重复上述切分。剩下的各组若至多六点，或通过前表的充分条件，即可收尾。`overflow_cuts` 适用于所有正阈值，`uniform_cuts` 证明原集合上界，`uniform_component_cuts` 可只处理单向图的相关分量。

[FourExamples](RestrictedAddition/FourExamples.lean) 的七个例子都从十个 1 出发，整数加法上限为 5，合法完成 30 步，恰等于贪心长度。图整体强连通，例外行都是 $0,1,2,3$，$H$ 分别为 0 到 6。[CutExamples](RestrictedAddition/CutExamples.lean) 对七例分别给出分割或行计数证明。例如 $H=0$ 时可取 $X=\{0\}$，$H=2$ 时可取 $X=\{1,2,5,6,7,8\}$。这些是取等例，无法用来证明一般上界。

## 剩余的最小反例

[ReducedCore](RestrictedAddition/ReducedCore.lean) 的 `uniform_iff_reduced` 证明，统一集合猜想等价于排除 `RemainingReduced` 所描述的情形。先将溢出反例的顶点数最小化，再最小化操作数，最后选使右侧最小的首个阈值 $h$。此时同时具有以下性质。

* 恰超出一步，$h\ge4$，$n\ge h+3$，并保留此前 `StrongCore` 的阈值限制。
* 单向图强连通。对任何非平凡有序二分，上述跨组计数条件都严格失败。后者见 `strict_cut`。
* 至少四条例外行，且满足上述所有整数约束和间接有序对总数限制。
* 任删一步，总溢出不变，原来宽度大于 $h$ 的每行都保留它的全部标签。

此最小反例是在全部溢出问题中选出的。`input_forward_sparse` 另给出原始数值输入若有更长方案，在其排序、展开所得历史中直接可见的障碍。`weighted_forward_test` 和 `weighted_cuts` 都只对满足各自条件的合法历史给出贪心长度上界。要推出任意输入的最优性，仍需覆盖所有可能的更长历史。

## 验证与计算边界

在此目录运行以下命令。

~~~powershell
lake build
lake env lean Audit.lean
lake env leanchecker --fresh --verbose RestrictedAddition
~~~

工程共 221 个 Lean 源文件，包括主入口和 `Audit.lean`。审计逐项检查 419 个定理的公理依赖。七个取等例通过 `decide +kernel` 等证明项核验。

独立的 Rust 搜索和 Python 交叉核验放在工作区的 `work/fourhunt`。两个枚举范围重叠，按前缀长度与涉及点数去重后合计 11,456,515 个状态。前缀至多八步，或前缀只涉及至多六个顶点，后缀要求静态无环。将任意规模约到固定规模的论证及后缀动态规划见搜索目录的说明。这部分是计算证据，未加入 Lean 定理或公理。
