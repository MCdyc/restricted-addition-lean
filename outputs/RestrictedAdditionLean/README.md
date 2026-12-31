# 受限加法的 Lean 4 证明

**一般贪心最优性仍待证明。** 已证明贪心方案总可执行，给出了若干无条件最优性定理，还把一般情形归约为一个集合计数命题。没有把待证命题写成公理。所有代码只导入 Lean 自带的 `Std` 和本工程模块，工具链固定为 Lean 4.37.1。

**[联合割与有条件的五行到四行归约](Cuts.md)** 已证明四行反例的强连通性、直接输入下界和加强的超额限制。对未通过相应检验的五行反例，已有到四行局部问题的降行定理，见 [FiveToFour.lean](RestrictedAddition/FiveToFour.lean)。一般归约仍待证明。最新记录包括[公理检查](verification-cuts.txt)和[新模块重放](replay-cuts.txt)。

**[上一阶段的一般归约](Reduction.md)** 已证明无溢出化可以保留实际例外行与内部隐藏对数。若实际只有四条例外行且内部有隐藏对，任何反例只能超出一步，内部隐藏对至多三个。一般归约的准确声明见 [NumberedFour.lean](RestrictedAddition/NumberedFour.lean)，仍需处理 [三份极值见证同时存在的情形](RestrictedAddition/ReductionJoint.lean)。上阶段[构建及公理审计](verification-reduction.txt) 和 [56 个新增模块的独立重放](replay-reduction.txt) 已通过。

**[四行零隐藏问题的前期证明](Four.md)** 已证明四条例外行之间至多缺两对时的上界。只剩三条直接操作时，若能在开头、末尾或中间补入一条操作并保持四行条件，且溢出增量至多 1，也已证明。该阶段的一般集合猜想等价归约见 [QuadSaturated.lean](RestrictedAddition/QuadSaturated.lean) 的 `RA.uniform_iff_saturated`。该阶段的验证记录见 [verification-four.txt](verification-four.txt) 和 [replay-four.txt](replay-four.txt)。

**[前一阶段的零隐藏结果](Zero.md)** 包括有共同分界顺序时的任意缺边情形、固定差值的反例规模限制和分量判据。另见[缺两对的补充定理及取等例](TwoMissing.md)，独立入口为 [TwoMissing.lean](TwoMissing.lean)。

**[上一阶段证明与定理索引](Next.md)** 已用 Lean 证明四条例外行的若干精确情形，并对任意行数建立了按间接路径计数的上界。新增单向图分解、递归分割判据及七个四行取等例。一般集合猜想等价于排除 [ReducedCore.lean](RestrictedAddition/ReducedCore.lean) 中同时满足多项限制、恰好多出一步的反例。

**[三行定理](Missing.md)** 已用 Lean 证明只要每个强连通分量内部至多三条例外行，统一集合模型的精确上界就成立。三对之间可以全部缺边。一般集合猜想等价于排除单个分量内部至少四条例外行的超额反例，见 [RemainingFour.lean](RestrictedAddition/RemainingFour.lean)。此前阶段见 [Three.md](Three.md)、[SCC.md](SCC.md) 和 [Uniform.md](Uniform.md)。

## 如何复核

在包含 `lakefile.toml` 的目录打开 PowerShell，依次运行以下命令。

```powershell
lean --version
lake build
lake env lean Audit.lean
lake env lean TwoMissing.lean
lake env leanchecker --fresh --verbose RestrictedAddition
```

最后一条用 Lean 内核在新环境里重放整个工程及其导入项，耗时会比普通编译长。查看 [Audit.lean](Audit.lean) 可区分定理的参数和它依赖的公理。已有终端若找不到 `lean`，重新打开终端即可，也可在当前 PowerShell 中执行以下一行。

```powershell
$env:Path = "$env:USERPROFILE\.elan\bin;$env:Path"
```

## 模型和读法

工作在自然数上，原题正整数版本是 [Input.lean](RestrictedAddition/Input.lean) 的 `RA.PositiveGreedy`。不依赖竞赛给出的输入规模上限。下标从 0 起，有序对 `(x,y)` 表示把 **当前的** $a_x$ 加到 $a_y$ 上。每步要求两个下标不同、都在范围内、两数之和不超过 $K$，同一无序对在整个序列中至多用一次。未用的下标允许初值大于 $K$。

排序后令 $S_j$ 为前 $j$ 项之和，$m$ 为满足 $S_m\le K$ 的最大前缀长度，定义

$$
c_i=\max\bigl(\{0\}\cup\{j: 1\le j\le i,\ S_j+a_i\le K\}\bigr),
\qquad G=\sum_{i=0}^{n-1} c_i.
$$

按 $i=n-1,\ldots,0$ 处理目标，依次加上编号为 $0,\ldots,c_i-1$ 的数。这样每次用到的加数仍为初值。具体定义见 [Basic.lean](RestrictedAddition/Basic.lean)。[Relabel.lean](RestrictedAddition/Relabel.lean) 对带编号的输入做排序，证明换标前后可达的所有步数完全相同，并给出使用原下标的操作序列 `unsortedPlan`。

- `Optimal n K a` 表示按当前顺序构造的方案合法、长度等于 $G$、每个合法序列的长度均至多为 $G$。用它讨论贪心最优性时通常假设已排序。
- `Solved n K a` 对任意输入次序表述同样结论，使用内部排序后映射回原编号的方案。
- `Exact n K a L` 断言存在长度 $L$ 的合法序列，且所有合法序列均不超过 $L$。

## 主要已证结果

| 范围 | 定理 | 文件 |
|---|---|---|
| 任意输入，贪心可行并达到 $G$ | `unsortedPlan_legal`、`unsortedPlan_length` | [Relabel](RestrictedAddition/Relabel.lean) |
| 任意初值，所有存在逆拓扑序的合法历史至多 $G$ 步 | `dag_bound` | [Forward](RestrictedAddition/Forward.lean) |
| 任意点数，初值全为同一正数 | `solved_equal` | [Equal](RestrictedAddition/Equal.lean)、[Input](RestrictedAddition/Input.lean) |
| 任意点数，$m\le 3$ | `small_rows_three`、`solved_small` | [SmallRows](RestrictedAddition/SmallRows.lean)、[Input](RestrictedAddition/Input.lean) |
| 除去最大一项，余下的和不超过 $K$ | `solved_near_full` | [NearFull](RestrictedAddition/NearFull.lean) |
| 任意输入，$n\le 5$ | `solved_five` | [Input](RestrictedAddition/Input.lean) |
| 非等初值的缩放充分条件 | `solved_scaled`、`optimal_multiples` | [Projection](RestrictedAddition/Projection.lean)、[Multiples](RestrictedAddition/Multiples.lean) |
| 已解前缀后再接若干满足条件的点 | `optimal_extend`、`optimal_active` | [Extension](RestrictedAddition/Extension.lean) |

除专门讨论逆拓扑序的一行外，上表的最优性定理都允许操作图有向环。$n\le5$ 时，若 $m\ge4$，则 $m\ge n-1$，否则适用 $m\le3$。

## 两条证明路线

### 按出现次数计数

把每个初值写成一个带编号的形式变量。每次相加保留所有重复项。若最终第 $i$ 行有 $r_i$ 项，记 $b_h=\#\{i:r_i>h\}$。不要求每一步都满足数值上限，仍有

$$
E\le\sum_{h=1}^{n-1}\min(n-h,b_h).
$$

这是 [Layers.lean](RestrictedAddition/Layers.lean) 的 `layers_bound`。关键是 [Pivot.lean](RestrictedAddition/Pivot.lean) 的 `exists_pivot`。选好顶点 $v$ 后，删去关联操作，再删掉每个非邻点的第一次接收。[CutCount](RestrictedAddition/CutCount.lean) 和 [CutLoss](RestrictedAddition/CutLoss.lean) 分别证明删掉的步数上界，以及其他曾接收过的点的项数至少减少一。等初值的最优性由这个删点思路得到。

当 $m>0$，设 $w_i=1$（$i<m$），否则 $w_i=1+\max(0,m-1-c_i)$。在 $w$ 上重放原历史得到 $R_i$。由 `projection_bound`，

$$
E\le G+\sum_i (R_i-m)_+ .
$$

若每个 $i$ 都满足 $K w_i < (m+1)a_i$，则严格不等式在每次相加后仍成立。每个更新后的目标真实值至多为 $K$，所以它的投影值至多为 $m$。未更新的点也满足 $w_i\le m$，从而 $E\le G$。一个特例是所有初值均为正整数 $d$ 的正整数倍，且最小的 $m=\lfloor K/d\rfloor\ge1$ 个数均等于 $d$。

**这个误差项确实可能为正。** 在 $K=13$、初值 $[1,1,1,4,10,10,10]$ 时，先把前三项分别加给最后三项，共九步。然后按 $0\to1,1\to2,2\to0$ 操作，前三项变成 $[4,2,3]$。再把前三项加给下标 3，恰达到 13。总共 15 步，等于最优值，但这一行投影值为 10，超过 $m=4$ 达 6。[Examples](RestrictedAddition/Examples.lean) 中的 `cycle_optimum` 和 `cycle_gap` 验证了这个例子。它排除了“所有合法历史的投影都不超限”这一猜想，仍符合贪心最优性。

### 按不同标签计数

若只保留每个初始下标是否出现，操作就是集合的并。标签 $x$ 在最终行 $y$ 中出现，当且仅当能沿时间严格递增的操作从 $x$ 到达 $y$，允许长度为零的路径。`RowBound N m es` 要求每个最终行最多含 $m$ 个不同标签。集合只增不减，故这也约束了中间行。

尚待证明的 [UniformSet](RestrictedAddition/BridgeDefs.lean) 断言，对 $m>0$ 的此类历史，若每个无序对至多用一次，则

$$
E'\le U(N,m)=\sum_{i=0}^{N-1}\min(i,m-1).
$$

[Bridge.lean](RestrictedAddition/Bridge.lean) 和其导入模块已证明以下归约。加入 $m-1$ 个辅助点，先让每个原点 $i$ 接收前 $w_i-1$ 个辅助标签，再让每个辅助点接收前 $m-1$ 个原始标签，最后重放原历史。扩展后的历史仍满足无序对限制，每行的不同标签数至多为 $m$，且

$$
E'+G=U(n+m-1,m)+E.
$$

因此 `RA.positive_of_uniform : RA.UniformSet → RA.PositiveGreedy`。这里的箭头保留了待证的前提。这条归约只证明充分性，集合模型中的反例也需要另行核对是否来自原题的合法数值历史。

对 $m=3$，每点至多接收两次。若 $N\ge2$，由 [RowStep](RestrictedAddition/RowStep.lean) 和 [SmallRows](RestrictedAddition/SmallRows.lean) 的时序归纳可知，至少存在两个从未接收的点，或存在一个从未接收的点和一个只接收一次的点，或存在三个只接收一次的点。[RowCount](RestrictedAddition/RowCount.lean) 由此给出 $E'\le2N-3$。

[Obstruction.lean](RestrictedAddition/Obstruction.lean) 证明了任何击败贪心的历史经换标后必须同时满足 $m\ge4$、$n\ge m+2$、不存在逆拓扑序、缩放条件失败、投影误差为正，并且所构造的扩展历史违反上述集合计数不等式。这些只是当前 Lean 证明给出的必要条件。原研究存档中另有更强的手写结论和计算机枚举，未全部形式化。

## 为具体输入生成定理

下面这个例子可复制到工程根目录的 `Try.lean`，运行 `lake env lean Try.lean`。

```lean
import RestrictedAddition
open RA

example : Exact 8 8 (values [6,1,4,2,2,5,5,9]) 10 :=
  certified [6,1,4,2,2,5,5,9] 8 8 3 10 (by decide +kernel) (by decide +kernel)
```

`certified xs K r m L` 的参数依次为原输入、上限、排序后保留的前缀长度、该前缀内能放下的最大前缀长度、候选最优步数。通常取 $r=n$。若取 $r<n$，从下标 $r$ 起，每一项能与之配对的更早下标都必须已被贪心选中。对已排序的输入，这等价于 $c_i=i$ 或 $a_{c_i}+a_i>K$。

第一个 `decide +kernel` 核验 [Certificate.lean](RestrictedAddition/Certificate.lean) 的充分条件，第二个核验贪心步数。未通过检查表示这组参数未能给出证明，无法据此断言存在反例。此检查器面向小实例的内核计算，没有针对竞赛规模做性能优化。

[Examples.lean](RestrictedAddition/Examples.lean) 中的六组输入均证明了可达性和全局上界。

| 输入 | $K$ | 最优步数 |
|---|---:|---:|
| 1, 2, 3 | 10 | 3 |
| 2, 2, 2 | 5 | 2 |
| 6, 1, 4, 2, 2, 5, 5, 9 | 8 | 10 |
| 3, 1, 2, 1, 5, 1, 1, 4, 1 | 5 | 16 |
| 1, 2, 3, 4, 6, 10, 10, 12 | 11 | 10 |
| 1, 1, 1, 4, 10, 10, 10 | 13 | 15 |
