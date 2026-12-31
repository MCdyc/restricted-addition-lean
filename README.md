# 受限加法与统一集合模型

本项目用 Lean 4 研究受限加法中贪心策略的最优性。一般猜想仍未解决，尚未找到严格反例。

**[最新证明导读](outputs/RestrictedAdditionLean/Cuts.md)** 包括联合割不等式、四行反例的连通性与输入数下界，以及有条件的五行到四行归约。降行所得的局部反例仍需转化为实际反例。

| 内容 | 文件 |
|---|---|
| 五行到四行的充分条件 | [FiveToFour.lean](outputs/RestrictedAdditionLean/RestrictedAddition/FiveToFour.lean) |
| 最新的等价归约与待证命题 | [TightReduction.lean](outputs/RestrictedAdditionLean/RestrictedAddition/TightReduction.lean) |
| 四行反例的结构 | [RefinedFour.lean](outputs/RestrictedAdditionLean/RestrictedAddition/RefinedFour.lean) |
| 一般模型和局部模型的关系 | [一般归约](outputs/RestrictedAdditionLean/Reduction.md) |
| 更早阶段和完整定理索引 | [工程说明](outputs/RestrictedAdditionLean/README.md) |

## 验证 Lean 证明

工具链固定为 Lean 4.37.1。主库、审计与补充证明共 525 个 Lean 文件。首次构建包含大量内核计算。

~~~powershell
Set-Location outputs/RestrictedAdditionLean
lake build
lake env lean Audit.lean
lake env lean -o .lake/build/lib/lean/TwoMissing.olean TwoMissing.lean
~~~

[构建与公理记录](outputs/RestrictedAdditionLean/verification-cuts.txt) 包含 1,001 项检查。[重放记录](outputs/RestrictedAdditionLean/replay-cuts.txt) 覆盖本阶段的全部 24 个新增模块。

## 计算材料

[八点取等例复核](work/gen-search/audit.py) 适用于 Python 3。这个例子满足上界。[有限搜索说明](work/zerohunt/ten.md) 给出了此前检验的范围与局限。Python 脚本不参与 Lean 证明。
