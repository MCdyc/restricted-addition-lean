# 受限加法与统一集合模型

从 [一般归约与证明导读](outputs/RestrictedAdditionLean/Reduction.md) 开始。已证明保留实际例外行的无溢出化、局部模型等价和四行有隐藏对时的超额限制。任意反例能否归约到四行零隐藏仍待解决，尚无真正反例。

[原问题的精确形式](outputs/RestrictedAdditionLean/RestrictedAddition/NumberedFour.lean) 与 [极值反例的条件](outputs/RestrictedAdditionLean/RestrictedAddition/ReductionJoint.lean) 给出了当前的证明入口。前一阶段见 [四行零隐藏](outputs/RestrictedAdditionLean/Four.md)。

## 验证 Lean 证明

工具链固定为 Lean 4.37.1。进入源码目录，按 [工程说明](outputs/RestrictedAdditionLean/README.md) 运行。首次构建需要进行大量内核计算，预计比增量构建耗时更长。主库、审计与补充证明共 501 个 Lean 文件。

~~~powershell
Set-Location outputs/RestrictedAdditionLean
lake build
lake env lean Audit.lean
lake env lean TwoMissing.lean
~~~

[构建与公理记录](outputs/RestrictedAdditionLean/verification-reduction.txt) 包含 861 项检查。[单独重放记录](outputs/RestrictedAdditionLean/replay-reduction.txt) 包含全部 56 个新增模块。本次未做全库 --fresh 重放。

## 计算材料

[八点取等例复核](work/gen-search/audit.py) 适用于 Python 3。它不违反上界。所有方向固定的合法重排都保持原标签集的结论由 Lean 证明。


[有限搜索说明](work/zerohunt/ten.md) 包含 n≤10 的检验范围、假设和局限。[局部布尔证书](work/forkhunt/checks-four.log) 可在 work/forkhunt 目录逐个用 Python 运行同目录的 15 个脚本复查，请保持断言开启。有限搜索及脚本均不作为 Lean 证明的前提。
