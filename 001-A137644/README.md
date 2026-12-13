# 001 · 格路数列 A137644 的两条递推

[回到 math 的故事](../README.md) · [中文研究札记 PDF](A137644.pdf) · [论文源文件](A137644.typ)

**结论。** 直接从 OEIS 的二项式和出发，证明 [R. J. Mathar 提出的具体四阶递推](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A137/A137644.seq#L13) 对所有整数 $n\ge4$ 成立。另证生成函数满足二阶微分方程，并且该递推在相容初值下等价于 2025 年 jOEIS 的三阶递推。

原数列为

$$
a_n=\sum_{k=0}^n\binom{n+k}{k}\binom{n+k}{n-k}.
$$

## 先验 Lean 证明

安装 [elan](https://github.com/leanprover/elan)，在本目录（含 `lean-toolchain`）运行：

```sh
lake build
lake env lean A137644.lean
lake env lean Fischer.lean
```

首次可能要下载指定工具链。使用 Lean 4.36.0 自带的 Std，无需 Mathlib、Python 或网络服务来检查证明。
这里保留了 [实际构建记录](verification.txt)。主要定理检查出的公理只有
`propext`、`Classical.choice` 和 `Quot.sound`，无自定义公理、占位证明或外部求解器。

| 文件 | 可直接查找的定理名 | 验证范围 |
| --- | --- | --- |
| [原证明](A137644.lean) | `certificate`、`prefix_identity` | 多项式证书和任意截断点的部分和恒等式 |
| [原证明](A137644.lean) | `mathar`、`ode` | 原始二项式和的四阶递推、生成函数每一阶的系数等式 |
| [对照证明](Fischer.lean) | `bridge`、`of_fischer`、`to_fischer`、`fischer` | 两个算子间的恒等式、相容初值下互推、原数列的三阶递推 |

[原证明](A137644.lean) 不依赖对照文件。它从帕斯卡法则定义二项式，先在整数中清去分母，再处理求和边界。[对照证明](Fischer.lean) 则导入原证明。格路双射和论文第 5.1 节的生成函数推导不在 Lean 证明范围内。

## 为什么已有程序不等于「只做过类似的题」

把 [2025 年源码](https://github.com/archmageirvine/joeis/blob/c755e55be77837a322de6409756cbfa4df734678/src/irvine/oeis/a137/A137644.java#L13-L15) 按[递推类说明](https://github.com/archmageirvine/joeis/blob/c755e55be77837a322de6409756cbfa4df734678/src/irvine/oeis/recur/HolonomicRecurrence.java#L25-L38)解读。记它的三阶递推左端为 $J_n$，Mathar 的四阶递推左端为 $M_n$。对任意整数序列，只要 $n\ge4$，都有

$$
9J_n+2J_{n-1}=(70n-113)M_n.
$$

所以旧规则足以推出新规则。反过来，代入本题前四个数得 $J_3=0$，结合新规则对下标作归纳，就能推出旧规则。原程序使用了这个三阶式，但列出的源文件没有从二项式和出发证明它。这里不主张首证，也不主张找到了最低阶递推。

## 其他可复核材料

下列脚本均不参与 Lean 编译。请在本目录运行。

- [audit.py](audit.py)：Python 3.9+，只需标准库。运行 `python audit.py`，检查多项式插值网格、格路动态规划、原始求和、递推和微分方程。另行下载 [OEIS 数据表](https://oeis.org/A137644/b137644.txt)，可运行 `python audit.py b137644.txt` 核对全部 501 项。
- [derive.py](derive.py)：运行 `python derive.py`，从四阶式反推五次望远镜证书。
- [prior.py](prior.py)：运行 `python prior.py`，将 2012 年的生成函数代入微分方程，并用整数多项式比较 2025 年和 2026 年的递推系数。后两个脚本使用 SymPy 1.14.0。见[算术记录](arithmetic.txt)。
- [A137644.typ](A137644.typ)：五页论文的可编辑源文件。用 Python 包 `typst` 0.14.2 排版（PDF 标注的引擎为 Typst 0.14.0），使用 Noto Serif CJK SC、Noto Sans CJK SC、DejaVu Sans Mono 及内置字体。安装字体后执行 `typst compile A137644.typ`。校验和见 [SHA256SUMS.txt](SHA256SUMS.txt)，按 LF 换行计算。

## 来源与署名

- [OEIS A137644](https://oeis.org/A137644)：Paul D. Hanna（2008），Olivier Gérard 的超几何表达（2009），Eric Werley 的格路解释（2011），[Vladimir Kruchinin 的生成函数（2012，修订 #12）](https://oeis.org/history?seq=A137644&start=30)，R. J. Mathar 的猜想（2026-12-11，[修订 #44/45](https://oeis.org/history?seq=A137644)）。
- [D. Zeilberger, The Method of Creative Telescoping (1991)](https://sites.math.rutgers.edu/~zeilberg/mamarimY/ct1991.pdf)；[I. M. Gessel, Lagrange Inversion (2016), Theorem 2.1.1](https://arxiv.org/abs/1609.05988)。
- Georg Fischer，[jOEIS 中 A137644 的递推实现](https://github.com/archmageirvine/joeis/blob/c755e55be77837a322de6409756cbfa4df734678/src/irvine/oeis/a137/A137644.java)，提交日期 2025-06-26。
- 2026-12-13：人类提出实验、追问前人成果和证据边界；AI 选题、推导、形式化、撰写与复核。本文未经过期刊同行评审。以上链接中未发现对该四阶式的更早直接证明，不能据此推断此前无人证明。
