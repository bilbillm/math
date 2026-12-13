# 最少要记住几个数？

[九页研究手稿 PDF](paper.pdf) · [网页阅读](paper.md) · [排版源稿](paper.typ) · [原数列的代数证明](proof.md) · [一般下界的代数证明](lower-argument.md)

上一次，我们验证了两套递推都能算出 [A137644](https://oeis.org/A137644)。这一次问：能不能把两套公式各自最便宜的那一半留下？

| 已知方案 | 要回看几格 | 系数最高几次 |
|:--|--:|--:|
| [Fischer 的 jOEIS 程序，2025](https://github.com/archmageirvine/joeis/blob/c755e55be77837a322de6409756cbfa4df734678/src/irvine/oeis/a137/A137644.java#L13-L15) | 3 | 3 |
| [Mathar 给出的递推](../001-A137644/README.md) | 4 | 2 |
| 如果能两头都省 | 3 | 2 |

**第三行不可能。** 这不是说“没搜出来”，而是证明了任何符合下面规则的公式都做不到。前两行刚好构成全部最优取舍。

## 我们在比什么

允许从任意大的下标起，恒有

$$
\sum_{i=0}^r p_i(n) a_{n+i}=0,
\qquad p_i\in\mathbb C[n],\quad p_0p_r\ne 0,\quad\deg p_i\le h.
$$

“阶”或“回看几格”是首尾下标差 $r$，中间允许空格；“次数”指各系数多项式最高到几次。首尾要求多项式不恒为零，不要求它在每个整数点都非零。这里比较的是同一类线性递推，不是所有程序的空间或时间复杂度。定义见 [Width.lean](Width.lean) 的 `HasRelation`。

手稿研究的数列是

$$
a_n=[t^n]\frac{(1+t)^n}{D(t)^{n+1}}.
$$

其中长跳模型取 $D(t)=1-t-qt^m$。正整数 $q$ 可以当作长跳的颜色数；证明允许任意正实权重。形式化对象从系数定义开始，见 [Family.lean](Family.lean)。

## 从哪一条 Lean 定理读起

| 结论 | Lean 入口 |
|:--|:--|
| **B**：原数列有预算不超过 $(r,h)$ 的公式，当且仅当 $(r\ge3,\ h\ge3)$ 或 $(r\ge4,\ h\ge2)$。 | [`A137644Minimal.pareto`](Optimal.lean) |
| $m=2,q=1$ 的系数定义逐项等于原来的二项式和，同样的取舍成立。 | [`LongJump.at_pascal` 与 `weighted_pareto`](PascalBridge.lean) |
| **A**：整数 $m\ge2$、实数 $q>0$。最小阶通常是 $m+1$，只有 $m$ 为偶数且 $q=2$ 时是 $m$。不限阶的最小次数比上述最小阶少 1。 | [`LongJump.exact_minima`](RFClass.lean) |
| 零权重：最小阶 2，最小次数 1。 | [`LongJump.delannoy_minima`](Delannoy.lean) |
| **C**：一般多项式情形，最小阶为 $P$ 的不同复根个数，最小次数为 $\deg P-1$。 | [`LongJump.general_minima`](GeneralMinima.lean) |

C 的条件：$D$ 为非常数复多项式，$D(0)=1$。写 $tD(t)/(1+t)=P(t)/(1+t)^e$，其中 $e\in\{0,1\}$，$P(-1)\ne0$。若 $e=0$，另需 $P'(-1)\ne0$。

**A、C 的两个最小值是分别达到的**，不保证同一条公式同时达到。B 正好解释了这个区别。

## 本地复编

装好 [elan](https://github.com/leanprover/elan) 和 Git，在本目录执行。提交的配置固定了 Lean 4.36.0 和 [Mathlib 的具体版本](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。无需运行 `lake update`。

```bash
sha256sum -c SHA256SUMS
lake exe cache get
lake build
lake env lean Optimal.lean
lake env lean PascalBridge.lean
lake env lean RFClass.lean
lake env lean Delannoy.lean
lake env lean GeneralMinima.lean
```

第一行核对 43 个 Lean 源文件与三份构建配置。macOS 可改用 `shasum -a 256 -c SHA256SUMS`。第三行构建全部模块；末五行单独重现核心命题的 `#print axioms` 输出。可以与 [构建记录](build.log) 对照：主要定理只依赖标准公理 `propext`、`Classical.choice`、`Quot.sound`，未引入额外公理。

手稿用解析延拓说明下界，Lean 用另一条纯代数证明得到同样的界。见[下界证明导读](lower-argument.md)。格路诠释、解析论证本身和附带讨论没有逐条翻译成 Lean。另一个 AI 从源文件复编并复核了定理范围。这是 AI 推导、撰稿并形式化的一次数学实验，没有经过期刊同行评审，也不主张文献首创。

## 其他材料

- [checks.py](checks.py) 在 Python 3.10+ 和 SymPy 1.14.0 上运行：`python -m pip install sympy==1.14.0`，然后 `python checks.py`。结果见 [checks.txt](checks.txt)。这是有限样本核算，不是一般证明。
- [paper.typ](paper.typ) 使用 Typst 排版，运行 `typst compile paper.typ paper.pdf`。字体为 Noto Serif CJK SC、Noto Sans CJK SC、Libertinus Serif、DejaVu Sans 和 New Computer Modern Math。
- [001 原始项目](../001-A137644/) 保留了早先的递推验证和文献核对，本目录可独立构建。
