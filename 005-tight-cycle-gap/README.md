# 摊到每人头上是零，那总账呢？

[英文论文 PDF](paper/AdditiveError.pdf) · [LaTeX](paper/AdditiveError.tex) · [Lean 上界](lean/BoundedGap.lean) · [Lean 下界与总定理](lean/PointerGap.lean) · [定理对照](lean/API.md) · [文献核查](PRIOR-ART.md)

[上一篇](../004-tight-cycles/)证明，检查一圈时，额外要付的代价**平均到每次检查**，会越来越接近零。

可班长听完，还是不知道该带多少钱。六十个人凑一块钱，人均接近零；六十万人凑七百块钱，人均也接近零。总账到底会不会越滚越大？

**这次证明，总账有上限，而且不会降到零。** 这里的“钱”是概率公式里多出来的指数。这个结论对每次查 3 个、4 个、5 个……任意固定个数都成立。

**复验通过：** 三份 Lean 源码已在新的空目录中独立重编，[28 份公理报告](lean/clean.log)全部通过检查。

## 这笔账怎么算？

把 $n$ 把椅子围成一圈。每把椅子独立、等概率地抽一个字母，抽完放回。检查员拿一张允许清单，每次看相邻的 $r$ 把椅子。一组内字母不能重复，顺序不重要。看完向前挪一把，直到转完一圈。

例如，六把椅子，每次看三把：

```text
123 → 234 → 345 → 456 → 561 → 612
```

抽字母时互不影响。第一组与第二组却共用了 2、3 两把椅子，所以**检查结果不一定独立**。

设单次通过率是 $p$，全圈通过率是 $t$。把检查误当成独立事件，会算出 $p^n$。有些清单上，实际的 $t$ 比它还小。

那就把指数往上调，直到对**所有**有限字母表、所有非空清单都能保证 $t\ge p^s$。够用的最小指数叫 $s$。方向别看反了：$p$ 小于 1，例如 $(1/2)^7$ 只有 $(1/2)^6$ 的一半。

这笔总账就是 $s-n$。

## 两篇论文差在哪里？

每次看三把，设总共 $n=3q$ 把。我们只讨论 $q\ge2$。

* [Hyunwoo Lee 猜想 6.1](https://arxiv.org/pdf/2509.08680v2#page=19)问：$s/q$ 是否趋近于 3？上一篇给出了肯定回答，额外指数至多按 $\sqrt q$ 的量级增长。
* 这一篇证明：存在一个**和圈长无关**的正数 $c$，使每个这样的圈都有

$$
c < s-3q \le 251.
$$

251 是保证够用的上限，不是实际账单，更不是说多检查 251 次。现在还不知道最好的两个常数，也不知道总账会不会趋向某个确定的数。

换成每次看 $r$ 把，只要固定整数 $r\ge3$、总数 $n=rq$、$q\ge2$，仍有

$$
c_r < s-n \le \max\{3^r,\ r+(10r+1)2^r\}.
$$

这叫**常数量级**，写作 $s-n=\Theta_r(1)$。两个界都允许随 $r$ 改变。下界说每个圈长都能找到足够刁钻的清单；不要求同一张清单适用于所有圈长。

## 怎么堵住两头？

**上限：两队人不必同时下班。** 把一组通过检查的字母看成一个起点。一队顺着圈走，另一队倒着走。每次换一个字母。某一格换起来特别自由，偏偏两队轮到这一格的时刻不同。现在允许两队各走各的步数，都选在换完这一格时停。证明里还设计了一个评分办法：如果绕路时选择太少，就必须换来更多能抵达的新地方。这些地方的增长可以抵掉绕路的成本，所以额外代价不会随圈长一直累加。

**下限：让意外少到一整圈大约只遇到几次。** 以每次查三个字母为例，给每对字母随机做一个标记：指向其中一个、指向另一个，或者留白。把这一对放进三个不同字母的组合时，留白就临时指向第三个字母。

平时，三个标记要指向同一个字母，再过一次三选一的抽签，才能上清单。偶尔改用另一条规则，三个标记必须全留白。两条规则对一个固定的三字母组合，入选率都恰好是 $1/27$。这份清单只生成一次，之后不再改。

把椅子按红、黄、蓝循环上色。相邻两组共用一对字母，这对字母的标记指向哪种颜色，两组看到的答案相同。即使留白，两组多出来的那把椅子也恰好同色。平常规则让颜色不变；偶尔那条规则让颜色前进一步。转完一圈，前进次数必须是 3 的倍数。把换规则的概率调到大约与圈长成反比，就能让这个限制带来一个不随圈长消失的损失。

这段直觉先假定整圈字母各不相同。论文最后把重复抽到字母的情况算回去，证明真的存在一张有限清单，而不只是抽签过程里的一个平均数。

## 站在谁的肩上？

[Conlon、J. Lee 和 Sidorenko（CLS）](https://arxiv.org/pdf/2307.04588v2#page=6)已经证明三元紧圈会有反例。他们数出的系数和论文备注 4.2 里的三元情形相同。上面的“共同指向一个字母”，三元时正是 [Kamčev、Letzter 和 Pokrovskiy（KLP）](https://arxiv.org/pdf/2209.08134v3#page=5) 的“樱桃”图案，更一般的版本可放到 [Sankar 的着色框架](https://arxiv.org/pdf/2411.01782v2#page=10)里。

我们把旧图案和偶尔出现的全留白规则混在一起，控制整圈走完还能回到起点的概率。关键是同一个正数能管住**所有圈长**。具体比较见[先例核查](PRIOR-ART.md)。

## 怎么复验？

从本目录运行。脚本会取同一仓库上一篇里未经改动的 `TightCycles.lean`，和这次的两个文件一起在新临时目录编译。用 Lean 4.36.0、Mathlib 4.36.0、Git、Python 3 和 GNU coreutils。已有对应版本的 Mathlib 时：

```bash
sha256sum -c SHA256SUMS
MATHLIB_ROOT="$HOME/mathlib4" bash lean/check.sh
```

如果只下载了本目录，可把环境变量 `TIGHT_SOURCE` 指向[这个固定版本的 TightCycles.lean](https://github.com/bilbillm/math/blob/d59fa9b37dadf3b29efb40270b7c66ab37b44b4b/004-tight-cycles/lean/TightCycles.lean)。脚本会核对三份源码各自的 SHA-256。

若还没有 Mathlib，在已安装 Elan 的环境中运行：

```bash
set -e
export MATHLIB_ROOT="$(mktemp -d)/mathlib4"
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4.git "$MATHLIB_ROOT"
(
  cd "$MATHLIB_ROOT"
  test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
  lake exe cache get Mathlib.Analysis.MeanInequalitiesPow Mathlib.Algebra.BigOperators.Fin \
    Mathlib.Data.Fin.Tuple.Basic Mathlib.Data.Fintype.Pi Mathlib.Tactic.Ring
)
bash lean/check.sh
```

[脚本](lean/check.sh)核对 Lean、Mathlib 和八个依赖的版本，从源码重编这三个项目文件，检查 28 份公理报告。Mathlib 用已有缓存。[净编日志](lean/clean.log)记录其中一次运行。总定理 `Tight.Ptr.sharp_additive` 和三元版 `Tight.Ptr.triple_sharp` 只使用标准公理 `propext`、`Classical.choice`、`Quot.sound`。没有用占位证明或自定义公理。论文可用 `cd paper && tectonic AdditiveError.tex` 重新排版，PDF 字节可能随构建环境改变。

**AI 使用说明：** 选题检索、论证、英文稿和 Lean 源码由 OpenAI 助手完成，另有 AI 辅助审查。这是一份供人复核的研究稿，尚未经过同行评审。Lean 检验的是写入源码的数学命题，不能确定学术优先权。本文只讨论指定的紧圈族。
