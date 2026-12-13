# 下界的纯代数证明

**对应 [GeneralMinima.lean](GeneralMinima.lean) 的下界路线。** 本文替换解析延拓、分支置换与分数幂展开。用普通有理函数在有限点的零极阶数以及有限维线性代数完成证明。它覆盖临界值相撞、临界点高重、零纤维有重根，以及额外单极点与别处临界值相撞。它是对[总稿](paper.pdf)定理 C 的另一条证明，不作优先权声明。

## 1　记号

令 $D(t)$ 为非常数复多项式，$D(0)=1$，并令

$$
x=R(t)=\frac{tD(t)}{1+t}=\frac{P(t)}{(1+t)^\epsilon}
$$

是既约表示，$\epsilon=0$ 或 $1$。设 $P(-1)\ne0$，并在 $\epsilon=0$ 时加上 $P'(-1)\ne0$。令 $d=\deg P$，$r$ 为 $P$ 的不同复根数。若 $d=1$，约分后仅有 $P=t,\ D=1+t$，下述论证仍适用；单独看，此时 $a_n=(-1)^n$，阶 1、次数 0。以下取 $d\ge2$。

设 $V=\mathbb C(t)$，$K=\mathbb C(x)$，以及

$$
\theta=\frac{R}{R'}\frac{d}{dt},\qquad
f=\frac{1}{(1+t)R'(t)},\qquad
a_n=[t^n](1+t)^n D(t)^{-n-1}.
$$

$[V:K]=d$：多项式 $P(T)-x(1+T)^\epsilon$ 关于 $x$ 一次，其两个系数在 $\mathbb C[T]$ 中互素，由高斯引理不可约。特别是对任一线性分式坐标 $s$，$1,s,\ldots,s^{d-1}$ 构成 $V$ 的一组 $K$ 基。

若存在最终成立、首尾非零的关系

$$
\sum_{j=0}^{\ell} p_j(n)a_{n+j}=0,\qquad p_j\in\mathbb C[n],
\qquad h=\max_j\deg p_j,
$$

则有

$$
Lf=\sum_{i=0}^{\ell}\sum_{k=0}^h c_{ik} x^i\theta^k f=G(x),
\qquad G\in\mathbb C[x]. \tag{1}
$$

这是 [RecurrenceODE.lean](RecurrenceODE.lean) 的核心换算：变换 $\Psi(F)_n=[t^n]F\delta u^n$ 中 $u=(1+t)/D,\ \delta=1-tu'/u$；$\Psi$ 单射，乘 $x$ 对应下标右移，$\theta$ 对应乘 $n$，$f$ 对应 $a_n$。因此先对 $x^{\ell-j}f$ 作用 $p_j(\theta-\ell)$，再求和，得到的数列只剩有限个非零项。因 $\theta x^i=x^i(\theta+i)$ 是算子恒等式，将其重排即得 (1)，其中

$$
\sum_k c_{\ell-j,k} z^k=p_j(z-j).
$$

故最高阶 $h$ 的一行不全为零；没有不同 $j$ 之间抵消该行的可能。形式幂级数中的有理函数相等也意味着有理函数恒等，因为它们在零点正规，可直接清分母并逐系数比较。

## 2　一个能单独辨认出来的分支

设

$$
U=\operatorname{span}_{K}\{1,f,\theta f,\theta^2 f,\ldots\}\subseteq V.
$$

因 $\theta(K)\subseteq K$，$U$ 对 $\theta$ 稳定。我们证明 $U=V$。思路是在一个选定的纤维内找出唯一一个位置，让 $U$ 中某个元素只在那里保留非零值。

选取如下坐标和元素：

| 情形 | 坐标 $s$ | 新基参数 $W$ | $\Phi\in U$ |
| :-- | :-- | :-- | :-- |
| $\epsilon=1$ | $1/t$ | $1/x$ | $xf-1/(d-1)$ |
| $\epsilon=0$ | $t$ | $x-b_0$，其中 $b_0=P(-1)$ | $(x-b_0)f$ |

两种情形中 $K=\mathbb C(W)$，$W=0$ 的纤维全部在 $s$ 的有限点上，总重数 $d$。其中 $\alpha=-1$ 是单根，$\Phi$ 在全纤维正规，且只在 $\alpha$ 处非零。核对如下：

- 未约分时 $W=s^{d-1}(1+s)/(s^dP(1/s))$。分母在 $s=0,-1$ 皆非零。$R$ 在 $t=-1$ 有单极点，故 $xf=R/((1+t)R')$ 的极限为 $-1$；在 $t=\infty$ 它的极限为 $1/(d-1)$。
- 约分时 $\Phi=(P-b_0)/((1+t)P')$。在 $t=-1$ 它的极限为 1；另一根若有重数 $e$，$P'$ 恰好消去 $e-1$ 重，故仍留有一个零点。

令 $T=W(dW/ds)^{-1}d/ds$。未约分时 $T=-\theta$，约分时 $T=(1-b_0/x)\theta$，所以 $T$ 也保持 $U$。

若 $\beta$ 是这条纤维上的一个重数为 $e$ 的点，取 $z=s-\beta$。局部 $W=z^e v(z)$，$v(0)\ne0$，于是

$$
\frac{W}{dW/ds}=\frac ze+O(z^2).
$$

当 $g$ 在 $\beta$ 至少消失 $j\ge1$ 阶时，$(T-j/e)g$ 至少消失 $j+1$ 阶。该算子不会降低同纤维其他点的消失阶；在 $\alpha$ 处它只把正规函数的取值乘以非零数 $-j/e$。故逐个处理 $\beta\ne\alpha$，可以在 $U$ 内得到一个函数 $\Phi_*$，在 $\alpha$ 非零，在其他各点消失至任意预先指定的有限阶。

## 3　为什么这就足以张满整个空间

令 $\lambda:V\to K$ 取基 $1,s,\ldots,s^{d-1}$ 中的最后一个坐标。假设 $U\ne V$。在 $U$ 的一组基 $u_i$ 上，方程

$$
\lambda(wu_i)=0
$$

是关于 $w\in V$ 的少于 $d$ 条齐次线性约束，故存在 $w\ne0$ 满足 $\lambda(wU)=0$。用合适的 $W$ 的整数次幂乘 $w$，可使 $w$ 在 $\alpha$ 正规非零，因为 $\alpha$ 在此纤维为单根，并且这不改变 $\lambda(wU)=0$。

按第 2 节选 $\Phi_*$，让 $g=w\Phi_*$ 在每个 $\beta\ne\alpha$ 至少消失 $e_\beta$ 阶。$g$ 在 $\alpha$ 非零。另一边，由 $\lambda(g)=0$，可清分母写成

$$
q(W)g=\sum_{j=0}^{d-2} p_j(W)s^j,
\quad q,p_j\in\mathbb C[W],\quad q\ne0,
$$

且这些多项式不都被 $W$ 整除。右侧减去 $B(s)=\sum_j p_j(0)s^j$ 后是 $W$ 的倍数，在每个 $\beta$ 至少消失 $e_\beta$ 阶。因此 $B(s)$ 在 $\beta\ne\alpha$ 也至少有这些重数的零点。它的次数不超过 $d-2$，零点重数之和却至少为 $d-1$，故它恒为零。于是全部 $p_j(0)=0$，所以 $q(0)\ne0$。将 $s=\alpha$ 代入上式，左边不为零，右边为零，矛盾。由此 $U=V$。

(1) 将 $\theta^h f$ 表成 $1,f,\ldots,\theta^{h-1}f$ 的 $K$ 线性组合。不断作用 $\theta$，所有更高次迭代仍在同一空间内。因此

$$
d=\dim_K U\le h+1,\qquad h\ge d-1. \tag{2}
$$

## 4　回看跨度限制了独立的微分序列数

在 $V/\mathbb C[x]$ 中，以不定元 $z$ 作用为 $\theta$，把这个商空间看成 $\mathbb C[z]$ 模。用 $[g]$ 记 $g$ 的像。称 $g$ 可表示，如果存在非零多项式 $p(z)$ 和 $\ell$ 个多项式 $c_i(z)$ 使

$$
p(\theta)[g]=\sum_{i=0}^{\ell-1}c_i(\theta)[x^i f].
$$

等式 (1) 的最高 $x$ 次项系数非零，故 $x^\ell f$ 可表示。又 $x p(\theta)=p(\theta-1)x$，所以可表示的元素对乘 $x$ 封闭，也对加减和 $\theta$ 封闭。特别地，$f$ 可表示，$\ell=0$ 时直接利用 (1) 即可。因 $U=V$，对任意有限多个 $v\in V$，存在同一个非零多项式 $B(x)$，使每个 $B(x)v$ 都可表示：清除各自在 $U$ 中的展开式对 $x$ 的分母即可。

如果一组可表示的元素 $g_j$ 在商中对 $\mathbb C[z]$ 线性无关，个数至多 $\ell$。事实上，它们的右端系数向量 $c_{ji}$ 必须线性无关：任何依赖关系都会给出 $\sum_j a_j(\theta)p_j(\theta)[g_j]=0$，从而 $a_jp_j=0$，即所有 $a_j=0$。见 [RFWidth.lean](RFWidth.lean)。

现在取全部有限点 $\gamma$，要求 $R(\gamma)$ 有限非零且 $R'(\gamma)=0$。令 $e_\gamma$ 为 $R-R(\gamma)$ 的零阶。在每个点取 $e_\gamma-1$ 个元素

$$
v_{\gamma,j}=(t-\gamma)^{-j},\quad 1\le j< e_\gamma,\qquad g_{\gamma,j}=B(x)v_{\gamma,j}.
$$

记 $b_\gamma$ 为 $B$ 在 $R(\gamma)$ 的零阶。局部 $\theta$ 是一个单位乘 $(t-\gamma)^{1-e_\gamma}\partial_t$。它最多使阶数下降 $e_\gamma$，原阶数非零时下降恰为 $e_\gamma$。故对每个非负整数 $k$，

$$
\operatorname{ord}_\gamma(\theta^k g_{\gamma,j})=e_\gamma(b_\gamma-k)-j,\qquad
\operatorname{ord}_\gamma(\theta^k g_{\eta,j})\ge e_\gamma(b_\gamma-k)\quad(\eta\ne\gamma).
$$

第一式的右端永不为零。若有非平凡多项式关系，将其整体再作用足够高次的 $\theta$，使首项为极点。取关系中出现的最高导数阶 $k$，在该层选取某个出现的 $\gamma$，再选这个点上出现的最大 $j$。在该点，所选项的极阶严格超过同层其余项，也超过所有较低层项，因为 $j<e_\gamma$。因此它不可能抵消，右侧却是关于 $x$ 的多项式，在此正规，矛盾。不需要假定临界点的像彼此不同。

若 $\epsilon=0$，再加入 $f$。由于 $P(-1)P'(-1)\ne0$，它在 $-1$ 有单极点，$\theta$ 在此为单位乘导数，故 $\theta^k f$ 有 $k+1$ 阶极点。所有其他序列在此正规，先在 $-1$ 消去这一列，再用上一段。由此

$$
\ell\ \ge\ \sum_\gamma(e_\gamma-1)+(1-\epsilon). \tag{3}
$$

[RFLocal.lean](RFLocal.lean)、[RFStep.lean](RFStep.lean) 建立局部阶数工具，[RFCount.lean](RFCount.lean)、[RFWitness.lean](RFWitness.lean) 实现上述独立性论证。

## 5　最后计数

若 $\epsilon=1$，$R'$ 的分子 $(1+t)P'-P$ 次数为 $d$，在 $-1$ 不为零。若 $\epsilon=0$，$R'=P'$ 次数为 $d-1$。映到零的临界点贡献总重数 $d-r$，因为 $P$ 恰有 $r$ 个不同根。删去这部分，(3) 得 $\ell\ge r$。结合 (2)，下界为 $\ell\ge r$ 与 $h\ge d-1$。参见 [GeneralLower.lean](GeneralLower.lean)。两个上界的证书分别见 [GeneralTransport.lean](GeneralTransport.lean) 和 [Degree.lean](Degree.lean)。
