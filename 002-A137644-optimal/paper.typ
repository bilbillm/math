#set document(title: "最少要记住几个数？从 A137644 到长跳格路的最短递推", author:"AI 研究手稿 · 未同行评审")
#let ink = rgb("#162e3f")
#let teal = rgb("#00655d")
#let muted = rgb("#465f73")
#let pale = rgb("#c4d5d5")
#let sans = ("Noto Sans CJK SC","DejaVu Sans")
#let minor(body) = text(font:sans,size:8.3pt,fill:muted,body)
#let horizontalrule = line(length:100%,stroke:0.55pt+pale)
#set page(paper:"a4", margin:(x:21mm,top:21mm,bottom:21mm),
  header: [
    #minor[组合数学 #h(5pt) / #h(5pt) 格路与最短递推] #h(1fr) #minor[OEIS #h(3pt) A137644]
    #v(4pt)
    #horizontalrule
  ],
  footer: context [
    #horizontalrule
    #v(1pt)
    #minor[2026 年 12 月 14 日 #h(5pt) · #h(5pt) 研究手稿 · 未同行评审]
    #h(1fr) #minor[#counter(page).display("01") #h(2pt) / #h(2pt) #counter(page).final().at(0)]
  ])
#set text(font: ("Libertinus Serif","Noto Serif CJK SC"), fill:ink, size:11.0pt, lang:"zh")
#set par(leading:0.78em, justify:true, spacing:0.86em)
#set block(spacing:0.86em)
#show math.equation: set text(font:"New Computer Modern Math",size:11.55pt)
#show math.equation.where(block:true): set block(above:0.92em,below:0.92em)
#show link: set text(fill:teal)
#show strong: set text(fill:teal)
#show heading: set text(font:sans,weight:"bold")
#show heading.where(level:1): set text(size:24pt)
#show heading.where(level:2): set text(size:15pt,fill:teal)
#show heading.where(level:3): set text(size:12.4pt)
#show raw.where(block:true): it => block(width:100%,fill:rgb("#edf5f2"),inset:8pt)[#it]
#show table: set text(size:10.3pt)
#set table(stroke:none,fill:(_,y) => if y == 0 {rgb("#d4eae3")} else if calc.odd(y) {rgb("#f0f5f4")} else {white})


#set text(size:10.4pt)
#set par(leading:0.70em)
= 最少要记住几个数？
#text(size:14pt,font:sans,fill:teal)[从 A137644 的两条递推，到一整族带长跳格路的精确下界]
#linebreak()#minor[研究手稿　·　2026 年 12 月 14 日　·　含 Lean 证明]

原题有两套递推。一套回头看三项，算式里有三次方；另一套回头看四项，算式里只到二次方。究竟哪套更好？

#strong[两套都已经碰到了各自的极限。] 对原数列，如果只允许回看三项，算式就不能降到二次；如果要求算式至多二次，就必须至少回看四项。即使允许算式里出现第一百次方，也不能只回看两项。这里的“算式”仅指下文定义的线性递推，不在讨论所有可能的算法或程序内存。

把“一次向上跳两格”改成“跳 $m$ 格”，再允许每次长跳有不同颜色，就有了一个更大的问题。#strong[最少通常要回看 $m + 1$ 项，唯一的例外是跳偶数格而且长跳正好有两种颜色。这时少记一项就够了。] 例如跳四格，一种颜色要记五项，两种只要四项，三种又得记五项。

这份手稿先说明怎样算、再说明为什么任何更短的公式都不可能。为便于复核，文末列有适用范围、前人成果、实测例和形式化范围。

#horizontalrule

== 1. 对象与结论
从 $(0 , 0)$ 走到 $(n , n)$。允许的步子是 $(1 , 0) , (1 , 1) , (0 , 1) , (0 , m)$，$m gt.eq 2$ 为整数。前三种权重为 1，最后一种权重为实数 $q > 0$。每条路径若长跳了 $k$ 次，贡献 $q^k$；把所有路径的贡献相加，得到 $a_n$。当 $q$ 为正整数，这正是每次长跳各自有 $q$ 种颜色的路径数。

记 $D (t) = 1 - t - q t^m$。用 $u$ 记横向位移，$t$ 记纵向位移，路径的二元生成函数为

$ frac(1, 1 - u - u t - t - q t^m) = frac(1, D (t) - u (1 + t)) . $

先取 $u^n$ 再取 $t^n$，得到

$ a_n = [t^n] frac((1 + t)^n, D (t)^(n + 1)) . quad upright("(1)") $

对任何复数列，考察所有对充分大整数 $n$ 成立且并非全零的关系

$ sum_(j = 0)^ell p_j (n) a_(n + j) = 0 , #h(2em) p_j in bb(C) [n] , #h(2em) p_0 p_ell equiv.not 0 . quad upright("(2)") $

称 $ell$ 为#strong[阶];，指最大和最小下标之差；称 $h = max_j deg p_j$ 为#strong[次数];。允许中间有零系数。允许关于 $n$ 的有理函数也不会降低最小阶，因为可以清分母。这里不要求每个小 $n$ 都能直接反解，也不允许系数按奇偶任意变换。

#strong[定理 A（长跳分类）。] 对以上所有 $m , q$，分别优化两项指标，有

$ ell_("min") = cases(delim: "{", m & m " 为偶数且 " q = 2, m + 1 & quad "其他情况" ) #h(2em) h_("min") = ell_("min") - 1 . quad upright("(3)") $

两项最小值不保证能由同一个公式同时达到。若另允许 $q = 0$，长跳消失，成为普通中心 Delannoy 数，结论为 $(ell_("min") , h_("min")) = (2 , 1)$。

#strong[定理 B（原数列的取舍）。] 当 $(m , q) = (2 , 1)$，得到 #link("https://oeis.org/A137644")[OEIS A137644];，开头是 $1 , 3 , 16 , 95 , 591 , 3780 , dots.h$。所有可行的“阶、次数”组合中，不能同时保持一项不增而改进另一项的只有

$ (3 , 3) #h(2em) "与" #h(2em) (4 , 2) . $

分别由 2025 年 Georg Fischer 的 jOEIS 算式和 2026 年 R. J. Mathar 在 OEIS 提出的算式达到。新问题在于这两条公式的#strong[最优性];，不在于发明这两条公式。

#pagebreak()
#set text(size:11pt)
#set par(leading:0.78em)
== 2. 更一般的定理与生成函数
暂把 \(1) 中的 $D$ 换为任意非常数复多项式，满足 $D (0) = 1$。约去公因子，写

$ R (t) = frac(t D (t), 1 + t) = frac(P (t), (1 + t)^epsilon) , #h(2em) epsilon in { 0 , 1 } . $

约定 $epsilon = 0$ 时整个分母已经约去；$epsilon = 1$ 时 $P (- 1) eq.not 0$。令

$ d = deg P , quad S = "rad" (P) , quad r = deg S . $

$S$ 是以 $P$ 的不同复根为根的首一无重根多项式。$P (0) = 0$，$P' (0) = 1$。有理映射 $R$ 的次数就是 $d$。

#strong[定理 C。] 若 $epsilon = 1$，或者 $epsilon = 0$ 且 $P (- 1) P' (- 1) eq.not 0$，则 \(1) 的最小阶为 $r$，不限阶时的最小次数为 $d - 1$。

例如 $D (t) = (1 - 5 t) (1 + 2 t)^2 = 1 - t - 16 t^2 - 20 t^3$，此时 $P$ 有四次，却只有三个不同的根，最小阶是 3。若在约分情形删掉条件，结论可能失效：$P = t (t + 2) \/ 2$ 对应 $D = (1 + t) (t + 2) \/ 2$。这时 $R = ((1 + t)^2 - 1) \/ 2$，$P' (- 1) = 0$，$P$ 的两根不同，但由式 \(4) 得 $A (x) = 1 \/ (1 + 2 x)$，只需一阶。

设 $T$ 是 $R$ 在 0 附近的逆，$T (0) = 0$，记 $A (x) = sum_(n gt.eq 0) a_n x^n$。式 \(1) 等价于

$ a_n = "Res"_(t = 0) frac(R (t)^(- n - 1), 1 + t) thin d t , #h(2em) A (x) = frac(T' (x), 1 + T (x)) . quad upright("(4)") $

第一式是取 Laurent 级数中 $t^(- 1)$ 的系数；作局部可逆换元 $x = R (t)$，即得第二式。这也是 Barry 的 Riordan 中心系数公式 \[4\] 的一个特例。以下证明仅用留数、局部逆函数、多项式线性代数和有理映射的解析延拓。

== 3. 如何构造一个至多 $r$ 阶的公式
这步不需要猜前若干项。暂把 $n$ 看成符号，在线性方程的系数域 $bb(C) (n)$ 中工作。记 $H = (1 + t)^epsilon$。求 $p_0 , dots.h , p_r$ 和多项式 $F (t)$，令 $deg F lt.eq r (d - 1)$，使

$ sum_(j = 0)^r p_j H^j P^(r - j) & = (1 + t) S F'\
 & quad + ((1 + t) S' - (n + r + 1) (1 + t) frac(S P', P) + epsilon (n + 1) S) F . quad upright("(5)") $

每个 $P$ 的根在 $S P'$ 中的重数都不少于它在 $P$ 中的重数，所以右侧确为多项式。两侧次数至多 $r d$。比较系数，至多有 $r d + 1$ 个齐次线性方程，却有 $(r + 1) + (r (d - 1) + 1) = r d + 2$ 个未知数，故有非零解。

不能出现 $F eq.not 0$ 而所有 $p_j$ 都为零的情况。若 $F$ 在 0 处首项是 $c t^k$，$S$ 首项是 $s t$，$c s eq.not 0$，由 $P = t + O (t^2)$，式 \(5) 右端的 $t^k$ 系数为 $c s (k - n - r)$，在 $bb(C) (n)$ 中非零。

清去一切关于 $n$ 的分母。对每个整数 $n gt.eq 0$，式 \(5) 同乘 $R^(- n - 1) \/ ((1 + t) P^r)$ 后，恰好是

$ sum_(j = 0)^r p_j (n) frac(R^(- n - j - 1), 1 + t) = frac(d, d t) (R^(- n - 1) frac(F S, P^r)) . quad upright("(6)") $

全导数的留数为零。由 \(4)，所得递推阶至多为 $r$。直接清分母得到的式子对每个 $n gt.eq 0$ 成立；以后若再除去 $p_j$ 的公共因子，在该因子的零点应另验。若 $D$ 的系数属于特征零子域 $K subset.eq bb(C)$，以上计算可全在 $K (n)$ 中完成。

#pagebreak()
== 4. 为什么不可能更短
只数不同的奇点不够。几处临界点可能映到同一数值，一处临界点也可能具有更高重数。以下分别计算每个值要占去多少重数。

=== 4.1 把递推变成微分方程
若有更短的公式，必须满足下面的局部限制。给定 \(2)，设 $theta = x thin d \/ d x$。取系数可知

$ L A = G (x) , #h(2em) L = sum_(j = 0)^ell x^(ell - j) p_j (theta - j) , quad G in bb(C) [x] . quad upright("(7)") $

这是因为左端 $x^(n + ell)$ 的系数最终全为零。$L$ 的微分阶恰为 $h$，最高导数的系数是 $x^h B (x)$，其中

$ B (x) = sum_(j = 0)^ell [n^h] p_j (n) thin x^(ell - j) eq.not 0 , #h(2em) deg B lt.eq ell . quad upright("(8)") $

收集 $G$ 中出现的各项次数 $k$，把 \(7) 左乘所有对应的因子 $theta - k$，得齐次微分方程。最高导数系数只多出 $x$ 的幂，不改变任何有限非零点的零点重数。记这个齐次算子为 $tilde(L)$；$G = 0$ 时无需改动。

=== 4.2 有多少个独立分支
在避开分歧值和极点的普通点附近，取 $R (t) = x$ 的全部 $d$ 个局部逆 $t_i$。记

$ A_i (x) = frac(t_i' (x), 1 + t_i (x)) . $

可通过路径从 \(4) 的初始分支解析延拓到每一个 $A_i$。理由是从源黎曼球面去掉有限个例外纤维后仍路径连通，把连接两个逆像的路径用 $R$ 映回 $x$ 平面即可。必要时可把 $B$ 的零点和 0 也去掉，起点取足够靠近 0 的普通点。于是所有 $A_i$ 都满足同一个 \(7)，沿闭路延拓只会置换它们。以下线性关系均指#strong[复常数];线性关系。

#strong[未约分，$epsilon = 1$。] 韦达定理在 $t = - 1$ 处给出 $product_i (1 + t_i)$ 为非零常数，所以 $sum_i A_i = 0$。这是唯一的关系，差一个常数倍：

- 因为 $R$ 在无穷远有 $d - 1$ 阶极点，在 $- 1$ 有一个单极点，绕无穷远一周的置换是一个长度 $d - 1$ 的圈和一个不动点。
- 整个置换群传递。用共轭把这一不动点换到任意 $i$，可知固定 $i$ 的子群在其余下标上传递。$d = 2$ 时其余下标只有一个，结论同样成立。
- 若 $sum c_i A_i = 0$，对固定 $i$ 的子群取平均，用 $sum A_i = 0$ 得 $(c_i - sum_(j eq.not i) c_j \/ (d - 1)) A_i = 0$。各 $A_i$ 都不是恒零，故所有 $c_i$ 相等。

#strong[已约分，$epsilon = 0$。] 记 $b_0 = P (- 1) eq.not 0$。由于 $P' (- 1) eq.not 0$，只有一支通过 $t = - 1$，该支 $A_i$ 在 $b_0$ 有留数 1 的单极点。其余支哪怕在此处分歧，也只有高于 $- 1$ 次的局部幂，不能抵消该极点。因此线性关系中这一支的系数为零。再用传递性，所有系数都为零。韦达定理同时给出

$ sum_i A_i (x) = frac(1, x - b_0) . quad upright("(9)") $

两种情况下，所有差 $A_i - A_j$ 张成的函数空间维数都恰为 $d - 1$。

#pagebreak()
=== 4.3 一个临界值能强制多少重零点
固定有限非零值 $b$，其上方各点的局部映射次数记作 $e_1 , dots.h , e_s$，和为 $d$。令 $sigma_b$ 为绕 $b$ 一周的局部置换。它有 $s$ 个圈，每个圈长为相应的 $e_j$：在 $t_0$ 附近可写成 $R (t) - b = (t - t_0)^(e_j) u (t)$ 且 $u (t_0) eq.not 0$，取 $u$ 的局部 $e_j$ 次根即得到标准的幂映射。

在 $d$ 维置换空间里，$sigma_b - I$ 的秩为 $d - s$。它的像由系数和为零的向量组成，与全 1 向量张成的直线交集为零。由 4.2 节，即使转到 $A_i$ 张成的空间，这个秩也不变。于是有

$ rho_b := dim "span" { sigma_b A_i - A_i } = sum_(j = 1)^s (e_j - 1) . quad upright("(10)") $

这些差都是 $tilde(L)$ 的解。它们在局部的分数次幂展开中#strong[没有任何整数次幂];，因为绕一圈后整数次幂不变，作差时全被消去。若 $epsilon = 0$ 且 $b = b_0$，还可加入 \(9) 的单极点解，维数额外加 1。该单极点与所有差都线性无关。

下面证明 $"ord"_b B$ 不小于这个总维数。写 $z = x - b$，把 $tilde(L)$ 写成 $sum_(i = 0)^k c_i (z) diff_z^i$，忽略恒零系数，令

$ v_i = "ord"_0 c_i , #h(2em) kappa = v_k = "ord"_b B , #h(2em) mu = max_i (i - v_i) gt.eq k - kappa . $

记 $c_i^(\*)$ 为 $c_i$ 的首个非零系数，定义

$ I (w) = sum_(i - v_i = mu) c_i^(\*) thin w (w - 1) dots.h.c (w - i + 1) . $

$i = 0$ 时乘积为 1。因和式各项次数不同，$I$ 非零，次数至多 $k$。它被 $w (w - 1) dots.h.c (w - max (mu , 0) + 1)$ 整除，因而#strong[不属于非负整数];的不同根至多为 $k - max (mu , 0) lt.eq kappa$ 个。

若非零解的首项为 $a z^lambda$，$lambda$ 非整数或是负整数，把它代入方程，比较最低候选次 $z^(lambda - mu)$，得到 $a I (lambda) = 0$。上面构造的所有差及可能加入的单极点，其非零线性组合的首项指数都在此范围。取各分数幂分母的公倍数 $M$，它们都是 $z^(1 \/ M)$ 的局部 Laurent 级数；在这个有限维空间按首个非零系数消元，可选出一组基使首项指数两两不同。具体地，先选当前空间中能出现的最小指数，再限制到该项系数为零的余维一子空间，重复即可。

每个基向量因此需要 $I$ 的一个不同根。这证明

$ "ord"_b B med gt.eq med rho_b + cases(delim: "{", 1 & quad epsilon = 0 " 且 " b = b_0, 0 & quad "其他" .) quad upright("(11)") $

这正是不能只按“不同临界值个数”计数的地方。几个临界点落到同一位置、不同分支的首项彼此抵消，乃至临界值恰与 $b_0$ 相同，都已包含在 \(11) 中。

#pagebreak()
=== 4.4 合计并得到精确阶
- $epsilon = 1$ 时，$R'$ 的分子 $(1 + t) P' - P$ 次数恰为 $d$，且在 $t = - 1$ 非零。故有限临界点按重数计共 $d$ 个。
- $epsilon = 0$ 时，$R' = P'$，有限临界点按重数计共 $d - 1$ 个。

每个有限临界点的重数等于其局部次数减一。两种情况中，映到 0 的临界点重数之和都是 $d - r$，因为 $P$ 恰有 $r$ 个不同的根。对全部有限非零值求和，结合 \(8)、\(11)，得到

$ ell gt.eq deg B gt.eq cases(delim: "{", d - (d - r) = r & quad epsilon = 1, (d - 1) - (d - r) + 1 = r & quad epsilon = 0 .) $

与第 3 节的上界相合，故最小阶恰为 $r$。

#strong[附带结论。] 达到最小阶时，\(8) 的 $B$ 也由 $R$ 确定到常数倍：每个非零有限临界值 $b$ 按 $rho_b$ 重计，已约分时再乘 $x - b_0$，不再有别的根。这给出了从路径规则预判递推最高次数系数的方式。

== 5. 次数的另一条极限
回到未齐次化的 \(7)。所有 $A_i - A_j$ 都满足 $L y = 0$。由 4.2 节，差空间维数为 $d - 1$。$h$ 阶常微分方程在普通点的齐次解空间维数至多 $h$，所以 $h gt.eq d - 1$。

反过来，令 $x = R (t)$，则 $[bb(C) (t) : bb(C) (x)] = d$。这也可从 $P (t) - x (1 + t)^epsilon$ 关于 $x$ 一次且两系数互素、从而不可约看出。$A = 1 \/ ((1 + t) R' (t))$ 是 $t$ 的有理函数，算子 $theta = (R \/ R') thin d \/ d t$ 保持 $bb(C) (t)$。

在 $bb(C) (x)$ 上的商向量空间 $bb(C) (t) \/ bb(C) (x)$ 中，维数为 $d - 1$，所以 $A , theta A , dots.h , theta^(d - 1) A$ 这 $d$ 个向量线性相关。还原到原空间得到一个微分阶至多 $d - 1$、右侧为有理函数的非平凡方程。清分母，右侧成为多项式；比较充分高的幂次，得到系数次数至多 $d - 1$ 的递推。它不是零关系，因为按 $x$ 的幂分组后至少有一个非零的 $theta$ 多项式。至此定理 C 证毕。

#pagebreak()
== 6. 回到走格子的问题
=== 6.1 长跳分类
$D = 1 - t - q t^m$ 在 $q > 0$ 时没有重根。如果 $D = D' = 0$，就有 $q t^m = - t \/ m$，代回得 $t = m \/ (m - 1) > 0$，再由 $1 + m q t^(m - 1) = 0$ 得 $q < 0$，矛盾。又 $D (0) = 1$，所以 $t D$ 的全部根都是单根。

唯一可能的约分来自 $D (- 1) = 2 - q (- 1)^m = 0$，也就是 $m$ 偶、$q = 2$。这时

$ P (- 1) = 1 - 2 m eq.not 0 , #h(2em) P' (- 1) = m (m + 1) - 1 eq.not 0 . $

可由 $D$ 在 $- 1$ 处的前两阶导数直接算出。未约分时 $d = r = m + 1$，已约分时 $d = r = m$。定理 C 给出定理 A。$q = 0$ 另取 $D = 1 - t$，同理得 $d = r = 2$。

#strong[两个容易误判的例子。]

+ 当 $m = 2 , q = 2$，约分后 $R = t (1 - 2 t)$。由 \(4) 可得

$ A (x) = frac(1 + 5 \/ sqrt(1 - 8 x), 2 (x + 3)) . $ 

$ 3 (n + 2) a_(n + 2) = (23 n + 34) a_(n + 1) + 4 (2 n + 3) a_n . $

$a_0 = 1 , a_1 = 3$。除平方根的分歧点 $1 \/ 8$ 外，$x = - 3$ 的单极点同样重要；它来自穿过 $t = - 1$ 的那支，在沿负实轴延拓的主支上可见。
+ 当 $m = 2$，令 $Delta_q (x)$ 为 $t (1 - t - q t^2) - x (1 + t)$ 关于 $t$ 的判别式。再关于 $x$ 求判别式得

$ "disc"_x Delta_q = 16 (q - 2) (27 q^2 + 9 q - 1)^3 . $

因而 $q = (sqrt(21) - 3) \/ 18$ 时也发生碰撞。此时没有约分，$Delta_q$ 有一个二重根；该值仍必须计两重，最小阶仍是 3。单看互异临界值会误判。

#v(6pt)
#text(font:sans,weight:"bold",fill:teal,size:10pt)[表 1　不同长跳规则下，最短递推要回看几项？]
#table(columns:(1.4fr,1fr,1fr,1fr,1fr,1fr),align:center,stroke:none,inset:5pt,
 [长跳长度], [2 格], [3 格], [4 格], [5 格], [6 格],
 [一种颜色], [3],[4],[5],[6],[7],
 [两种颜色],[*2*],[4],[*4*],[6],[*6*],
 [三种颜色],[3],[4],[5],[6],[7],
)
#minor[偶数格的长跳由一种颜色改成两种时，最短递推反而缩短一项。表中数字由定理 A 给出。]
#pagebreak()
=== 6.2 为什么原来的两条递推都没有浪费
现在固定 $(m , q) = (2 , 1)$。按 #link("https://github.com/archmageirvine/joeis/blob/c755e55be77837a322de6409756cbfa4df734678/src/irvine/oeis/recur/HolonomicRecurrence.java#L25-L38")[jOEIS 的系数约定];，Fischer 的三阶递推写成 $J_n = 0$，其中

$ J_n =  & 5 n (n - 1) (70 n - 113) a_n\
 & - 24 (n - 1) (105 n^2 - 222 n + 86) a_(n - 1)\
 & + 4 (n - 1) (70 n^2 - 183 n + 122) a_(n - 2)\
 & - 2 (n - 2) (2 n - 3) (70 n - 43) a_(n - 3) . $

Mathar 的四阶式为 $M_n = 0$，其中

$ M_n =  & 45 n (n - 1) a_n - 2 (157 n - 66) (n - 1) a_(n - 1)\
 & + 12 (- 3 n^2 + 21 n - 26) a_(n - 2)\
 & - 2 (14 n + 3) (n - 2) a_(n - 3) - 4 (2 n - 5) (n - 3) a_(n - 4) . $

这两式的有效性已有 #link("https://github.com/bilbillm/math/blob/a51e47784c9e56ad6a506d4b06ed91d56f38e4e6/001-A137644/A137644.lean")[Lean 主证明];及#link("https://github.com/bilbillm/math/blob/a51e47784c9e56ad6a506d4b06ed91d56f38e4e6/001-A137644/Fischer.lean")[对照证明];。也可用脚本按第 3 节独立生成 $J_n$ 的比例式。对任意数列，把两边各项的系数对齐，就有

$ 9 J_n + 2 J_(n - 1) = (70 n - 113) M_n . $

于是三阶式推出四阶式；反向还需核对 $J_3 = 0$，再逐项归纳。

定理 A 给出 $ell gt.eq 3 , h gt.eq 2$。若存在另一条三阶式，它在 $bb(C) (n)$ 上必与 $J_n$ 成比例：把两式下标对齐并消去 $a_n$，否则会得到至多二阶的非零关系。$J_n$ 四个系数的最大公因子是常数；实际上首尾系数的根集已不相交。因此乘在 $J_n$ 前面的有理函数若使每项仍为多项式，它本身就只能是多项式。三阶式的次数至少为 3。

故 $(3 , 3)$ 无法再降次数，$(4 , 2)$ 无法再降阶；其余可行点的阶和次数均不优于其中某一点。定理 B 证毕。这里比较的是“回看跨度”和“系数次数”，不是声称两条程序的实际运行速度相同。

#v(10pt)
#text(font:sans,weight:"bold",fill:teal,size:10pt)[表 2　原数列的取舍：给定上限，能找到公式吗？]
#table(columns:(1.3fr,1fr,1fr,1.1fr),align:center,inset:6pt,
  [最多回看], [系数至多一次], [系数至多二次], [系数至多三次],
  [两项],[不可能],[不可能],[不可能],
  [三项],[不可能],[不可能],[*Fischer*],
  [四项],[不可能],[*Mathar*],[两式均可],
)
#pagebreak()
#set text(size:10.2pt)
#set par(leading:0.68em)
== 7. 如何复核，以及没有做什么
#strong[形式化边界。] 定理 A、B、C、零权重情形与原数列的等式均已用 Lean 4.36 复编。形式化从式 (1) 的系数定义开始，以有理函数的零极阶数和线性代数给出另一条证明。路径诠释、正文的解析延拓证明及附带结论未逐项形式化。另一位 AI 已独立复编核对；本文未经期刊同行评审。#link("https://github.com/bilbillm/math/tree/main/002-A137644-optimal")[代码索引与复编说明]。

#strong[复算脚本。] 同包的 `checks.py` 使用 Python 3.10+ 和 SymPy 1.14.0。执行以下命令，不要加跳过断言的参数：

```sh
python -m pip install sympy==1.14.0
python checks.py
```

它按 \(5) 整式比较构造矩阵、求零空间，不读取路径数据来猜公式。再对每个测试的 $D$，用最后一步分类直接算 $a_0 , dots.h , a_60$，逐个代入所有下标不超过 60 的递推，并对原数列另用二项式和核验。实测结果如下。

#figure(
align(center)[#table(
  columns: 3,
  align: (col, row) => (left,right,left,).at(col),
  inset: 4pt,
  [参数], [构造出的阶], [核对的前向递推起点 $n$],
  [$m = 2 , q = 1$ 或 $3$],
  [3],
  [0–57],
  [$m = 2 , q = 2$],
  [2],
  [0–58],
  [$m = 3 , q = 2$],
  [4],
  [0–56],
  [$m = 4 , q = 2$],
  [4],
  [0–56],
  [$m = 4 , q = 1$],
  [5],
  [0–55],
  [$m = 5 , q = 1$],
  [6],
  [0–54],
  [$q = 0$],
  [2],
  [0–58],
  [$D = (1 - 5 t) (1 + 2 t)^2$],
  [3],
  [0–57],
)]
)

九组的整式核验及逐项数值核对均通过。脚本还单独核对了第 6.1 节的判别式以及无理权重处的重根；没有把该权重列入九组数值试验。原始输出见 `checks.txt`。这些检验可以发现抄错的系数，#strong[不是];最小阶下界的依据。

#strong[来源与优先权。] 本稿由 AI 围绕“能否在已有工作上继续推进”的提问推导和整理。数列、原有两条递推、反函数表示以及用奇点研究递推的总体思路都有前人基础。检索过 A137644 编号、等价格路、带权 Delannoy、Riordan 中心系数、最短多项式递推、奇点与 Mellin 变换等表述。所核对的公开材料中，尚未见直接给出这里的长跳例外分类或原题的两点取舍。#strong[不能据此宣称首创。] 尤其已有比本文更一般的微分与差分方程理论；正式研究前，值得请相关方向同行判断本分类在多大程度上属于已有理论的直接特例。

#pagebreak()
#set text(size:10.4pt)
== 参考资料与适用范围
+ #link("https://oeis.org/A137644")[OEIS A137644];，Paul D. Hanna 的数列；Eric Werley 的路径解释；Vladimir Kruchinin 于 2012 年给出的#link("https://oeis.org/history?seq=A137644&start=30")[生成函数历史版本];；R. J. Mathar 于 2026 年 12 月 11 日提出的#link("https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A137/A137644.seq#L13")[四阶猜想];。
+ Georg Fischer，#link("https://github.com/archmageirvine/joeis/blob/c755e55be77837a322de6409756cbfa4df734678/src/irvine/oeis/a137/A137644.java#L13-L15")[jOEIS 的 A137644 程序];，2025 年 6 月 26 日。原始代码已有三阶算式；此处讨论其最优性。
+ #link("https://github.com/bilbillm/math/tree/a51e47784c9e56ad6a506d4b06ed91d56f38e4e6/001-A137644")[原数列的 Lean 代码、研究札记与核验记录];。它检验两条给定关系，不涉及本稿的最小性。
+ Paul Barry, #link("https://cs.uwaterloo.ca/journals/JIS/VOL16/Barry1/barry242.pdf")[On the Central Coefficients of Riordan Matrices];, #emph[Journal of Integer Sequences] 16 \(2013), 13.5.1，定理 6。取该文的 $d (t) = 1 \/ D (t)$、$f (t) = (1 + t) \/ D (t)$ 即得到 \(4)。
+ Khai-Hoan Nguyen-Dang, #link("https://hexagonmath.org/2611.00019v1")[Minimal recurrences for binomial power sums];，2026 年预印本。该文研究的是 Franel 型的二项式幂和；其摘要给出 $sum_(k = 0)^n binom(n, k)^s$（$s$ 为正整数）的最小阶 $⌊ (s + 1) \/ 2 ⌋$，并用实矩表示中的非零奇点给出下界。这里引用作方法对照，不把该结论当作本稿前提。
+ Ricardo García López, #link("https://ems.press/journals/prims/articles/12753474")[Formal Stationary Phase for the Mellin Transform of a D-Module];, #emph[Publ. Res. Inst. Math. Sci.] 59 \(2023), 487–506，特别是第 504 页关于局部贡献和差分维数的公式。这里用分支置换及局部最低次比较给出直接证明，未假定本分类与该理论彼此独立。

#v(20pt)
== 复编入口
#block(width:100%,inset:10pt,fill:rgb("#eef4f3"),stroke:(left:2pt+teal))[
  #link("https://github.com/bilbillm/math/tree/main/002-A137644-optimal")[github.com/bilbillm/math · 002-A137644-optimal]

  进入该文件夹，在已安装 elan 的环境中依次运行 #raw("lake exe cache get") 与 #raw("lake build")。原序列的两项取舍看 #raw("PascalBridge.lean")，长跳分类看 #raw("RFClass.lean")，一般定理看 #raw("GeneralMinima.lean")。代码采用 Lean 4.36.0，依赖版本见同目录清单。
]
