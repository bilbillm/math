#set document(title: "OEIS A137644 四阶递推猜想的证明", author: "数学研究札记 · AI 辅助推导与形式化")
#let ink = rgb("#182836")
#let teal = rgb("#006660")
#let muted = rgb("#526776")
#let sand = rgb("#ad5429")
#let faint = rgb("#c8d6d5")
#let sans = ("Noto Sans CJK SC", "DejaVu Sans")
#let mono = ("DejaVu Sans Mono", "Noto Sans CJK SC")
#let sm(body) = text(font:sans,size:8.8pt,fill:muted,body)
#let labeltxt(body) = text(font:sans,weight:"bold",size:9pt,fill:teal,body)
#let code(body) = text(font:mono,size:8.4pt,fill:teal,body)
#let rule() = line(length:100%,stroke:0.55pt+faint)
#set page(paper:"a4", margin:(x:21mm,top:22mm,bottom:22mm),
  header: [
    #sm[组合数学 #h(6pt) / #h(6pt) 形式化证明] #h(1fr) #sm[OEIS #h(3pt) A137644]
    #v(0.6pt)
    #rule()
  ],
  footer: context [
    #rule()
    #v(0.4pt)
    #sm[2026 年 12 月 13 日 #h(5pt) · #h(5pt) 研究札记 #h(5pt) / #h(5pt) 修订版]
    #h(1fr) #sm[#counter(page).display("01") #h(2pt) / #h(2pt) #counter(page).final().at(0)]
  ])
#set text(font: ("Libertinus Serif","Noto Serif CJK SC"), fill:ink, size:11.4pt, lang:"zh")
#set par(leading:0.83em, justify:true, spacing:0.95em)
#set block(spacing:0.95em)
#show math.equation: set text(font:"New Computer Modern Math",size:12.1pt)
#show math.equation.where(block:true): set block(above:0.98em,below:0.98em)
#show link: set text(fill:teal)
#let head(s) = {
  v(7pt)
  text(font:sans,weight:"bold",size:14pt,fill:teal,s)
  v(4pt)
}
#let mytop(s) = {
  text(font:sans,weight:"bold",size:18pt,fill:ink,s)
  v(6pt)
}
#let note(body) = block(width:100%,fill:rgb("#f1f6f4"),inset:(x:13pt,y:12pt),
  stroke:(left:2pt+teal),radius:1pt,body)
#let tiny(body) = text(size:10.45pt,body)
#let diagram() = {
  let d = 25pt
  let pt(x,y) = (x*d,(4 - y)*d)
  let ln(x,y,z,t,c,w) = place(top+left,line(start:pt(x,y),end:pt(z,t),stroke:w+c))
  let p = ((0,0),(1,0),(1,2),(2,2),(3,3),(3,4),(4,4))
  box(width:4*d+24pt,height:4*d+21pt,inset:(top:8pt,left:8pt))[
    #for i in range(5) {
      ln(i,0,i,4,faint,0.55pt)
      ln(0,i,4,i,faint,0.55pt)
    }
    #for i in range(6) {
      let (x,y) = p.at(i)
      let (z,t) = p.at(i+1)
      ln(x,y,z,t,if z==x {sand} else {teal},2.3pt)
    }
    #for (x,y) in p {
      place(top+left,dx:x*d - 2.4pt,dy:(4 - y)*d - 2.4pt,circle(radius:2.4pt,fill:ink))
    }
  ]
}

#text(font:sans,size:22.3pt,fill:ink,weight:"bold")[OEIS A137644 四阶递推猜想的证明]

#v(1pt)
#text(size:12pt,fill:muted)[A telescoping proof of Mathar’s recurrence for OEIS A137644]

#v(3pt)
#labeltxt[摘要] #h(4pt) 从原始二项式和出发，本文构造一个关于求和指标的五次多项式，把五项递推式化为相邻两项之差。求和后只剩两个均为零的边界项，因而递推式对所有适用的整数下标成立。用同一结论还得到生成函数的二阶微分方程。两项结论及其与 2025 年 jOEIS 三阶递推的关系，均已在 Lean 4 中验证。

#head[1　问题与结论]
Paul D. Hanna 于 2008 年给出了数列 A137644。2026 年 12 月 11 日，R. J. Mathar 在 OEIS 条目第 45 版中把下列递推式列为猜想 #link("https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A137/A137644.seq#L13")[[1]]。第 5 节说明该公式与既有结果的关系。

#note[
  #labeltxt[定理 1]　设数列由下式定义：
  $ a_n=sum_(k=0)^n binom(n+k,k) binom(n+k,n-k), quad n=0,1,2,dots $
  那么对每个整数 $n>=4$，有以下四阶递推关系：
  $ 45n(n-1)a_n &- 2(157n-66)(n-1)a_(n-1) \
      &+ 12(-3n^2+21n-26)a_(n-2) \
      &- 2(14n+3)(n-2)a_(n-3) \
      &- 4(2n-5)(n-3)a_(n-4) = 0 . $
]
初值为 $a_0=1$、$a_1=3$、$a_2=16$、$a_3=95$。首项系数对 $n>=4$ 非零，因此只需保存最近四项，就能逐项算出后面的值，无须反复计算整个二项式和。

#head[2　这串数在数什么？]
每条格路从 $(0,0)$ 走到 $(n,n)$，允许四种步长：$(1,0)$、$(1,1)$、$(0,1)$ 和 $(0,2)$。固定一条恰有 $k$ 个竖直步的路。它还要走 $n$ 个横坐标增加的步，总共 $n+k$ 步。

#grid(columns:(124pt,1fr),gutter:14pt,align:horizon,
  [#diagram()],
  [先从 $n+k$ 个位置中选出 $k$ 个竖直步，这些步各贡献一个单位的上升。再从所有位置中独立选出 $n-k$ 个，各加一个单位的上升。两次选择唯一确定一条合法路径，反过来也唯一。
  
  #tiny[#text(fill:sand,weight:"bold")[左图]　$n=4$、$k=2$ 的一条路。橙色是两个竖直步，第 2 步和第 4 步额外上升一格。]])
因此求和式中下标为 $k$ 的一项，正好数出了这类路径。以 $n=4$ 为例，五类路径分别有 $1, 50, 225, 245, 70$ 条，合计 $591$ 条。这也给出了独立于递推式的核对方法。

#pagebreak()
#mytop[3　从相邻项关系构造证书]

用 $c_j(n)$ 表示定理 1 中 $a_(n-j)$ 的带符号系数，$0<=j<=4$。约定下标越界的二项式系数为零。利用二项式对称性，定义
$ F(n,k)=binom(n+k,k) binom(n+k,2k), quad a_n=sum_(k=0)^n F(n,k). $
若 $k>n$，则 $2k>n+k$，所以 $F(n,k)=0$。这允许我们把五个不同上限的和对齐。

#head[3.1　消去四次下标平移]
记 $b(n,k)=(n+k)^2$，$r(n,k)=n(n-k)$，$H(k)=2k^2(2k-1)$。由帕斯卡恒等式及相邻二项式系数的乘法关系可得
$ b(n,k)F(n-1,k) &= r(n,k)F(n,k) quad && (n>=1), \
  H(k+1)F(n,k+1)&=b(n,k+1)(n-k) F(n,k) quad && (n>=0). $
取 $N=n+k$。第一式用 $N binom(N-1,j)=(N-j)binom(N,j)$，其中 $j=k,2k$。第二式用
$ (j+1)binom(N+1,j+1)=(N+1)binom(N,j), quad (j+1)binom(N,j+1)=(N-j)binom(N,j). $

固定 $n>=4$，下文略去固定参数 $n$。令 $b_i=b(n-i,k)$、$r_i=r(n-i,k)$，并约定空积为 $1$。写成
$ D(k)=product_(i=0)^3 b_i, quad P(k)=sum_(j=0)^4 c_j(n) (product_(0<=i<j) r_i) (product_(j<=i<4) b_i). $
第一式连续使用 $j$ 次，乘上余下的 $b_i$，再按 $c_j(n)$ 加权相加，便有
$ D(k) sum_(j=0)^4 c_j(n) F(n-j,k)=P(k) F(n,k). #h(12pt) (1) $

#head[3.2　一个五次多项式就够了]
构造 $Q(k)=-n(n-1)sum_(i=0)^5 q_i k^i$，其中
$ q_5 &= 9, quad q_4=133n-129, quad q_3=534n^2-1468n+693, \
  q_2 &= 982n^3-4682n^2+6215n-1791, \
  q_1 &= 881n^4-6228n^3+14731n^2-12746n+2490, \
  q_0 &= (n-3)(n-2)(341n^3-1628n^2+2015n-540). $

#note[
  #labeltxt[关键恒等式]　将上式代入，展开并按 $k$ 的幂次合并，得到
  $ (n-k)(n+k-3)^2 Q(k+1) - H(k)Q(k) = P(k). #h(12pt) (2) $
]
式 (2) 左边的算子把 $k^i$ 变成首项为 $-5k^(i+3)$ 的多项式。右边对 $k$ 至多八次。从八次项到三次项依次相消，便能唯一确定六个系数。最后三项的核对见第 6 节。

#pagebreak()
#mytop[4　求和与微分方程]

#head[4.1　定理 1 的证明]
把式 (1) 中不易直接求和的右侧改写成相邻两项之差，这是创造性望远镜法 #link("https://sites.math.rutgers.edu/~zeilberg/mamarimY/ct1991.pdf")[[2]] 的基本思路。设
$ G(k) = (H(k)Q(k)F(n,k))/(D(k)). $
由于 $n>=4$ 且 $k>=0$，$D(k)$ 的每个因子都严格为正。注意到
$ D(k+1)(n+k-3)^2=D(k)(n+k+1)^2 . $
结合第 3.1 节的第二个相邻项等式，可得
$ G(k+1) &= ((n-k)(n+k-3)^2 Q(k+1) F(n,k))/(D(k)), \
  G(k+1)-G(k) &= (P(k) F(n,k))/(D(k)) = sum_(j=0)^4 c_j(n) F(n-j,k). $
第二行依次用了式 (2) 和式 (1)。从 $k=0$ 加到 $k=n$ 后，中间项两两抵消：
$ sum_(j=0)^4 c_j(n) a_(n-j) = G(n+1)-G(0)=0 . $
左端各行多出的项均为零。右端有 $F(n,n+1)=0$、$H(0)=0$，故定理成立。#h(1fr) #text(fill:teal)[■]

#let cell(a) = align(center+horizon, a)
#let tabhead(a) = text(font:sans,weight:"bold",size:9pt,fill:teal,a)
#labeltxt[例：在首个下标 $n=4$，抵消怎样发生？]
#v(2pt)
#table(
  columns:(2.05fr,1fr,1fr,1fr,1fr,1fr),
  align:center+horizon,stroke:none,
  fill:(x,y)=> if y==0 {rgb("#e8f2f0")} else if y==2 {rgb("#f4f7f7")},
  inset:6pt,
  tabhead[求和下标 $k$],[$0$],[$1$],[$2$],[$3$],[$4$],
  [差值 $G(k+1)-G(k)$],[$-2960$],[$-53320$],[$-46380$],[$64860$],[$37800$],
  [累加后 $G(k+1)$],[$-2960$],[$-56280$],[$-102660$],[$-37800$],[$0$],
)
#tiny[每个单独的差值都非零。相邻差值相加，才会在最后一步回到零。]

#head[4.2　生成函数的二阶微分方程]
#labeltxt[推论 2]　普通生成函数 $A(x)=sum_(n>=0) a_n x^n$ 满足
$ (45-314x-36x^2-28x^3-8x^4) A''(x) & \
  + (-496+72x-146x^2-28x^3) A'(x) &+ (48-90x-12x^2) A(x) = 0 . $
#labeltxt[证明]　在形式幂级数中考察左边的 $x^(n-2)$ 系数。利用 $(x^j)'=j x^(j-1)$，对 $n>=4$，按 $a_n,dots,a_(n-4)$ 合并后恰得定理 1 的左端。还要单独检查常数项与一次项。代入初值，
$ 90a_2-496a_1+48a_0 &= 0, \
  270a_3-1620a_2+120a_1-90a_0 &= 0 . $
所以左边所有系数都等于零。#h(1fr) #text(fill:teal)[■]

该方程的最高阶系数常数项为 $45$，不是零多项式，因此也直接说明 $A(x)$ 是 D-有限的。

#pagebreak()
#mytop[5　与既有结果的关系]

早在这条四阶递推被列为猜想之前，同一个数列已有生成函数和另一条递推。下面具体说明它们与定理 1 的关系。本节不参与前面定理的证明。

#head[5.1　2012 年的生成函数]
V. Kruchinin 于 #link("https://oeis.org/history?seq=A137644&start=30")[2012 年 3 月 24 日在 OEIS 第 12 次修订]中给出下式。为避免和前面的求和项 $F(n,k)$ 混淆，这里用 $U$ 表示辅助级数：
$ U=x (1+U)/(1-U-U^2), quad U(0)=0, quad A(x)=frac(U'(x),1+U(x)). $
这个表达式可从 #link("https://arxiv.org/abs/1609.05988")[Gessel 综述中的拉格朗日反演公式（定理 2.1.1）]直接核对。用 $[x^j]$ 表示取 $x^j$ 的系数，则
$ [x^n] (U')/(1+U) &= (n+1)[x^(n+1)] log(1+U) \
 &= [t^n] (1+t)^n (1-t-t^2)^(-n-1) \
 &= sum_(k=0)^n binom(n+k,k) [t^(n-k)] (1+t)^(n+k)=a_n . $
令 $x=t(1-t-t^2)/(1+t)$，则 $U(x)=t$，故 $A(x)=(1+t)/(1-2t-4t^2-2t^3)$。将 $frac(d,d x)$ 换为 $(frac(d x,d t))^(-1) frac(d,d t)$，代入推论 2 左端，通分后分子恒为零。配套的 #code[prior.py] 给出这一步的精确代数计算。因而该旧式也足以推出定理 1。

#head[5.2　2025 年的三阶递推]
G. Fischer 的 #link("https://github.com/archmageirvine/joeis/blob/c755e55be77837a322de6409756cbfa4df734678/src/irvine/oeis/a137/A137644.java#L13-L15")[jOEIS 数列程序]于 2025 年 6 月 26 日提交。根据其 #link("https://github.com/archmageirvine/joeis/blob/c755e55be77837a322de6409756cbfa4df734678/src/irvine/oeis/recur/HolonomicRecurrence.java#L25-L38")[递推类的系数约定]，将三阶递推写作 $J_n=0$，其中
$ J_n=&5n(n-1)(70n-113)a_n \
 &-24(n-1)(105n^2-222n+86)a_(n-1) \
 &+4(n-1)(70n^2-183n+122)a_(n-2) \
 &-2(n-2)(2n-3)(70n-43)a_(n-3). $
#note[
  #labeltxt[精确关系]　若 $M_n$ 表示定理 1 的左端，逐项比较系数，对任意数列都有
  $ 9J_n + 2J_(n-1) = (70n-113) M_n , quad n>=4 . $
]
所以 $J_n=0$ 对所有 $n>=3$ 成立即推出定理 1。反过来，由本题初值算出 $J_3=0$，再用定理 1 归纳，便得全部 $J_n=0$。旧程序使用了三阶规则，但上述源文件没有从二项式和推导它。这里给出的证明同时为两条递推提供了依据。

#pagebreak()
#mytop[6　形式化证明与独立复核]

#head[6.1　Lean 实际验证了什么]
文件 #code[A137644.lean] 从帕斯卡法则定义整数值二项式系数。对求和下标与序列下标使用自然数，其余运算全部在整数中完成。为避免自然数减法截断，证明内部令 $n=u+4$，最后恢复为 $n>=4$ 的原命题。

#table(
  columns:(148pt,1fr),align:left+horizon,stroke:none,
  fill:(x,y)=> if y==0 {rgb("#e8f2f0")} else if calc.even(y) {rgb("#f4f7f7")},
  inset:5pt,
  tabhead[源码中的名称],tabhead[对应结论],
  code[F_original, F_vanish],tiny[第二个组合数的对称变换与越界归零。],
  code[shift_n, shift_k],tiny[由帕斯卡法则导出两个方向的相邻项等式。],
  code[clear_shifts, certificate],tiny[分别验证式 (1) 与式 (2)，不以任何数值样本为前提。],
  code[prefix_identity],tiny[对任意截断点 $m$ 证明清去分母的部分和恒等式。],
  code[mathar, ode],tiny[定理 1 的原式，以及推论 2 的逐系数恒等式。],
)
令 $S(m)=sum_(0<=k<m) sum_(j=0)^4 c_j(n) F(n-j,k)$。代码用归纳法直接证明
$ D(m) S(m)=H(m)Q(m)F(n,m). $
取 $m=n+1$ 即得定理 1。第 5.2 节另由 #code[Fischer.lean] 验证，见 #code[bridge] 与 #code[fischer]。

#head[6.2　复现与交叉检查]
安装 Lean 版本管理器 elan，解压配套工程，在含 #code[lean-toolchain] 的目录内运行以下三条命令。工程固定为 Lean 4.36.0，只依赖自带的 Std。
#note[
  #code[lake build] #linebreak() #code[lake env lean A137644.lean] #linebreak() #code[lake env lean Fischer.lean]
]
核心定理的公理检查只列出 #code[propext]、#code[Classical.choice]、#code[Quot.sound]。没有额外公理或未完成的证明。独立脚本 #code[audit.py] 还做了以下检查：

#tiny[
  *多项式核对。* 式 (2) 的两边之差关于 $n$ 至多十次、关于 $k$ 至多八次。在 $n=0,dots,10$、$k=0,dots,8$ 的 99 个点上均为零。先固定 $n$，再对 $k$ 各次系数应用多项式根数界，也能证明式 (2)。
  
  *数值核对。* 原二项式和、格路动态规划和 OEIS 数据表 #link("https://oeis.org/A137644/b137644.txt")[[3]] 在 $n=0,dots,500$ 全部一致。数值核对用于查错；全称结论由上面的恒等式给出。
]
#head[资料与范围]
#tiny[
  [1] P. D. Hanna，#link("https://oeis.org/A137644")[OEIS A137644]，2008。R. J. Mathar 的猜想见 #link("https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A137/A137644.seq#L13")[第 45 版第 13 行]，2026-12-11。\
  [2] D. Zeilberger. #link("https://sites.math.rutgers.edu/~zeilberg/mamarimY/ct1991.pdf")[The Method of Creative Telescoping]. #emph[Journal of Symbolic Computation] 11 (1991), 195–204.\
  [3] I. Ghosh，#link("https://oeis.org/A137644/b137644.txt")[OEIS A137644 数值表，$0<=n<=500$]。以上资料核对日期：2026-12-13。
  
  本文提供具体递推式的独立证明，不主张全球首证或最小阶数。格路解释及第 5.1 节的生成函数推导未纳入 Lean。本文由 AI 推导、编写，并非已通过同行评审的论文。
]

