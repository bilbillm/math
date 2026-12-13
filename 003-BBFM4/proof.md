# Log-concavity of the reduced subsum denominator

**A computer-assisted proof for all positive integers.** Research draft; AI-generated, not peer-reviewed. Dec. 14, 2026. No assertion of priority.

## 1. Statement and scope

Let

$$
Q_b(X)=\prod_{j=1}^b(1+X^j),\qquad
D_n(X)=\prod_{s\ge0}Q_{\lfloor n/2^s\rfloor}(X)=
\prod_{j=1}^n(1+X^j)^{w_j}=\sum_{k=0}^{d_n}a_k X^k,
\quad w_j=1+\lfloor\log_2(n/j)\rfloor .
$$

The empty product is one. Here $n$ is a positive integer, $d_n=\sum_j j w_j$, and dependence on $n$ is suppressed in the coefficients. By Proposition 3.8(a) in [1], this is $\mathrm{den}(n,X)$, the reduced denominator in Conjecture 4 of [1]. No assertion about the numerator or the binary-partition variant is used.

**Theorem.** The inequalities

$$
a_k^2\ \ge\ a_{k-1}a_{k+1}\qquad (1\le k<d_n)
$$

hold simultaneously if and only if $n\notin\{3,5,6,7\}$. In fact every interior inequality is strict for $n\ge8$. Over all positive $n$, equality occurs precisely at $(n,k)=(2,2),(6,14)$. The second equality is in a row with other positions that fail.

**Relation to earlier work.** This is an independent proof, not a first-solution claim. Chen, Ono and Zhang [2] listed this problem as open. The public Lean development [3] dated September 18, 2026 proves the classification through $n=32$ and strict log-concavity at every interior index for $n\ge 2^{10^8}$. A later Chinese manuscript by Thomas21070 [4], publicly committed on November 20, 2026, already gives a computer-assisted argument for the entire classification. We found [3] and [4] during a follow-up bibliography search after drafting the present argument. Both proofs of the full result use a convolution argument at the edges and a centered Fourier integral. The difference is in controlling the transition region: [4] uses a certificate of 2,348 boxes; here the entire continuum is handled by moment bounds and five explicit arc estimates. We use a larger finite coefficient check instead. No theorem or computation from either repository is an assumption of this proof.

The proof uses a finite integer calculation near the ends, and a uniform Fourier estimate for the remaining infinite set. No numerical integration, rounding assumption, or asymptotic error term is needed. All decimal constants below are exact rational numbers. The accompanying checker for elementary constants is optional; its arithmetic uses rational numbers throughout.

## 2. The two ends and the finite verification

Put

$$
N=768,\qquad K=32768,\qquad M_0=8(K+1)=262152 .
$$

The sequence is symmetric, since each factor is palindromic. Its support is the full interval $[0,d_n]$: already $Q_n$ covers every integer from $0$ to $n(n+1)/2$ (induct on $n$), and the remaining factors have step at most $n$. It is therefore enough to prove the inequalities for $k\le d_n/2$.

The following checks use integer arithmetic only.

1. For $1\le n\le7$, complete enumeration by [small.py](small.py) gives just the two equalities in the statement. Witnesses $(n,k;a_{k-1},a_k,a_{k+1})$ to failure are $(3,2;2,2,3)$, $(5,5;11,14,18)$, $(6,2;3,5,9)$ and $(7,2;3,5,9)$.
2. For $8\le n<N$, the entire left half passes strictly. For $N\le n<M_0$, all $1\le k\le K$ pass strictly.
3. The coefficients of $Q_{K+1}^4$ pass strictly at $1\le k\le K$.

Here is the algorithm for checks 2–3, implemented in [strict.cpp](strict.cpp). Start with $D_0=1$. From $D_{n-1}$ multiply by $1+X^j$ for $j=n,n/2,n/4,\dots$ stopping immediately after the odd part $b$ of $n$. This follows by increasing the floor in each layer precisely when $2^s\mid n$. Update $a_i\leftarrow a_i+a_{i-j}$ in descending $i$. Up to $N-1$ keep degrees through $N(N+1)/2+1$; this includes the left half and one more index since $d_n\le n(n+1)$ by summing the layers. At $N$ and above keep only degrees through $K+1$, which is exact modulo $X^{K+2}$. At $N-1$ the degree already exceeds $2(K+1)$. Test the full required range at $n=8$. At later rows only $k\ge b-1$ need retesting: lower triples have not changed. This is valid also when the tested half grows, since symmetry gave the entire previous row and any newly appearing index outside that row is tested. If $n\ge N$ and $b>K+1$, the entire prefix is unchanged. For check 3 multiply four times by each factor $1+X^j$, $1\le j\le K+1$, truncating at $K+1$.

The comparisons use a one-sided integer filter, not floating point. For $a>0$ set $e=\lfloor\log_2 a\rfloor$ and $t=\lfloor 2^{61-e}a\rfloor$. Then
$$
 t2^{e-61}\le a < (t+1)2^{e-61},\qquad 2^{61}\le t<2^{62}.
$$
For a triple $(a,b,c)$ let $s=2e_b-e_a-e_c$. If $s\ge2$, strictness follows from the exponents alone. If $s=0,1$, the sufficient test $2^st_b^2\ge(t_a+1)(t_c+1)$ uses only 128-bit integer products and still gives strictness, because the upper bounds for the neighbors are strict. Every remaining comparison uses the full integer products. The degree counter uses 64 bits, with the cutoff applied before narrowing. The companion [finite-fixed.cpp](finite-fixed.cpp) checks the original, non-strict claim and the four exceptional rows separately. No random samples are involved.

To extend check 2 to all $n\ge M_0$, induct on $n$. Then

$$
D_n\equiv Q_{K+1}^4 D_{\lfloor n/16\rfloor}\pmod{X^{K+2}},
$$

since each of the first four layers extends at least to $K+1$. The reduced index is at least $16384>N$. Its prefix through degree $K+1$ is log-concave by the induction hypothesis; the other prefix is log-concave by check 3. Convolution preserves log-concavity of nonnegative sequences of interval support. Indeed, the Toeplitz matrix with entries $b_{i-j}$ of such a sequence, extended by zeros, has all two-row, two-column minors nonnegative by decreasing adjacent ratios, including minors involving zeros by the interval support. Multiplication of these matrices corresponds to convolution, and Cauchy–Binet gives nonnegative minors of order two of the product (finite truncations suffice). In fact, for the convolution of prefixes $a,b$, the expansion of the minor with rows $k,k+1$ and columns $0,1$ includes, from the intermediate columns $k,k+1$, the summand
$
 a_0^2\big(b_k^2-b_{k-1}b_{k+1}\big)>0
$
when $b$ is the prefix of $Q_{K+1}^4$. All other summands are nonnegative. Thus strictness propagates. This completes the proof whenever $n<N$ or $k\le K$.

## 3. A centered probability problem

Suppose henceforth $n\ge N$ and $K<k\le d_n/2$. For each of the $w_j$ distinguishable coins of value $j$ independently choose it with probability

$$
p_j=(1+\exp(uj))^{-1},\qquad v_j=p_j(1-p_j).
$$

Let $S$ be the sum chosen. There is a unique $u\ge0$ with $\mathbb E S=k$, by continuity and strict decrease from $d_n/2$ to zero. The probabilities $\Pr(S=l)$ are proportional to $a_l e^{-ul}$. We will prove the stronger inequality

$$
\Pr(S=k)>\tfrac12\big(\Pr(S=k-1)+\Pr(S=k+1)\big).
$$

By AM–GM the desired log-concavity follows after cancelling the exponential factors. Write

$$
 V=\sum_j w_jj^2v_j,\quad U=\sum_j w_j j^4v_j,\quad
 \phi(\theta)=\mathbb E e^{i\theta(S-k)},\quad
 E(\theta)=\sum_j w_jv_j(1-\cos(j\theta)).
$$

In particular $V\ge k/2\ge16384$ since $v_j\ge p_j/2$. By Fourier inversion, the claimed difference of probabilities multiplied by $2\pi V^{3/2}$ is

$$
 I=\int_0^{\pi\sqrt V} 2V(1-\cos(x/\sqrt V))\Re\phi(x/\sqrt V)\,dx.
$$

Throughout $x=\theta\sqrt V$, and the absolute integrand is bounded by $x^2 e^{-E(\theta)}$: a centered factor has modulus squared $1-2v_j(1-\cos(j\theta))$. Moreover
$$
 E(\theta)\ge x^2/2-(U/V^2)x^4/24. \tag{1}
$$

We prove below two moment bounds
$$
 U/V^2\le .20,\qquad \max_j j^2v_j/V\le 1/32, \tag{2}
$$
and give a cutoff $0<\theta_0\le\pi$ for which
$$
 x_0=\theta_0\sqrt V\ge5,\qquad
 E(\theta)\ge .20x^2\quad(0\le\theta\le\theta_0),\qquad
 \int_{x_0}^{\pi\sqrt V} x^2 e^{-E(x/\sqrt V)}\,dx<.060. \tag{3}
$$

## 4. Why these constants suffice

For $x\le2.5$ put $\delta=x^2/32$. For a single centered summand $Y=j(B-p_j)$ with $B$ Bernoulli, its factor $\psi$ has real part at least $1-\delta/2$. Since $|\sin z-z|\le |z|^3/6$ and $\mathbb E|Y|^3\le j^3v_j$, the sum of the absolute arguments of all factors is at most

$$
 \frac{\theta^3\sum_j w_j j^3v_j}{6(1-\delta/2)}
 \le \frac{\sqrt{.20}\,x^3}{6(1-\delta/2)}.
$$

We used Cauchy–Schwarz and (2). This is less than $1.30<\pi/2$, so the real part is nonnegative. For $x\le1.8$ the same bound is below $.46$, giving cosine at least $.88$. Also $|\psi|^2=1-z$ with $0\le z\le j^2v_j\theta^2\le\delta$, so $\log(1-z)\ge-z/(1-\delta)$ gives
$$
 |\phi(\theta)|\ge e^{-x^2/(2(1-\delta))}\ge e^{-.56x^2}\quad(x\le1.8).
$$
Since $2V(1-\cos(x/\sqrt V))\ge .999x^2$ there, the contribution up to $2.5$ exceeds
$$
 .999\cdot .88\int_0^{1.8} x^2 e^{-.56x^2}\,dx
 >.999\cdot .88\cdot .73>.64 .
$$
The integral bound follows by integrating the degree-seven Taylor lower bound for $e^{-z}$ at $z=.56x^2$.

On $[2.5,3.45]$, $[3.45,4.5]$, $[4.5,5]$, and $[5,x_0]$ respectively, use $E\ge cx^2$ with $c=.40,.331,.29,.20$ by (1)–(3). At the four left endpoints $a$, integration by parts yields
$$
 \int_a^\infty x^2 e^{-cx^2}\,dx\le
 e^{-ca^2}\left(\frac a{2c}+\frac1{4c^2a}\right)
 < .308,\ .115,\ .024,\ .093
$$
respectively. Their sum is $.540$. Including the last integral in (3), the total possible negative contribution is below $.600$, proving $I>0$.

### A quantitative consequence

On the middle range $n\ge768$, $\min(k,d_n-k)>32768$, use symmetry to choose the smaller index when defining $u,V$. We have proved $I>.04$. Moreover,
$
 \Pr(S=k)\le \frac{1}{\pi\sqrt V}\left(\int_0^\infty e^{-.20x^2}\,dx+\frac{.060}{25}\right)
 <\frac{2}{\pi\sqrt V}
$
by (3), since the Gaussian integral is $\sqrt{5\pi}/2$. The central probability exceeds the arithmetic mean of its two neighbors by $I/(2\pi V^{3/2})$, hence by more than $1/(100V)$ times itself. AM–GM and the weight cancellation give
$
 \frac{a_{k-1}a_{k+1}}{a_k^2}<
 \left(1-\frac{1}{100V}\right)^2
 \le \left(1-\frac{1}{10n^3}\right)^2 .
$
Here the upper bound $V<.1n^3$ below uses only $v_j\le1/4$, so holds for every tilt.

## 5. Estimates on the scale of the largest coin

First suppose $un\le4$, including $u=0$. The first three layers have $v_j$ at least $.017,.104,.196$ respectively, since $v(z)=e^z/(1+e^z)^2$ decreases on $z\ge0$ and takes values above these at $4,2,1$. Each layer means one copy of each coin up to its floor. Thus
$$
 8n^2 \le \frac{.017n^3+.104(n/2-1)^3+.196(n/4-1)^3}3
 \le V\le \frac{2 n^3}{21}+\frac{n^2}6+\frac n{12}<.1n^3 .
$$
The upper bound follows by summing $(z^3/3+z^2/2+z/6)/4$ at $z=n/2^s$. Therefore $U/V^2\le n^2/V$ and $\max j^2v_j/V\le n^2/(4V)$ prove (2). Set $\theta_0=\pi/n$. Then $x_0\ge\pi\sqrt8>5$ and $1-\cos z\ge2z^2/\pi^2$ on $[0,\pi]$ gives the second bound of (3).

For any real $z\ge0$ and $0<\theta\le\pi$, put
$$
 B(z,\theta)=\sum_{1\le j\le \lfloor z\rfloor}(1-\cos(j\theta))
 =\lfloor z\rfloor+\tfrac12-\frac{\sin((\lfloor z\rfloor+1/2)\theta)}{2\sin(\theta/2)}.
$$
Thus $\lfloor z\rfloor\ge z-1$ gives $B(z,\theta)\ge z-\tfrac12-1/(2\sin(\theta/2))$ for $0<\theta\le\pi$. On $[\pi/n,6\pi/n]$, $\sin(\theta/2)\ge .99\theta/2$, and hence $B(n,\theta)\ge .677 n$, $B(n/2,\theta)\ge .177n$. The first two layers give $E\ge .029n$. On $[6\pi/n,\pi]$, use $1/(2\sin(\theta/2))\le\pi/(2\theta)\le n/12$ and the first three layers to get $E\ge .09n$. Thus the last integral in (3) is at most
$$
 \tfrac13(6\pi)^3(.1n)^{3/2}e^{-.029n}
 +\tfrac13\pi^3(.1n^3)^{3/2}e^{-.09n}<.001,
$$
by evaluation at $n=768$, since each term decreases thereafter.

## 6. A bound independent of the number of large coins

For the rest of the proof $un>4$. Write $m=1/u$ (a positive real number), $q=e^{-u}$. Extend $w_j$ by zero for $j>n$. Then
$$
 \frac{U}{V} \le
 \frac{\sum_{j\ge1}j^4v_j}{\sum_{j\ge1}j^2v_j}
 \le\frac43\left(1+\frac{12q}{(1-q)^2}\right)
 \le\frac43+16m^2 .\tag{4}
$$
For the first inequality, under weights $j^2v_j$, the increasing sequence $j^2$ and decreasing sequence $w_j$ have nonpositive covariance (pair the differences); all sums converge absolutely. For the second use $q^j-2q^{2j}\le v_j\le q^j$ and
$$
 \frac{\sum j^2 q^{2j}}{\sum j^2 q^j}
 =\frac{q(1+q^2)}{(1+q)^4}\le\tfrac18,
 \qquad
 \frac{\sum j^4 q^j}{\sum j^2 q^j}=1+\frac{12q}{(1-q)^2}.
$$
The displayed inequality is $(1-q)^4\ge0$ after rearrangement. The sum identities follow by repeated application of $q\,d/dq$ to the geometric series. The last bound in (4) follows from $2\sinh(u/2)\ge u$. Also
$$
 \max_j j^2v_j\le m^2\max_{z>0} z^2e^{-z}< .55m^2 .\tag{5}
$$

For $m<10$, (2) is immediate from (4), (5) and $V\ge16384$. In all cases of Sections 6 and 7 we choose $\theta_0=.64/\max(1,m)$. Then (1) and (4) give
$$
 E(\theta)\ge x^2(1/2-(4/3+16)\cdot .64^2/24)>.20x^2
$$
for $0<\theta\le\theta_0$; at zero the non-strict inequality holds. Clearly $x_0\ge5$ when $m<10$.

If $m<1$, put $J=w_1 v_1$. Then
$$
 k\le w_1\sum_{j\ge1}j q^j=J\left(\frac{1+q}{1-q}\right)^2<5J,\quad
 V\le w_1\sum_{j\ge1}j^2 q^j=J\left(\frac{1+q}{1-q}\right)^3<11J,
$$
since $q<1/e$. For $\theta\ge.64$, $E\ge J(1-\cos(.64))>.19J$. Thus the tail in (3) is at most
$\pi^3(11J)^{3/2} e^{-.19J}/3<.001$ using $J>K/5$. This completes this case.

## 7. The range $un>4$, $m\ge1$

Let $h=1+\lfloor\log_2(n/m)\rfloor\ge3$, $M=hm$, $W=V/m^2$. There are at least $h,h-1,h-2$ copies of every coin up to $m,2m,4m$, respectively. The first $h$ layers are each bounded above in their mean contribution by $\sum j q^j\le m^2$ and in their variance contribution by $\sum j^2 q^j\le (2m+1)m^2$, using $(1+q)/(1-q)\le1+2m$. The remaining layers have lengths less than $m,m/2,m/4,\dots$. Using $p_j\le1/2$, $v_j\le1/4$ and $\sum_{j\le z}j^2\le z^3$ for $z\ge1$ (zero below 1), we obtain
$$
 k\le hm^2+m^2/3+m/2,\qquad
 V\le h(2m+1)m^2+2m^3/7.
$$
Consequently
$$
\begin{array}{c|c|c}
 &\text{lower bound on } M&\text{upper bound on } W\\ \hline
 1\le m<10 &2457 &4M\\
 m\ge10 &290 &2.2M
\end{array}
$$
Indeed in the first row $k\le(h+1)m^2\le(4/3)Mm$. In the second, $k\le(h+.4)m^2$ gives $M\ge h\sqrt{K/(h+.4)}\ge3\sqrt{K/3.4}>290$.

For $m\ge10$ also $W\ge .34M$. Here are precise details of this bound and a truncated version. Divide $w_jv_j$ by $h$; on the four successive intervals cut out by $0,m,2m,3m,4m$ it is at least
$$
 b_1=.196,\quad b_2=.104\cdot 2/3,\quad
 b_3=.045/3,\quad b_4=.017/3,
$$
using $v(3)>.045$. With $s=3$ or $4$, write $c_i=b_i-b_{i+1}$ for $i<s$ and $c_s=b_s$. By expressing the step function as a sum of prefixes we get
$$
 \frac{\sum_{j\le sm} w_j v_j j^2}{m^2 M}
 \ge\frac13\sum_{i=1}^s c_i(i-.1)^3
 >\begin{cases}.276&s=3,\\ .34&s=4,\end{cases} \tag{6}
$$
since $\sum_{j\le im} j^2\ge(im-1)^3/3$. This establishes (2) by (4), (5), and also $x_0=.64\sqrt W\ge5$.

### 7.1. Bounds on five arcs

It remains to prove the last part of (3). Write $y=m\theta=x/\sqrt W$, so $y\ge.64$. All the following intervals are intersected with $[.64,\pi m]$; empty intervals are omitted. We claim
$$
\begin{array}{c|cc}
 y & E/M\ \text{at least, }m\ge10 & E/M\ \text{at least, }1\le m<10\\ \hline
 [.64,1]&.040&.010\\
 [1,2]&.055&.010\\
 [2,\pi]&.066&.010\\
 [\pi,4\pi]&.088&.010\\
 [4\pi,\pi m]&.160&.140
\end{array}\tag{7}
$$

For the first large-$m$ row take $z=j/m\le3$. Since $(1-\cos t)/t^2$ decreases for $0<t\le\pi$,
$$
 1-\cos(yz)\ge 1-\cos(.64z)\ge \frac{1-\cos(1.92)}9 z^2 > .148z^2.
$$
Use (6) with $s=3$. For row two use $z\le2$, whence $1-\cos(yz)\ge1-\cos z>.35z^2$ (the interval $[z,2z]$ lies in $[z,2\pi-z]$). The first $2m$ coins have $w_jv_j\ge .104(h-1)$, so this yields
$$
 E/M\ge .35\cdot .104\cdot(2/3)\cdot 1.9^3/3>.055.
$$
In row three use $z\le1$, hence $1-\cos(yz)\ge1-\cos(2z)>1.4z^2$, giving $E/M\ge1.4\cdot .196\cdot .9^3/3>.066$.

For $1\le m<10$, use $\sum_{j\le r}j^2\ge r^3/8$ for $r\ge1$; this follows by inserting $\lfloor r\rfloor$ in the sum formula and comparing with $(\lfloor r\rfloor+1)^3/8$. For $.64\le y\le2$, $z\le2$, one has $1-\cos(yz)\ge1-\cos(.64z)>.17z^2$ because $[.64z,2z]$ lies in $[.64z,2\pi-.64z]$. The first $2m$ coins give $E/M\ge.17\cdot .104\cdot(2/3)>.010$. For $2\le y\le\pi$, the first $m$ coins give $E/M\ge 1.4\cdot.196/8>.010$.

For both columns and $y\ge\pi$, the Dirichlet bound from Section 5 gives
$$
 E\ge .196 h B(m,\theta),\qquad
 B(m,\theta)\ge m-\tfrac12-\pi m/(2y).
$$
For $\pi\le y\le4\pi$ this is at least $.45m$ when $m\ge10$, and at least $m/4$ for $m\ge2$. If $1\le m<2$, the term $j=1$ alone is at least one because $\theta\ge\pi/m>\pi/2$. For the last row $m\ge4$ necessarily, and $B(m,\theta)\ge .875m-.5$, at least $.825m$ when $m\ge10$ and $.75m$ otherwise. These bounds prove (7).

### 7.2. Integrating the arc bounds

In the first column, integrate $x^2$ from zero to each upper endpoint times $\sqrt W$, thereby only enlarging each bound. For the final row the endpoint is $\pi m\sqrt W$ and we may use $m\le M$. Thus the last integral of (3) is at most
$$
 \frac{(2.2M)^{3/2}}{3}\big(
 e^{-.040M}+8e^{-.055M}+\pi^3e^{-.066M}+
 (4\pi)^3e^{-.088M}+(\pi M)^3e^{-.160M}
 \big)<.056 .
$$
Every term decreases for $M\ge290$ and substitution of 290 suffices. In the second column a bound is
$$
 \frac{(4M)^{3/2}}3\big((4\pi)^3e^{-.010M}+(\pi M)^3e^{-.140M}\big)<.015
$$
by the same argument at $M=2457$. This proves (3), finishing the proof.

## References

1. Cristina Ballantine, George Beck, Brooke Feigon, Kathrin Maurischat, [Reciprocals of subsum polynomials](https://doi.org/10.1007/s11139-026-01419-0), *The Ramanujan Journal* 70, 46 (2026). Conjecture 4, Proposition 3.8(a), Proposition 3.9.
2. Evan Chen, Ken Ono, Jujian Zhang, [Reciprocals of Partition Polynomials](https://arxiv.org/abs/2605.21718), Table 1, p. 6. The table lists Conjecture 4 as open. This is a record of the problem's status at that source, not evidence of priority.
3. Anish Lakkapragada, [BBFM conjectures on subsum polynomials](https://github.com/anish-lakkapragada/bbfm-conjectures/blob/78578a9d633703c71631c8865f0f1a8b365905a8/BBFM/Results.lean#L28-L52), Lean source at the commit dated September 18, 2026.
4. Thomas21070, [整数分拆子和多项式倒数和的分母对数凹性](https://github.com/Thomas21070/bbfm-proof/tree/6af6bc744ede3aefae25c2d748834b068b7e8a78), full-range computer-assisted manuscript and verification scripts, November 20, 2026. The prior claim is acknowledged here without a claim to have audited every part of that manuscript.

