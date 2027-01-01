# Proof of the exercise-law theorem

All filtrations may contain extra information. They satisfy the usual conditions, and martingales have càdlàg paths. Only one-time laws are prescribed. Write \(z^+=\max(z,0)\), and let \(\phi,\Phi\) denote the standard normal density and distribution function.

## Parameters

Section 8 establishes that the following equations have a unique solution \((a,b,c)\) in the closed cube of radius \(10^{-11}\) in the maximum norm centred at
\[
 (0.333018772666695,\ 1.372764011339297,\ 0.345949399965066).
\]
Put \(d=b-c,\ B=e^{-2cd}\Phi(d-c)\). The equations are
\[
 \Phi(-a)=B,\qquad
 \phi(a)-\phi(b)=\frac{B-\Phi(-b)}d+2(cB-\phi(b)),\qquad
 e^{(b^2-a^2)/2}=1+b(b-a).
\]
For \(0\le u\le a\), let \(v=\eta(u)\) be the unique root \(v>1\) of
\(e^{(v^2-u^2)/2}=1+v(v-u)\). Define
\[
 h(u)=2(\eta(u)+1/\eta(u)-u),\qquad
 t(u)=\exp\left(\int_u^a h(z)\,dz\right),\qquad S=t(0).
\]
Write \(u(t)\) for the inverse on \([1,S]\). The distribution function \(F\) on \([0,1]\), with remaining mass \(1/2\) at infinity, is specified by
\[
 F(t/S)=
 \begin{cases}
 0 &t=0,\\
 e^{-2cd}\Phi(d\sqrt t-c/\sqrt t)&0<t\le1,\\
 \Phi(-u(t))&1\le t\le S .
 \end{cases}
\]
Define
\[
 C=\frac12-\frac1S\left(\frac{\phi(a)-\phi(b)}{2d}
                         +\int_0^a t(u)\phi(u)\,du\right).
\]

## Gaussian problem

Let \(W_s\sim N(0,s)\) for every \(0\le s\le1\), with \(W\) a martingale. We maximise \(J=E[(1-\rho)^+]\) over these models and stopping times in \([0,1]\cup\{\infty\}\) such that almost surely \(W\) is nonpositive from any finite stop through time 1. Infinity earns zero. We will show that the maximum is \(C\), with a uniform bound of order \(\sqrt{C-J}\) on the discrepancy between the distribution function of \(\rho\) and \(F\).

We work in **loss** coordinates \(Y_t=-\sqrt S\,W_{t/S}\), on the time interval \([0,S]\). Thus positive values are favourable for a put. The exercise indicator \(H_t=1_{\{S\rho\le t\}}\) is increasing, and \(H_t=1\) implies \(Y_t\ge0\). The objective multiplied by \(S\) is \(\int_0^S E H_t\,dt\). We use \(p_t(y)=\phi(y/\sqrt t)/\sqrt t\) for \(t>0\), with law \(\delta_0\) at zero. A prime on a density denotes spatial differentiation. We use \(\partial_t p_t=p_t''/2\).

Here is the construction. Exercise adds mass from a moving upper tail \(y>R(t)\). As that tail moves right, leave behind the density it had when its edge passed each location. Eventually some of this density exceeds the available Gaussian density. Replace it on a single interval by the full Gaussian density, choosing the two endpoints to preserve mass and first moment. The right endpoint catches the tail edge at time 1. From then on, the exercised distribution is exactly a Gaussian tail with a decreasing lower endpoint. A convex function that is affine throughout the redistribution interval gives both optimality and a bound on the exercise-time error.

Section 8 gives the interval arithmetic for the root, for a sign test used in the construction and for the final decimal bounds. The program `sources/verify.py` carries it out. This part is independent of the probabilistic arguments.

## 1. The two boundaries and the early density

Write \(v=\eta(u)\), extending this definition to \(0\le u<1\). Subtract the logarithm of the right side of its equation from \((v^2-u^2)/2\). At \(v=1\) the difference is \(x-x^2/2-\log(1+x)<0\) for \(x=1-u>0\), by differentiation. Its derivative in \(v>1\) is
\((v-u)(v^2-1)/(1+v(v-u))>0\), and the difference tends to infinity. At \(v=1/u\) for \(u>0\) the difference is \((w-1/w)/2-\log w>0\) for \(w=1/u^2>1\). Consequently
\[
 j=\eta'(u)=\frac{uv-1}{v^2-1}<0,\qquad uv<1.
\]
In particular, \(\eta(a)=b\). Put
\[
 R(t)=\begin{cases} c+dt&0\le t\le1,\\
 \sqrt t\,\eta(u(t))&1\le t\le S,\end{cases}
 \qquad L(t)=\sqrt t\,u(t)\quad(1\le t\le S).
\]
Here \(R\) is increasing and \(R(t)>\sqrt t\), using \(4cd>1\) on the first interval. The line tangent to \(p_t\) at \(R(t)\) passes through \((L(t),p_t(L(t)))\) for \(t\ge1\). More generally the right tangency point corresponding to \(0\le x<\sqrt t\) is \(\sqrt t\,\eta(x/\sqrt t)\). For \(x<z\) up to and including this point the chord from \(x\) to \(z\) lies below \(p_t\) on \([x,z]\), strictly inside. Indeed \(p_t\) is strictly concave up to \(\sqrt t\) on the positive side, then strictly convex. For \(z>\sqrt t\) up to tangency, the tangent at \(z\) takes a value at \(x\) at least \(p_t(x)\), by the root test above. Thus the chord has slope at least \(p_t'(z)\), and the claim follows first on the convex part and then by concavity. The chord slope is strictly below \(p_t'(x)\).

For \(0<t\le1\) put
\[
 q(y)=
 \begin{cases}
 0&y\le c,\\
 p_{(y-c)/d}(y)&y>c,
 \end{cases}
 \qquad D_t(y)=p_t(y)-q(y),\quad 0\le y\le R(t).
\]
The tentative exercised density on \(y>0\) is \(q\) up to \(R(t)\), then \(p_t\). Its time derivative is the nonnegative entry density
\[
 J_t(y)=1_{\{y>R(t)\}}\,p_t''(y)/2,
 \tag{1}
\]
since the two values agree at the edge. Use (1) also for \(1<t\le S\). Define
\[
 M(t,x)=\int_x^{R(t)}D_t(y)\,dy,\qquad
 Q(t,x)=\int_x^{R(t)}(y-x)D_t(y)\,dy .
\]
For \(0<t\le1\), writing \(z=d\sqrt t+c/\sqrt t,\ w=d\sqrt t-c/\sqrt t,\ B_t=e^{-2cd}\Phi(w)\), we have
\[
 P_t:=\int_c^{R(t)}q=B_t-\Phi(-z),\qquad
 N_t:=\int_c^{R(t)} yq(y)\,dy=P_t/d+2(c B_t-\sqrt t\,\phi(z)).
 \tag{2}
\]
Indeed \(\phi(z)=e^{-2cd}\phi(w)\). Differentiation gives \(B_t'=R(t)p_t(R(t))/(2t)\), \(P_t'=d p_t(R(t))\), \(N_t'=R(t)P_t'\), with zero limits at 0. The three root equations are precisely
\[
 M(1,a)=Q(1,a)=0,\qquad b=\eta(a),
 \tag{3}
\]
since \(a<c\).

### The sign tests

For each \(t\), the set \(D_t<0\) in \((0,R(t))\) is empty or one interval \((l_t,r_t)\) with \(c<l_t<r_t<\sqrt t\). Indeed for \(y=c+dtw,\ 0<w<1\), negativity means
\[
 c/\sqrt t+d\sqrt t\,w<f(w),\qquad
 f(w)=\sqrt{-w\log w/(1-w)}.
\]
This is strictly concave, since \(f^2=\int_0^1 w/(w+(1-w)s)\,ds\) is strictly concave, and \(f\) has endpoint values 0 and 1. The line exceeds \(f\) at both endpoints. Negativity persists for larger \(t\le1\) at the same \(y\), since \(y<\sqrt t\) and \(p_t(y)\) is then decreasing. For \(t\le0.4\) the tangent to \(f\) at \(1/3\) lies strictly below the line at both ends. Its values are below 0.524 and 1.180 respectively (substitute \(1.0986<\log 3<1.0987\), obtained by the series \(2\sum_{j\ge0}2^{-2j-1}/(2j+1)\)). The line's endpoint values exceed 0.546 and 1.19 respectively. At time 1 negativity must occur by (3) and positivity near \(a\).

We need room for the redistribution on both sides of the deficit. We prove
\[
 \int_0^x D_t(y)\,dy>0\quad(0<x\le R(t)),\qquad
 Q(t,x)>0\quad(0\le x<R(t),\ 0<t<1).
 \tag{4}
\]
For the first, the Gaussian integral from 0 to \(x\) is smallest at time 1. For \(x\le c\) the claim is immediate, and on \([c,0.6],[0.6,0.8],[0.8,b]\) use the Gaussian integral at the left endpoint and the integral of \(q\) at the right, as checked in Section 8.

For the second, fix \(x\) and use the time interval where \(R(t)\ge x,\ 0.4\le t\le1\). At its start \(Q\ge0\). At time 1 it is also nonnegative. In fact \(D_1\) has signs \(+,-,+\) and zero mass and first moment on \([a,b]\). On the left positive piece within this interval \(Q(1,x)=\int_a^x(x-y)D_1(y)\,dy\ge0\), on the right use its definition, and between them use concavity. For \(x<a\) use (3) and \(q=0\) there. An interior nonpositive minimum with \(x<R(t)\) must satisfy
\[
 2Q_t(t,x)=p_t(x)-p_t(R(t))-p_t'(R(t))(x-R(t))=0.
 \tag{5}
\]
Here and below subscripts on \(Q,M\) denote partial derivatives. This follows from the heat equation and \(D_t(R(t))=0\). The only possible such \(x\) is
\[
 x_0(t)=\sqrt t\,\eta^{-1}(R(t)/\sqrt t).
\]
On \([0.4,1]\) the ratio is increasing from above 1 up to \(b\), so this inverse exists. Section 8 certifies \(Q(t,x_0(t))>0\) for \(0.4\le t<1\). This excludes even an interior zero minimum. For \(t\le0.4\) strict positivity follows directly from the tangent bound. This proves (4).

## 2. The redistribution interval

For each \(t<1\) with a deficit interval \((l_t,r_t)\), there is exactly one pair
\[
 0<A(t)<l_t<r_t<B(t)<R(t),\qquad
 \int_{A(t)}^{B(t)}(1,y)D_t(y)\,dy=(0,0).
 \tag{6}
\]
To see this, distribute the required positive mass \(-\int_{l_t}^{r_t}D_t\) between an interval immediately to the left and one immediately to the right. The left can supply all of it by (4). Starting with all on the left gives strictly negative signed first moment. Increasing the right contribution strictly increases the moment, continuously. If the right supplies all, the moment is positive. If the right runs out at \(R(t)\) first, the moment equals \(Q(t,A)>0\) for the then balanced left endpoint \(A\). This proves (6). At \(t=1\) the same argument with (3) gives exactly \(A(1)=a,\ B(1)=b\), allowing the right endpoint to equal \(R(1)\).

During the open interval of deficit times below 1, the endpoints are continuously differentiable by (6), since both endpoint densities \(D_t\) are positive and the endpoints distinct. They converge to \(a,b\) at 1 by compactness, continuity and uniqueness of the balanced pair containing the deficit. At first appearance of the deficit they coalesce at a point strictly below \(\sqrt t\). Indeed concavity of \(f\) gives a unique interior contact, and the positive masses in (6) tend to zero. No subinterval of positive length can have zero integral of the nonnegative \(D_t\) at contact.

Write \(m_{\rm ch}=(p_t(B)-p_t(A))/(B-A)\). Differentiation of (6), using the affine tests \(B-y,y-A\) at the current endpoints and the heat equation, gives
\[
 -A'D_t(A)=(p_t'(A)-m_{\rm ch})/2,\qquad
 B'D_t(B)=(m_{\rm ch}-p_t'(B))/2 .
 \tag{7}
\]
In particular \(B<\sqrt t\,\eta(A/\sqrt t)\) until time 1. This holds initially by coalescence. Before a first equality, the chord test gives \(A'<0,\ B'>0\). At an interior first equality \(B'=0,\ A'<0\), whereas the derivative of \(\sqrt t\,\eta(A/\sqrt t)\) is strictly positive, precluding contact from below. Thus the intervals expand throughout this phase.

Let \(\alpha_t\) denote the following finite measures on the loss axis, all zero on the negative half-line. Take \(\alpha_0=0\).
* For \(0<t\le1\), start with the tentative density of Section 1 and replace it on \([A,B]\) by \(p_t\) whenever a deficit occurs.
* For \(1\le t\le S\) use \(1_{\{y>L(t)\}}p_t(y)\).

The two definitions agree at 1 by \(a<c\) and (3). Always \(0\le\alpha_t\le p_t\,dy\) for \(t>0\). Their masses are \(m_*(t)=F(t/S)\) by (2), (6) and the tail definition.

Let \(U_t\) be zero off the redistribution interval, and zero everywhere when that interval is absent. Within it, let \(U_t\) be half the difference between \(p_t\) and its chord. For \(t\ge1\) use \([L(t),R(t)]\) as the interval, with chord the tangent at \(R(t)\). We have
\[
 0\le U_t(y)\le p_t(y)/2,\qquad
 \partial_t\alpha_t=J_t\,dy+\partial_{yy} U_t.
 \tag{8}
\]
The bounds use positivity of the chord and the chord test. For the identity before 1, the interior second derivative is \(p_t''/2\), and the two endpoint atoms of the second derivative are exactly (7). After 1 the right atom is zero. For the left, using \(tu'=-1/h(u)\) and the tangent equation gives
\[
 L'=\frac{u-2/h(u)}{2\sqrt t}
    =\frac{p_t'(R)-p_t'(L)}{2p_t(L)}<0,
\]
where \(u-2/h=(v-u)(uv-1)/(1+v(v-u))\). This proves (8) also after 1. The identity holds integrated across the junctions by continuity of the measures, including their first moments. More explicitly, one may test against smooth compactly supported functions on each open phase and pass to its endpoints since \(U_t\) has bounded spatial integral and \(J_t\) is integrable with weight \(1+y\) (near zero \(R\ge c\)). Affine tests then follow by cutoff. For any strike \(k\), using smooth approximations to \((y-k)^+\) gives
\[
 C_{\alpha_v}(k)-C_{\alpha_s}(k)
 = C_{\int_s^v J_z\,dz}(k)+\int_s^v U_z(k)\,dz,\quad
 C_\nu(k)=\int(y-k)^+\,d\nu(y).
 \tag{9}
\]
Here densities also denote their measures, and \(p_z/2\le \phi(0)/(2\sqrt z)\) permits dominated convergence. In particular \(m_*'(t)=\int J_t= -p_t'(R(t))/2\), a bounded continuous rate with limit 0 at zero and strictly positive for \(t>0\).

## 3. Realising the prescribed exercise

We detail the passage from (9) to a true martingale. Use nested partitions of \([0,S]\) obtained by bisecting \([0,1]\) and \([1,S]\) repeatedly. On each step \([s,v]\), the desired arrival law of previously exercised paths is
\[
 \beta=\alpha_v-\int_s^v J_z\,dz .
\]
It is nonnegative on all sufficiently fine partitions. Before 1 the tentative density at \(v\) equals the integral of entries from 0 to \(v\), by (1). On the replacement interval the density is \(p_v\), uniformly positive on the compact range \(0.4\le v\le1,\ 0\le y\le b\), and the subtracted density is uniformly small for small mesh there (one can take \(s\ge0.3\)). After 1 all entries are above \(R(s)\ge b>L(v)\). For \(y>R(v)\) the subtraction leaves \(p_s(y)\), and between \(R(s)\) and \(R(v)\) the same compactness argument works.

Write \(\mu_t\) for the full Gaussian law. The measures \(\alpha_s,\beta\) have equal mass and first moment by (8). Their call increments lie between zero and the full call increments by (8)–(9) and \(\partial_t C_{\mu_t}(k)=p_t(k)/2\). Hence both
\[
 \alpha_s\le_{\rm cx}\beta,\qquad
 \mu_s-\alpha_s\le_{\rm cx}\mu_v-\beta
\]
hold in convex order. Indeed with equality of mass and first moment the call tests suffice by piecewise linear approximation of convex functions. We use [Strassen's martingale coupling theorem](https://arxiv.org/abs/1404.0999) for two real laws in convex order, normalising each nonzero pair and skipping zero masses. Couple the two groups separately, using conditional kernels given current state and group. In the second arriving group mark a fraction \(d(\alpha_v-\beta)/d(\mu_v-\beta)\) as exercised according to the arriving state. Retain all previous marks. This gives a martingale for the joint history with increasing binary indicator \(H\), and joint exercised law \(\alpha\) at each node.

For clarity, the same limit construction will apply to other full laws with continuous second moments and weakly continuous dependence on time. On the countable union of nodes take a subsequence with joint convergence on each finite set by tightness and diagonal extraction, using the consistent laws on the countable product. The martingale identities for increments tested against bounded continuous functions of finite past coordinates pass to the limit by the uniform second moment bound. A monotone class argument gives the identities for the whole past. The order of the marks and the support constraint on marked states persist. The martingale on this dense set has all one-sided limits simultaneously almost surely by Doob's upcrossing and maximal inequalities on the nested grids. Take right limits, keeping the terminal pair. At each node the real coordinate is unchanged almost surely since the expected squared increment is the difference of second moments. The marks likewise agree there since their probabilities are continuous in time. The resulting processes are càdlàg, with the prescribed marginal laws by continuity. Take the intersection of completed node histories strictly to the right, retaining the completed full history at the endpoint. Both coordinates are adapted, and the martingale identities hold by testing events in this intersection at decreasing sequences of nodes, using \(L^1\) convergence. Thus usual conditions hold. Marked paths are nonnegative in loss coordinates simultaneously from the first mark by right continuity. The first mark, or infinity if none, is a stopping time. Scaling back gives an admissible pair with distribution \(F\). In particular this is a construction of an optimiser once the upper bound is proved.

## 4. A supporting convex function

On the late phase \(R'\) is positive and strictly decreasing, with \(R'(1+)<d\). Here are bounds verifying this. For \(0\le u\le a\), \(1.37<v<1.59\) by monotonicity, the root box and substitution at \(u=0\). Put
\[
 q_1=v/2-j/h,\qquad R'=q_1/\sqrt t,\qquad
 j'=(v+uj-2vj^2)/(v^2-1).
\]
We have \(h>3.3,\ h'=2(j(1-v^{-2})-1)<0,\ j'\le v/(v^2-1)<1.6\). Thus
\(q_1'+h q_1/2=hv/4-j'/h+jh'/h^2>0\), proving the decrease since \(u\) decreases. At \(u=a\), \(v=b,\ |j|<0.62\), so \(q_1<0.88<d\).

Let \(\lambda=1/d\) through time 1 and solve thereafter
\[
 \lambda'=\frac{1-\lambda R'}{R-L}.
 \tag{10}
\]
The denominator stays positive, so there is a unique solution. It is increasing after 1 because it starts below the increasing \(1/R'\) and cannot touch it from below (at contact its derivative would vanish). Define \(\psi\) by
\[
 \psi(L(t))=t-\lambda(t)(R(t)-L(t))\quad(1\le t\le S).
\]
On \([0,a]\) this gives \(\psi'(L(t))=\lambda(t)\) by (10). Extend by \(\psi(y)=(y-c)/d\) for \(y\ge a\) and by the tangent at 0 for \(y<0\). This is an increasing concave \(C^1\) function with \(\psi(a)<0\).

Define \(V\) for every real \(y\) by
\[
 V(t,y)=
 \begin{cases}
 (t-\psi(y))^+ & t\le1,\\
 t-\psi(y)&t\ge1,\ y\le L(t),\\
 \lambda(t)(R(t)-y)^+&t\ge1,\ y\ge L(t).
 \end{cases}
\]
For fixed \(t\) this function is convex and nonnegative. Values and slopes match at \(L\), and values agree at the switch. It is uniformly Lipschitz in \(y\) and \(t\) separately. At each time it is affine throughout the redistribution interval and zero for \(y\ge R(t)\). Its curvature at \(R(t)\) has mass \(\lambda(t)\), so subtracting \(\lambda(t)(y-R(t))^+\) leaves a convex function. Write \(g=1-\partial_t V\) away from the interfaces. It is 1 above \(R\), zero below \(R\) before the switch, and on the late phase zero below \(L\) and \(\lambda'(t)(y-L(t))\) between \(L\) and \(R\). In particular \(0\le g\le1\), it vanishes for \(y<0\), and is nondecreasing in \(y\). Values on interfaces may be taken by right limits in space, with arbitrary choice of phase at time 1.

For any square-integrable càdlàg martingale \(Y\) with the Gaussian or rescaled lognormal marginals used here, let \(H\) be any adapted increasing càdlàg binary mark. Set \(m(t)=E H_t\) and
\[
 n(t)=\Pr(H_t=0,\ Y_t>R(t)).
\]
For a partition \(\pi\) with steps \([s,v]\) define the nonnegative quantities
\[
 Z_{sv}=E[H_s((Y_v-R(s))^+-(Y_s-R(s))^+)].
\]
By conditional Jensen and the curvature at \(R(s)\), the increase in expected marked \(V\) on this step is at least
\[
 d^{-1}Z_{sv}+E[H_s(V(v,Y_v)-V(s,Y_v))].
\]
New marks only add nonnegative value. Sum over a partition of the whole horizon and let its mesh tend to zero. The time changes converge in sum to \(\int_0^S E[H_t(1-g(t,Y_t))]\,dt\). Indeed almost every time is a continuity time of both paths, and the interfaces have zero time-probability measure by the atomless laws at positive times. The integrands are bounded. Using \(g=1\) on the upper tail gives, along any such sequence,
\[
 \int_0^S m(t)\,dt+\int_0^S n(t)\,dt
       +d^{-1}\limsup_{\pi}\sum Z_{sv}
 \le E[H_S V(S,Y_S)]+\int_0^S E g(t,Y_t)\,dt .
 \tag{11}
\]

For Gaussian admissible marks, the terminal term is bounded by \(\int_0^\infty V(S,y)p_S(y)\,dy\). Denote the resulting full right side by \(D_*\). The constructed measures satisfy
\[
 \frac{d}{dt}\int V(t,y)\,d\alpha_t(y)
   =\int (1-g(t,y))\,d\alpha_t(y).
\]
Indeed the new entries in (8) see zero value, and the signed redistribution derivative has zero mass and first moment and is supported on the interval where \(V\) is affine. This also follows by differentiating the piecewise integrals, using (7) and the late endpoint identity, with continuity at the phase boundaries. The right side is bounded and the equality therefore integrates across the boundaries. The entire positive Gaussian half is marked at \(S\), and \(\alpha_t\) equals the full density wherever \(g>0\) up to null sets. Hence
\[
 D_*=\int_0^S m_*(t)\,dt .
 \tag{12}
\]
This proves optimality. To compute the value, integration by parts using (2) gives \(\int_0^1 B_t\,dt=B_1-N_1/(2d)\). On the late phase the integral is \(S/2-\Phi(-a)-\int_0^a t(u)\phi(u)\,du\). Since \(B_1=\Phi(-a)\) and \(N_1=\phi(a)-\phi(b)\), (12) is exactly \(SC\).

## 5. A quantitative consequence of the upper bound

We give an estimate which will apply to both families of marginals. Write \(\nu_t\) for the law of \(Y_t\), \(P(t,k)=\partial_t C_{\nu_t}(k)\). For \(k\) in the compact interval \([c,R(S)+1]\) suppose \(P\) is continuous down to time zero and
\[
 \left|\frac{P(t,R(t))-P(t,R(t)+z)}z-m_*'(t)\right|
 \le C_0(z+\epsilon),\qquad 0<z\le1.
 \tag{13}
\]
This holds in the Gaussian case with \(\epsilon=0\), by \(P=p_t/2\), the expression for \(m_*'\) and the uniform boundedness of spatial derivatives up to order two on this compact set away from zero. Assume further, for some \(0<\Delta\le1\) with \(\epsilon\le\sqrt\Delta\), that
\[
 \int_0^S n(t)\,dt+\limsup_\pi\sum Z_{sv}\le C_0\Delta,
 \qquad m(S)+n(S)\le 1/2+C_0\sqrt\Delta .
 \tag{14}
\]
The first bound is for every sequence of vanishing meshes. Constants in this section may depend on \(C_0\) and the fixed curves.

For a capped call \(f_k(y)=(y-k)^+-(y-k-z)^+\), the increase in its marked expectation from \(s\) to \(v\) at \(k=R(s)\) is at most \(Z_{sv}+z(m(v)-m(s))\). This uses Jensen for the old marks at the second strike. Put \(B(t,k)=E[(1-H_t)f_k(Y_t)]\). On a partition of any subinterval \([l,h]\), the sum of unmarked changes at the same left strikes satisfies
\[
 \sum [B(v,R(s))-B(s,R(s))]
 \le z n(h)+\sum (R(v)-R(s))\Pr(H_v=0,\ Y_v>R(s)).
 \tag{15}
\]
Indeed telescope first at the moving endpoints, then use the Lipschitz bound for the strike shift and the fact that both capped calls vanish below the lower strike. The last sum tends to \(\int_l^h R'(t)n(t)\,dt\), by right continuity, boundedness of \(R'\), and absence of mass on the interface almost everywhere. Extend the partitions to the whole horizon when applying (14), since all \(Z_{sv}\ge0\).

Adding marked and unmarked changes gives the full capped-call changes. Their sum divided by \(z\) converges by continuity of \(P\) to the integral of the quotient in (13). Consequently
\[
 m(h)-m(l)\ \ge\ m_*(h)-m_*(l)-n(h)
                     -C_2(z+\epsilon+\Delta/z).
 \tag{16}
\]
Take \(z=\sqrt\Delta\). Setting \(h=S\) and using \(m_*(S)=1/2\) gives \(m(l)\le m_*(l)+O(\sqrt\Delta)\) uniformly, including the endpoint by (14). In the other direction take \(l=0\) and average the lower bound for \(m(h)\) over the interval of length \(\sqrt\Delta\) preceding a given time. Monotonicity of \(m\), Lipschitz continuity of \(m_*\), and the integral bound on \(n\) give \(m(t)\ge m_*(t)-O(\sqrt\Delta)\). For \(t<\sqrt\Delta\) use \(m_*(0)=0\). Thus
\[
 \|m-m_*\|_\infty\le C_3\sqrt\Delta .
 \tag{17}
\]

For Gaussian admissible marks (11)–(12) give (14) with \(\Delta=C-J\), since the two terminal events counted by \(m(S)+n(S)\) are disjoint subsets of \(Y_S\ge0\). Use arbitrary positive \(\Delta\downarrow0\) for zero gap. Scaling back proves the first stability assertion. To see sharpness, take the constructed optimiser and fix \(s_0\in(0,1)\). Postpone every stop in \([s_0,s_0+h)\) to \(s_0+h\), leaving other times unchanged. This is still an admissible stopping time, by monotone delay and the pathwise sign condition. Since \(F'\) is continuous and positive there, the supremum discrepancy is of order \(h\) and the reward loss \(\int_{s_0}^{s_0+h}(F(s)-F(s_0))\,ds\) is of order \(h^2\). This excludes all larger exponents.

## 6. The upper estimate with exact lognormal marginals

Fix any \(r,\sigma,K>0\). For each \(T>0\), take all nonnegative martingales \(X\) on \([0,T]\) with \(X_0=K\) and
\(X_t\sim K\exp(\sigma\sqrt t Z-\sigma^2t/2)\) for every \(t\), where \(Z\sim N(0,1)\). For any stopping time \(0\le\tau\le T\) set
\[
 G_T=E[(Ke^{-r\tau}-X_\tau)^+]-E[(Ke^{-rT}-X_T)^+],\qquad
 e_{\rm high}(T)=\sup_{X,\tau}G_T.
\]
Count only strictly in-the-money exercises before maturity, with
\[
 F_T(s)=\Pr(\tau\le Ts,\ \tau<T,\ X_\tau<Ke^{-r\tau}),\quad 0\le s\le1.
\]
We will show that the upper premium divided by \(rKT\) differs from \(C\) by \(O(\sqrt T)\), and that \(\|F_T-F\|_\infty=O(\sqrt{(e_{\rm high}-G_T)/(rKT)+\sqrt T})\), uniformly in models and stops for small \(T\). Set
\[
 \epsilon=\sigma\sqrt{T/S},\qquad
 Y_t=(1-X_{Tt/S}/K)/\epsilon,\qquad
 H_t=1_{\{\tau\le Tt/S,\ \tau<T,\ X_\tau<Ke^{-r\tau}\}}.
\]
This is an adapted right-continuous mark and \(m(t)=F_T(t/S)\). Replacing all other stops by maturity can only improve the reward. Conditional put-call parity and optional sampling on the marked event give
\[
 \frac{S G_T}{rKT}
 \le \int_0^S m(t)\,dt-\frac{S\epsilon}{rT}E[H_S Y_S^-],
 \quad y^-=\max(-y,0),
 \tag{18}
\]
since \(e^{-r\tau}-e^{-rT}\le r(T-\tau)\) and \((X_T/K-e^{-rT})^+\ge\epsilon Y_S^-\). The martingale is closed by \(X_T\), and the in-the-money event at \(\tau<T\) is measurable at \(\tau\).

Here are the estimates on the full laws needed for (11) and (13). At \(y<1/\epsilon\) their upper tail and density at \(t>0\) are
\[
 \Phi\left(\frac{-L_\epsilon(y)+\epsilon t/2}{\sqrt t}\right),
 \qquad p^\epsilon_t(y)=
 \frac{\phi((L_\epsilon(y)-\epsilon t/2)/\sqrt t)}
      {\sqrt t(1-\epsilon y)},\qquad
 L_\epsilon(y)=-\log(1-\epsilon y)/\epsilon .
 \tag{19}
\]
Both vanish beyond the upper support. For \(y\ge0\) the tails differ from the Gaussian ones uniformly by \(O(\epsilon)\). The shift \(\epsilon\sqrt t/2\) costs this much, and for \(\epsilon y\le1/2\) the other change is bounded by
\(C_4\epsilon y^2\phi(y/\sqrt t)/\sqrt t=O(\epsilon)\), since \(0\le L_\epsilon(y)-y\le C_4\epsilon y^2\). For \(\epsilon y>1/2\) use the Gaussian tail bound after removing the shift. Thus expectations of \(g(t,\cdot)\) differ by \(O(\epsilon)\), using its monotonicity and variation at most one. This estimate also applies to the bounded function \(1_{y\ge0}V(S,y)\) of bounded variation with support in \([0,R(S)]\), by integration against the tail.

Differentiating the lognormal call in loss coordinates gives
\[
 P(t,k)=\tfrac12(1-\epsilon k)^2p^\epsilon_t(k).
 \tag{20}
\]
For instance this follows by writing the call as a put on the mean-one exponential with strike \(1-\epsilon k\), divided by \(\epsilon\), integrating its Gaussian density and differentiating. Explicitly the put at strike \(b_0>0\) is \(b_0\Phi(D)-\Phi(D-\epsilon\sqrt t)\), \(D=(\log b_0+\epsilon^2t/2)/(\epsilon\sqrt t)\), with \(\phi(D-\epsilon\sqrt t)=b_0\phi(D)\). On \([c,R(S)+1]\), for small enough \(\epsilon\) the difference of the first spatial derivatives of (20) and \(p_t/2\) is uniformly \(O(\epsilon)\). Indeed \(L_\epsilon(k)=\int_0^k(1-\epsilon x)^{-1}dx\) and its required derivatives in \(k,\epsilon\) are bounded there. Differentiating (20) once in each variable produces terms bounded by a constant times a polynomial in \(1/\sqrt t\) times \(\exp(-c^2/(8t))\) since \(L_\epsilon(k)-\epsilon t/2\ge c/2\). This also gives the zero-time continuity used in (13). The mean value theorem proves (13).

On \(y<0\), \(V(S,y)=\lambda(S)(R(S)-y)\). Thus the positive part of \(V(S,y)-S\epsilon y^-/(rT)\) there is bounded and supported in \([-C_5\epsilon,0]\) for small \(T\). Its expectation is \(O(\epsilon)\) by (19). Combining (11), (12) and (18) gives
\[
 \frac{S G_T}{rKT}+\int n(t)\,dt
        +d^{-1}\limsup_\pi\sum Z_{sv}
 \le SC+O(\epsilon).
 \tag{21}
\]
In particular the upper error in the theorem is \(O(\sqrt T)\).

## 7. Lower estimate without changing any full marginal

Use the construction of Sections 1–3, transferring only the marked measures on each partition. For measures supported on \(y\ge0\) define \(\mathcal T\) by weighting with \(q_0(1+\epsilon y)\) and mapping \(y\) to \(z=y/(1+\epsilon y)\), where \(q_0=e^{-10\sqrt S\,\epsilon}\). This is a positive linear map. Total mass and first moment become \(q_0(m+\epsilon m_1)\) and \(q_0m_1\) for original mass \(m\) and first moment \(m_1\). At strike \(z=y/(1+\epsilon y)\), the call becomes \(q_0 C_\nu(y)/(1+\epsilon y)\), by direct substitution. Thus convex order is preserved for equal-mass, equal-moment pairs, with call increments zero outside \([0,1/\epsilon]\).

For \(l=\log(1+\epsilon y)/\epsilon\), put
\[
 D=\frac{l^2-y^2}{2t}-\frac{\epsilon l}{2}+\frac{\epsilon^2 t}{8}.
\]
The ratio of the transformed positive Gaussian density to (19) at \(z\) is \(q_0(1+\epsilon y)^2 e^D\), by the Jacobian. The ratio of \(q_0 p_t(y)/(2(1+\epsilon y))\) to (20) at \(z\) is \(q_0 e^D\). Both are at most 1 for \(0<t\le S,\ 0<\epsilon\le1/\sqrt S\). In fact for \(Y=y/\sqrt S\) we have
\[
 \frac{2\log(1+\epsilon y)+D}{\epsilon\sqrt S}
 \le 2Y-\frac{Y^3}{4(1+Y)}+\frac18\le 9,
\]
using \(y-l=\int_0^y \epsilon x/(1+\epsilon x)\,dx\ge\epsilon y^2/(2(1+\epsilon y))\) and splitting at \(Y=1\) (above 1 use \(2Y-Y^2/8\)). The weight gives the stated domination by subtracting \(10\sqrt S\,\epsilon\) in the logarithm.

For each step, transfer \(\alpha_s,\beta,\alpha_v\) with this same map. The density comparison ensures domination by the exact rescaled lognormal laws, and the call comparison integrated over the step bounds the old marked call increases by the full lognormal increases. All hypotheses of the two couplings in Section 3 thus hold, including positivity of the new entries by linearity. The same dense limit gives a martingale with all marginals (19) and marked laws \(\mathcal T\alpha_t\). Their masses are continuous by (8) and the first-moment identity. Full second moments are \((e^{\epsilon^2t}-1)/\epsilon^2\). Undoing the affine rescaling gives a nonnegative stock by the dense support condition and right continuity.

Exercise at the first mark before \(S\) in original time units and otherwise at maturity. By parity, using intrinsic value at least the signed payoff at exercise, the gain divided by \(rKT/S\) is bounded below by
\[
 e^{-rT}\int_0^S(\mathcal T\alpha_t)(\mathbb R)\,dt
   -\frac S{rT} E[H_S(X_T/K-e^{-rT})^+] .
\]
The marked terminal stock is at most \(K\), so the last term is at most \(S\Pr(0\le Y_S\le (1-e^{-rT})/\epsilon)=O(\epsilon)\) by (19). The integral is at least \(q_0SC\). This proves the matching lower error bound.

Finally take \(\Delta=(e_{\rm high}-G_T)/(rKT)+\sqrt T\). Large \(\Delta\) is trivial for the distribution estimate. For small \(\Delta\), the lower bound just proved ensures \(G_T\ge0\), and (21) gives the first inequality in (14). By (18), \(E[H_S Y_S^-]=O(\epsilon)\). Therefore
\[
 m(S)+n(S)\le\Pr(Y_S\ge-\sqrt\epsilon)
                 +E[H_S Y_S^-]/\sqrt\epsilon
 \le 1/2+O(\sqrt\epsilon)
\]
by (19). This proves the second inequality in (14) as \(\epsilon=O(\Delta)\). For sufficiently small \(T\), \(\epsilon\le\sqrt\Delta\). Equation (17) proves the asserted uniform bound.

## 8. Finite arithmetic and reproducibility

This section specifies the computer-assisted inequalities in the proof. The accompanying standalone `verify.py` implements them. Neither the model construction nor the stability estimates require numerical optimisation.

### Enclosures

All interval endpoints are integers in units \(10^{-34}\). After each operation use floor for a lower bound and ceiling for an upper bound. Integer square roots give a lower bound and adding one unit gives an upper bound. For \(\pi\) use Machin's identity \(16\arctan(1/5)-4\arctan(1/239)\) with 32 terms and the first omitted term for each arctangent. For \(e^z\) and \(\int_0^1e^{zv^2}\,dv\), use the series through degree \(N\) in \(z\), dividing the signed terms by \(2j+1\) in the integral. For \((B,N)=(3,49),(8,85),(40,210)\) check
\(3^B B^{N+1}/(N+1)!<10^{-34}\). This bounds both remainders on \(|z|\le B\). Accumulate the terms by interval multiplication by \(z/j\) and add one unit on both sides for the remainder. Use monotonicity in \(z\) to evaluate intervals. The integral at \(z=-x^2/2\) gives \((\Phi(x)-1/2)/(x\phi(0))\) for \(x\ne0\). For \(x\ge8\) use \(1-\Phi(x)\le\phi(8)/8<10^{-15}\), checked by the same series. Negative arguments follow by symmetry. In (2) extend \(P_s,N_s\) by zero for \(s\le0\). On \(0<s\le0.0011\) each lies in \([0,10^{-15}]\) since \(w<-8,\ R(s)<1\).

### The switch equations

Let \(f\) be the three left sides minus right sides of the equations in the statement in their printed order, \(x_c\) the printed centre, and \(a_c\) its first component. Use
\[
 W=\begin{pmatrix}
 -5.405&57.853&-1.843\\
 3.317&-35.507&2.218\\
 -1.686&31.187&-1.127
 \end{pmatrix}
 \begin{pmatrix}1&0&0\\-a_c&1&0\\0&0&1\end{pmatrix}.
\]
The row sums of the absolute bounds of \(I-W f'\) on the cube are all \(<0.01\), and \(\|W f(x_c)\|_\infty<10^{-13}\). For the Jacobian use
\(\delta B=-2B\,\delta(cd)+\phi(b)\,\delta(d-c)\) in differential notation, by the tilted-density identity in (2). The other terms use direct differentiation. Thus \(x\mapsto x-Wf(x)\) maps the cube into itself and is a strict contraction. The derivative bound also implies that \(W\) is nonsingular. This proves the asserted local existence and uniqueness.

### The continuum sign in (4)

For the first test in (4), on each indicated slab \([l,h]\) the verified inequality is \(\Phi(l)-1/2>P_{(h-c)/d}\). For the second, divide \([0.4,1]\) into cells \([i/1200,(i+1)/1200]\), \(480\le i<1200\). At the endpoints, and midpoints as needed, set \(r=\sqrt t,\ v=c/r+dr\) and enclose \(u=\eta^{-1}(v)\) by opposite strict signs of
\[
 e^{(v^2-u^2)/2}-1-v(v-u)
\]
at the two proposed ends in \(u\), with \(0<u<0.85,\ v>1\). Uniqueness follows from Section 1. Use the endpoint range of \(u\) on each cell since \(v\) increases. Write \(x=ru=x_0(t)\). Along this curve we use
\[
 x'=\frac{u+(v^2-1)(dr-c/r)/(uv-1)}{2r},\quad
 \frac{dQ}{dt}=-M x',\quad
 \frac{dM}{dt}=\frac{u\phi(u)-v\phi(v)}{2t}-D_t(x)x'.
\]
These follow from (5), \(Q_x=-M\) and the heat equation. Throughout the cells \(0.3<x<\sqrt t\) is checked. Hence \(|D_t(x)|\le1\) since both densities are at most \(\phi(1)/x\), by maximising over variance. The first term of the last derivative has modulus below 1.

For \(i<1140\), let \(L_0\) be the absolute interval bound on \(x'\) throughout the cell. With \(s=(x-c)/d\), the midpoint formulas are
\[
 M=\Phi(v)-\Phi(u)-P_t+P_s,\qquad
 Q=r(\phi(u)-\phi(v))-N_t+N_s-xM.
\]
Subtract \(L_0(|M|+(1+L_0)/2400)/2400\) from the midpoint lower bound for \(Q\), using the midpoint upper bound for \(|M|\). By the derivative estimates the result bounds \(Q\) from below throughout the cell. The minimum is greater than \(0.000046\).

For \(1140\le i<1200\) the interval checks give \(x'<0,\ dM/dt>0\). In bounding \(q(x)\) use zero if \(s\le0\) throughout. Otherwise use the smallest \(x\) and variance \(\max(0.003,\sup s)\) for its upper bound, checked below \(x^2\) so the density increases up to this variance. Since \(M(1,a)=Q(1,a)=0\), \(M\) is negative to the left of 1 on these cells, and \(Q\) decreases strictly to zero. This completes the second test.

### Value

For \([0,a]\) use 8192 equal subintervals. At each node enclose \(v=\eta(u)\) by the same strict sign test now in \(v\), checking \(1.37<v<1.59\). For both types of root test, ordinary bisection merely suggests centres rounded to multiples of \(10^{-13}\). Use radii \(10^{-9}\) for \(u\) and \(10^{-10}\) for \(v\). The strict interval signs alone certify the brackets.

Accumulate composite trapezoids for \(\int_u^a h\) backwards from \(a\). With step \(k=a/8192\) enlarge each integral interval by \(40ak^2/12\) on both sides before exponentiating. Apply trapezoids to \(t(u)\phi(u)\), enlarging by \(100ak^2/12\). These error bounds follow from the second derivative form of the trapezoid error. In detail the formulas for \(j,j'\) give \(|j|<1.15,\ |j'|<7.2\), whence \(h<4.5,\ |h'|<4.3\) and
\[
 |h''|=|2j'(1-v^{-2})+4j^2/v^3|<40.
\]
Also \(t<5\), and \(|(t\phi)''|=t\phi\,|(h+u)^2-h'-1|<100\). The resulting interval in the formula for \(C\) lies strictly between \(0.40030837\) and \(0.40030838\). This completes the proof.
