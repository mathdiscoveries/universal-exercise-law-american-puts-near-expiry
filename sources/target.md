# The unique limiting exercise law at the upper American put premium

All filtrations may contain extra information. They satisfy the usual conditions, and martingales have càdlàg paths. Only one-time laws are prescribed. Write \(z^+=\max(z,0)\), and let \(\phi,\Phi\) denote the standard normal density and distribution function.

## The law

The following equations have a unique solution \((a,b,c)\) in the closed cube of radius \(10^{-11}\) in the maximum norm centred at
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

## Theorem

**Gaussian optimisation and sharp stability.** Consider every martingale \(W\) on \([0,1]\) with \(W_s\sim N(0,s)\), including \(W_0=0\), and every stopping time \(\rho\) taking values in \([0,1]\cup\{\infty\}\) such that almost surely \(W_s\le0\) for all \(s\in[\rho,1]\) when \(\rho\le1\). Write \(J=E[(1-\rho)^+]\), with reward zero at infinity. Then
\[
 c_*:=\sup J=\max J=C=\int_0^1 F(s)\,ds,\qquad
 0.40030837<C<0.40030838 .
\]
There is a universal finite \(A>0\) such that every such pair satisfies
\[
 \sup_{0\le s\le1}|\Pr(\rho\le s)-F(s)|\le A\sqrt{C-J}.
\]
No larger power of \(C-J\) works with any finite uniform constant. In particular the law of the stop is unique among optimisers.

**Fully calibrated American puts.** Fix any \(r,\sigma,K>0\). For each \(T>0\), take all nonnegative martingales \(X\) on \([0,T]\) with \(X_0=K\) and
\(X_t\sim K\exp(\sigma\sqrt t Z-\sigma^2t/2)\) for every \(t\), where \(Z\sim N(0,1)\). For any stopping time \(0\le\tau\le T\) set
\[
 G_T=E[(Ke^{-r\tau}-X_\tau)^+]-E[(Ke^{-rT}-X_T)^+],\qquad
 e_{\rm high}(T)=\sup_{X,\tau}G_T.
\]
Count only strictly in-the-money exercises before maturity, with
\[
 F_T(s)=\Pr(\tau\le Ts,\ \tau<T,\ X_\tau<Ke^{-r\tau}),\quad 0\le s\le1.
\]
For constants \(A_1,T_0>0\) depending only on the fixed parameters, every \(0<T<T_0\) and every such model and stop satisfy
\[
 \left|\frac{e_{\rm high}(T)}{rKT}-C\right|\le A_1\sqrt T,\qquad
 \sup_{0\le s\le1}|F_T(s)-F(s)|
 \le A_1\sqrt{\frac{e_{\rm high}(T)-G_T}{rKT}+\sqrt T}.
\]
In particular the same \(F\) governs all sequences attaining the upper premium to within \(o(T)\). Uniqueness concerns the exercise-time distribution, with no assertion of uniqueness for the joint stock process.
