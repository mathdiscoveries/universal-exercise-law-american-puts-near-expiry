"""Prove the numerical facts of the paper with integer intervals.

Every inequality uses outward integer bounds in units of 10^-34. Floats only
suggest root brackets. The computation is that of the finding's verify.py,
with the numbers printed in the paper added at the end.
"""
# Standard Library
from decimal import Decimal, ROUND_HALF_EVEN
from fractions import Fraction as Q
from math import exp, factorial, isqrt

# First Party
from ouropen_emit import Emitter

out = Emitter()

def check(ok, *args):
    if not ok:
        raise ArithmeticError(args)

P = 10**34

class I:
    def __init__(self, l, h=None):
        self.l = l
        self.h = l if h is None else h
        check(self.h >= l)
    def __add__(x, y):
        y = box(y)
        return I(x.l+y.l, x.h+y.h)
    __radd__ = __add__
    def __neg__(x):
        return I(-x.h, -x.l)
    def __sub__(x, y):
        return x + (-box(y))
    def __rsub__(x, y):
        return box(y) + (-x)
    def __mul__(x, y):
        if isinstance(y, int):
            return I(min(y*x.l,y*x.h), max(y*x.l,y*x.h))
        y = box(y)
        t = x.l*y.l, x.l*y.h, x.h*y.l, x.h*y.h
        return I(min(t)//P, -(-max(t)//P))
    __rmul__ = __mul__
    def __truediv__(x,y):
        y = box(y)
        check(y.l*y.h>0, y)
        return x * I(P*P//y.h, -((-P*P)//y.l))
    def __rtruediv__(x,y):
        return box(y)/x
    def __repr__(x):
        return str((x.l/P,x.h/P))

def box(x):
    if isinstance(x,I):
        return x
    if isinstance(x,int):
        return I(x*P)
    check(isinstance(x,(Q,str)))
    q=Q(x)*P
    return I(q.numerator//q.denominator, -((-q.numerator)//q.denominator))

def rad(x):
    n=max(abs(x.l),abs(x.h))
    return I(-n,n)

def sq(x):
    check(x.l>=0)
    return I(isqrt(x.l*P),isqrt(x.h*P)+1)

def atan_bounds(n):
    s=sum(Q((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(32))
    return box(s)+I(0,box(Q(1,65*n**65)).h)

pi=16*atan_bounds(5)-4*atan_bounds(239)
p0=1/sq(2*pi)

# exp(z) and integral_0^1 exp(z u^2)du, scaled-point argument.
for B,N in [(3,49),(8,85),(40,210)]:
    check(Q(B**(N+1)*3**B,factorial(N+1)) < Q(1,P))
def series(z, integral=False):
    B,N=next((B,N) for B,N in [(3,49),(8,85),(40,210)] if abs(z)<=B*P)
    l=h=P
    lo=hi=P
    for j in range(1,N+1):
        a,b=(z*l,z*h) if z>=0 else (z*h,z*l)
        l,h=a//(P*j), -((-b)//(P*j))
        if integral:
            lo+=l//(2*j+1)
            hi+=-((-h)//(2*j+1))
        else:
            lo+=l
            hi+=h
    return I(lo-1,hi+1)

def E(x):
    return I(series(x.l).l,series(x.h).h)

def phi(x):
    return p0*E(-x*x/2)

def normal(q):
    if q<0:
        return 1-normal(-q)
    if q>=8*P:
        return I(P-box('1e-15').h,P)
    z=-(q*q)//(2*P)
    return box('.5')+I(q)*p0*I(series(z,True).l,series(z+1,True).h)
def C(x):
    return I(normal(x.l).l,normal(x.h).h)
check(phi(box(8)).h < box('8e-15').l)

def tangent(u,v):
    return E((v*v-u*u)/2)-1-v*(v-u)

# Fixed point enclosure. F=(mass, first moment, tangent).
def F(a,b,c):
    d=b-c
    B=E(-2*c*d)*C(d-c)
    N=(B-C(-b))/d+2*(c*B-phi(b))
    return [C(-a)-B,phi(a)-phi(b)-N,tangent(a,b)]

def jac(a,b,c):
    d=b-c
    B=E(-2*c*d)*C(d-c)
    L=B-C(-b)
    A=E((b*b-a*a)/2)
    out=[]
    for i,j,k in [(1,0,0),(0,1,0),(0,0,1)]:
        w=j-k
        D=-2*(k*d+c*w)*B+phi(b)*(w-k)
        N=(D+phi(b)*j)/d-L*w/(d*d)+2*(k*B+c*D+b*phi(b)*j)
        out.append([-i*phi(a)-D,-i*a*phi(a)+j*b*phi(b)-N,
                    A*(b*j-a*i)-j*(2*b-a)+b*i])
    return list(zip(*out))

mid=list(map(box,['.333018772666695','1.372764011339297','.345949399965066']))
eps=box('1e-11')
a,b,c=[x+rad(eps) for x in mid]
d=b-c
# Approximate inverse for rows (M,N_residual-a M,tangent).
W=[[box(z) for z in row.split()] for row in
   ['-5.405 57.853 -1.843','3.317 -35.507 2.218','-1.686 31.187 -1.127']]
for r in W:
    r[0]-=mid[0]*r[1]
J=jac(a,b,c)
f=F(*mid)
for i,r in enumerate(W):
    norm=sum(rad(box(int(i==j))-sum(r[k]*J[k][j] for k in range(3))).h for j in range(3))
    residual=rad(sum(x*y for x,y in zip(r,f))).h
    check(norm*100<P and residual*100<eps.l, norm/P,residual/P)
out.check('switch_root_unique_in_cube', True)
check((4*c*d-1).l>0)
check(tangent(box(0),box('1.59')).l>0)
# Early times: tangent to sqrt(-w log(w)/(1-w)) at w=1/3.
log3=I(box('1.0986').l,box('1.0987').h)
check(E(I(log3.l)).h<3*P<E(I(log3.h)).l)
f0=sq(log3/2)
slope=(log3-box(2)/3)*9/(8*f0)
check((f0-slope/3).h<box('.524').l and (f0+2*slope/3).h<box('1.180').l)
check((c/sq(box('.4'))).l>box('.546').h and sq(4*c*d).l>box('1.19').h)

def frozen(s):
    if s.h<=0:
        return box(0),box(0)
    if s.l<=0 or s.h<=box('.001').h:
        check(s.h<=box('.0011').h)
        # |w|>8, w<0. 0<=N<=R(s)*mass.
        return I(0,box('1e-15').h),I(0,box('1e-15').h)
    r=sq(s)
    z=d*r+c/r
    w=d*r-c/r
    B=E(-2*c*d)*C(w)
    m=B-C(-z)
    density=phi(z) if z.h<=8*P else I(0,box('1e-13').h)
    if z.h>8*P:
        check(z.l>=8*P)
    return m,m/d+2*(c*B-r*density)

# Left cumulative slack at time one. End slabs cover [c,b].
for lo,hi in zip([c,box('.6'),box('.8')],[box('.6'),box('.8'),b]):
    g=C(lo)-box('.5')-frozen((hi-c)/d)[0]
    check(g.l>0, g)

out.check('three_slabs_have_room', True)

def hm(t,x):
    r=sq(t)
    R=c+d*t
    A,N=frozen(t)
    U,V=frozen((x-c)/d)
    M=C(R/r)-C(x/r)-A+U
    H=r*(phi(x/r)-phi(R/r))-N+V-x*M
    return M,H

def bracket(u,v,solve_v):
    lo,hi=(1.25,1.7) if solve_v else (0.,.85)
    for _ in range(42):
        x=(lo+hi)/2
        U,V=(u,x) if solve_v else (x,v)
        if exp((V*V-U*U)/2)-1-V*(V-U)>0:
            hi=x
        else:
            lo=x
    return round((lo+hi)*.5*10**13)*10**21

def crossing(t):
    r=sq(t)
    v=c/r+d*r
    z=bracket(0,(v.l+v.h)/(2*P),False)
    h=10**25
    u=I(z-h,z+h)
    check(0<u.l<u.h<85*P//100 and v.l>P and u.h*v.h<P*P)
    check(tangent(I(u.l),v).h<0<tangent(I(u.h),v).l)
    return u

def curve_check():
    # Along x=r*u, H'=-M x'. Bound derivatives on whole cells.
    n=1200
    old=None
    minh=P
    for i in range(480,n):
        t=box(Q(2*i+1,2*n))
        start=box(Q(i,n))
        end=box(Q(i+1,n))
        u0=old if old is not None else crossing(start)
        old=crossing(end)
        u=I(old.l,u0.h) # v increasing, eta decreasing
        T=I(start.l,end.h)
        r=sq(T)
        v=c/r+d*r
        x=r*u
        check(x.l>3*P//10 and x.h<r.l and (d*T-c).l>0)
        xp=(u+(v*v-1)/(u*v-1)*(d*r-c/r))/(2*r)
        R=c+d*T
        # D=p_T(x)-frozen density. |D|<=1 since x>0.3.
        if i>=1140:
            s=(x-c)/d
            if s.h<=0:
                q=box(0)
            else:
                check(s.h*P<x.l*x.l)
                # Increasing up to x^2; use smallest x.
                y=sq(I(max(s.h,box(".003").h)))
                check(y.h<box('.09').l)
                q=I(0,(phi(I(x.l)/y)/y).h)
            D=phi(u)/r-q
            mp=(u*phi(u)-v*phi(v))/(2*T)-xp*D
            check(xp.h<0 and mp.l>0, i,xp,mp)
        else:
            M,H=hm(t,sq(t)*crossing(t))
            L=I(rad(xp).h)
            # |M'| <= 1+L
            gap=H-L*(I(rad(M).h)+(1+L)/(2*n))/(2*n)
            check(gap.l>0,i,gap,M,H)
            minh=min(minh,gap.l)
    check(minh>box('.000046').h)
curve_check()
out.check('call_test_positive_on_720_cells', True)

def value():
    n=8192
    step=a/n
    prev_h=prev_f=None
    nodes=[]
    logt=area=box(0)
    # Composite trapezoids with second derivative bounds 40 and 100.
    err=rad(40*a*step*step/12)
    for i in range(n+1):
        u=a*(n-i)/n
        z=bracket((u.l+u.h)/(2*P),0,True)
        v=I(z-10**24,z+10**24)
        check(v.l>137*P//100 and v.h<159*P//100)
        check(tangent(u,I(v.l)).h<0<tangent(u,I(v.h)).l)
        h=2*(v+1/v-u)
        if i:
            logt+=(prev_h+h)*step/2
        t=E(logt+err)
        f=t*phi(u)
        if i:
            area+=(prev_f+f)*step/2
        prev_h,prev_f=h,f
        nodes.append((t,u))
    area+=rad(100*a*step*step/12)
    result=box('.5')-((phi(a)-phi(b))/(2*d)+area)/t
    check(result.l>box('.40030837').h and result.h<box('.40030838').l, result)
    return t,result,nodes


def rounded(x, places):
    """The decimal that every point of the interval x rounds to."""
    unit=Decimal(1).scaleb(-places)
    ends={(Decimal(e)/P).quantize(unit,ROUND_HALF_EVEN) for e in (x.l,x.h)}
    check(len(ends)==1, x)
    return str(ends.pop())


def early(t):
    """The law before the switch, as a function of stretched time t<1."""
    check(0<t.l and t.h<P)
    r=sq(t)
    return E(-2*c*d)*C(d*r-c/r)


horizon,largest,nodes=value()
out.check('value_between_the_printed_bounds',
          largest.l>box('.40030837').h and largest.h<box('.40030838').l)
half=horizon/2
before=max((n for n in nodes if n[0].h<half.l),key=lambda n:n[0].h)
after=min((n for n in nodes if n[0].l>half.h),key=lambda n:n[0].l)
middle=I(C(-before[1]).l,C(-after[1]).h)
mean=1-2*largest
root=sq(horizon)
z=bracket(0,0,True)
last=I(z-10**24,z+10**24)
check(tangent(box(0),I(last.l)).h<0<tangent(box(0),I(last.h)).l)
tenth=2*early(horizon/10)
out.check('more_than_half_in_the_first_tenth',tenth.l*2>P)
for key,x,places,note in [
        ('horizon',horizon,4,'Stretched horizon S.'),
        ('switch',1/horizon,4,'Relative time 1/S where the formulas meet.'),
        ('premium_percent',100*largest,2,'The constant C in percent.'),
        ('mean',mean,4,'Mean exercise time given early exercise.'),
        ('mean_percent',100*mean,1,'The same mean in percent.'),
        ('fall_start',c/root,3,'Threshold at time 0 in the Gaussian problem.'),
        ('fall_switch',b/root,3,'Threshold at time 1/S.'),
        ('fall_end',last,3,'Threshold at time 1, the root eta(0).'),
        ('share_005',2*early(horizon/20),3,'Twice F at 0.05.'),
        ('share_01',tenth,3,'Twice F at 0.1.'),
        ('share_02',2*early(horizon/5),3,'Twice F at 0.2.'),
        ('share_switch',2*C(-a),3,'Twice F at 1/S.'),
        ('share_05',2*middle,3,'Twice F at 0.5.')]:
    out.emit(key,rounded(x,places),note=note)
out.save()
