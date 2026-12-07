"""Exact integer/rational interval machinery. Floating-point numbers never accept a floor."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from decimal import Decimal as D, localcontext
from contextlib import contextmanager
try:
    from gmpy2 import mpz, isqrt as fast_sqrt, iroot as fast_root
    from gmpy2 import context as mp_context, mpfr, log as mp_log
except ImportError:
    mpz = int
    fast_sqrt = isqrt
    fast_root = None

@contextmanager
def proposal_arithmetic(bits):
    """A fast numerical hint. Every use is followed by independent rational sign checks."""
    if fast_root is not None:
        with mp_context(precision=bits+160):
            yield mpfr,mp_log
    else:
        with localcontext() as ctx:
            ctx.prec=bits*30103//100000+55
            yield D,lambda value:value.ln()

def ceilq(x,y):return -((-x)//y)

def iroot(x,n):
    x=mpz(x)
    if x<2:return int(x)
    if fast_root is not None:
        q=fast_root(x,n)[0]
    else:
        q=mpz(1)<<ceilq(x.bit_length(),n)
        while True:
            z=((n-1)*q+x//q**(n-1))//n
            if z>=q:break
            q=z
    assert q**n<=x<(q+1)**n
    return int(q)

def exp_fixed(lo,hi,bits):
    """Endpoints are integers scaled by 2**bits. Reduce to <=1/256 then square."""
    S=mpz(1)<<bits
    assert 0<=lo<=hi
    k=max(0,int(hi).bit_length()-bits+9)
    lo=mpz(lo)//(1<<k);hi=ceilq(mpz(hi),1<<k)
    tl=th=L=U=S
    j=0
    while True:
        j+=1
        tl=tl*lo//(S*j); th=ceilq(th*hi,S*j)
        if th<=2:
            U+=2*th
            break
        L+=tl;U+=th
    for _ in range(k):L=L*L//S;U=ceilq(U*U,S)
    return int(L),int(U)

@lru_cache(maxsize=128)
def positive_exp(x,bits):
    x=F(x);S=1<<bits
    return exp_fixed(x.numerator*S//x.denominator,ceilq(x.numerator*S,x.denominator),bits)

def small_log(lo,hi,bits):
    """Outward atanh series on [1,2], after eight rigorous square roots."""
    S=mpz(1)<<bits;lo=mpz(lo);hi=mpz(hi)
    assert S<=lo<=hi<=2*S
    for _ in range(8):
        lo=fast_sqrt(lo*S);hi=fast_sqrt(hi*S)+1
    yl=(lo-S)*S//(lo+S);yu=ceilq((hi-S)*S,hi+S)
    zl=yl*yl//S;zu=ceilq(yu*yu,S)
    assert 2*zu<S
    tl,tu=yl,yu;L=U=mpz(0);j=1
    while tu>2:
        L+=tl//j;U+=ceilq(tu,j)
        tl=tl*zl//S;tu=ceilq(tu*zu,S);j+=2
    U+=2*tu
    return int(512*L),int(512*U)

@lru_cache(None)
def log2(bits):
    S=1<<bits
    return small_log(2*S,2*S,bits)

@lru_cache(maxsize=256)
def log_bounds(x,bits):
    x=F(x);assert x>=1
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x.numerator<x.denominator<<k:k-=1
    S=1<<bits; den=x.denominator<<k
    l,h=small_log(x.numerator*S//den,ceilq(x.numerator*S,den),bits);l2,h2=log2(bits)
    return F(l+k*l2,S),F(h+k*h2,S)

@lru_cache(None)
def sorokin(b):
    m=(b+1)**2-1
    return 1+6**(2*m)*2**(m+2)*b**(m+1)

@lru_cache(None)
def galo_cor(b,m):
    # Corollary (16), integer shifts, cleared denominator 1 and degree 2.
    d=3*m-1; k=1+4*d*d*(m-1)+2*d; c=F(251,100)+6*d*d*(m-1)
    bits=1024
    while True:
        S=1<<bits
        l,h=positive_exp(c*m,bits)
        rat=(2*d*(m-1)*b**k)**m
        L=iroot(rat*l//S,d);U=iroot(rat*h//S,d)
        if L==U:return L+1
        bits*=2

def certified_G_min(b,m):
    """Least cutoff of 1974 Theorem 4 in the displayed integer chart, including all omega>3/2.
    Decimal Newton iteration proposes a bracket only. The signs, exponential, and floor
    use exact integer/rational intervals independently of its accuracy."""
    d=3*m-1
    # The corollary bounds the required output magnitude and supplies initial precision.
    bits=galo_cor(b,m).bit_length()+128
    for _ in range(4):
        S=1<<bits
        with proposal_arithmetic(bits) as (real,log):
            u=log(real(b));c=real('2.51')+u+log(real(m-1));h=(m-1)*(u+real('1.5'))
            t=real(2*d+1)
            for j in range(bits.bit_length()+2):
                f=h*t*(t-2*d)-u*d+1-real(d)/t-c-log(t)
                step=f/((t-d)*(2*h-1/t**2))
                old=t;t-=step
                if old==t:break
            guess=int(t*S)
        Lb,Ub=log_bounds(b,bits); Lm,Um=log_bounds(m-1,bits)
        c0,c1=F(251,100)+Lb+Lm,F(251,100)+Ub+Um
        e0,e1=(m-1)*(Lb+F(3,2)),(m-1)*(Ub+F(3,2))
        t0,t1=F(guess-(1<<52),S),F(guess+(1<<52),S)
        assert t0>2*d
        l0,u0=log_bounds(t0,bits);l1,u1=log_bounds(t1,bits)
        highsign=e1*t0*(t0-2*d)-Lb*d+1-d/t0-c0-l0
        lowsign=e0*t1*(t1-2*d)-Ub*d+1-d/t1-c1-u1
        assert highsign<0<lowsign
        l=m*(c0+l0+e0*t0*t0+Lb*t0)/(t1-d)
        h=m*(c1+u1+e1*t1*t1+Ub*t1)/(t0-d)
        el,eu=exp_fixed(l.numerator*S//l.denominator,ceilq(h.numerator*S,h.denominator),bits)
        if el//S==eu//S:return el//S+1
        bits*=2
    raise ArithmeticError('ambiguous optimized Galochkin floor')

galo_min=lru_cache(None)(certified_G_min)

@lru_cache(None)
def galo96(a,b,m):
    """1996 theorem, p. 24 as printed, optimized over delta in the uncentered chart."""
    assert 1<=a<b and m in (3,5)
    k=4*m+1
    na,nb,twos=(1,2,7) if m==3 else (2,3,13)
    bits=1024
    while True:
        scale=1<<bits
        with proposal_arithmetic(bits) as (real,log):
            la,lb,ell=(log(real(x)) for x in (a,b,(1+a)*(1+b)))
            s=na*la+nb*lb+real(twos)/2
            u=(m+1)*s/m
            v=real('1.5')*m-(m+2)*s/m+(m+1)*lb
            w=m*(real('5.5')+3*ell)+s/m-(m+1)*lb
            t=real(2*k+1)
            for unused in range(bits.bit_length()+3):
                derivative=u*t*(t-2*k)-k*v-w+m*(1-real(k)/t-log(t))
                slope=(t-k)*(2*u-real(m)/t**2)
                previous=t
                t-=derivative/slope
                if previous==t:break
            guess=int(t*scale)
        al,ah=log_bounds(a,bits);bl,bh=log_bounds(b,bits)
        ll,lh=log_bounds((1+a)*(1+b),bits)
        sl,sh=na*al+nb*bl+F(twos,2),na*ah+nb*bh+F(twos,2)
        ul,uh=(m+1)*sl/m,(m+1)*sh/m
        vl=F(3*m,2)-(m+2)*sh/m+(m+1)*bl
        vh=F(3*m,2)-(m+2)*sl/m+(m+1)*bh
        wl=m*(F(11,2)+3*ll)+sl/m-(m+1)*bh
        wh=m*(F(11,2)+3*lh)+sh/m-(m+1)*bl
        tl,th=(F(guess+sign*(1<<52),scale) for sign in (-1,1))
        assert tl>k
        def sign_at(t):
            logl,logh=log_bounds(t,bits)
            x=t*(t-2*k)
            products=(ul*x,uh*x)
            return (min(products)-k*vh-wh+m*(1-k/t-logh),
                    max(products)-k*vl-wl+m*(1-k/t-logl))
        assert sign_at(tl)[1]<0<sign_at(th)[0]
        lo=2*ul*tl+vl+m/th
        hi=2*uh*th+vh+m/tl
        lower,upper=exp_fixed(lo.numerator*scale//lo.denominator,
                              ceilq(hi.numerator*scale,hi.denominator),bits)
        if lower//scale==upper//scale:return lower//scale+1
        bits*=2

@lru_cache(None)
def bombieri(a,b,r):
    """Corrected g=1 inequality as transcribed by CDT, optimized over epsilon."""
    assert r in (4,6)
    bits=512
    while True:
        S=1<<bits
        lx,ux=log_bounds(b,bits);ly,uy=log_bounds(a*b,bits)
        lz,uz=(F(x,S) for x in log2(bits))
        def bound(x,y,z,upper):
            A=F(r*r,2)*(F(3,2)+x);B=2*y+3*z+r-1
            sq=A*(36*A+6*z+B)
            root=int(fast_sqrt(mpz(sq.numerator)*S*S//sq.denominator))+int(upper)
            return (r-1)*(12*A+z+2*F(root,S))
        l,h=bound(lx,ly,lz,False),bound(ux,uy,uz,True)
        L,U=exp_fixed(l.numerator*S//l.denominator,ceilq(h.numerator*S,h.denominator),bits)
        if L//S==U//S:return L//S+1
        bits*=2

@lru_cache(None)
def orr(a,b,n):
    """First integer guaranteed by (4), at the explicitly stated direct-chart estimates."""
    assert n in (4,6)
    k=16*n*n*(2*n-1)//2
    bits=512
    while True:
        S=1<<bits
        u0,u1=log_bounds(b,bits);z0,z1=log_bounds(a*b,bits)
        w0,w1=(F(x,S) for x in log2(bits))
        def edge(u,z,w):
            return k*((1+w)*(1+u)+u)+6*n*w+(1+w)/4+z/2
        l,h=edge(u0,z0,w0),edge(u1,z1,w1)
        L,U=exp_fixed(l.numerator*S//l.denominator,ceilq(h.numerator*S,h.denominator),bits)
        if L//S==U//S and L%S:return L//S+1
        bits*=2

def controls():
    S=1<<200
    assert iroot(999,3)==9 and iroot(1000,3)==10
    el,eu=positive_exp(1,200)
    assert el<=eu and 2718281*S<el*10**6<=eu*10**6<2718282*S
    l,u=log_bounds(2,200)
    assert F(693147,10**6)<l<u<F(693148,10**6)
    l,u=log_bounds(1,200);assert l<=0<=u
    assert galo_min(2,4)<=galo_cor(2,4)
    # Numerical substitution on Galochkin 1996 p. 28, independently of (2).
    # It should require a logarithmic cutoff strictly between 130 and 131.
    d=F(1,14)
    z0,z1=log_bounds(28,200)
    e=(1+(1-d)/3)*(1-d)/(3*d)
    L,U=(6*(d*(1+z)+F(3,2)*(1+d)+e*F(7,2)) for z in (z0,z1))
    assert 130<L<=U<131

