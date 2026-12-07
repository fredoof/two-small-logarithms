"""Exact integer crossing test on subdivided boxes, with no square-root rounding.
The input circle centers and radii are in units of 1/256. Only the box covering changes.
"""
from math import gcd, isqrt
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import argparse
import hashlib
import json

HERE=Path(__file__).resolve().parent
ORIG=256


def first_integer(P,Q,m,n):
    """First integer strictly above sqrt(P/Q)+m/n."""
    v=isqrt((P*n*n)//Q)
    return (v+m)//n+1


def dist_series(left,right,r,ticks):
    # For each endpoint of the real displacement, take the larger angular endpoint.
    yl=range(-ticks,ticks,2)
    v0=ticks*(left*left+r*r)+2*left*r*(-ticks+(2 if left>0 else 0))
    v1=ticks*(right*right+r*r)+2*right*r*(-ticks+(2 if right>0 else 0))
    d0=4*left*r;d1=4*right*r
    out=[]
    for _ in yl:
        out.append(max(v0,v1))
        v0+=d0;v1+=d1
    return out


def side_test(mode,side,circle,cell,alpha,b,uniform,fine):
    a0,a1,den=alpha
    H=ORIG*fine
    angles=32*fine
    shift,r=(n*fine for n in circle)
    assert r>abs(shift)
    power=5 if mode==4 else 7
    e_num,e_den=(273,5) if mode==4 else (404,1)
    if not uniform:e_num*=b**power
    R=r*den
    A=angles*(H*den)**2
    best=0
    for k in range(fine):
        l=2*(cell*fine+k);h=l+2
        assert side==0 or max(abs(l+shift),abs(h+shift),abs(H-l-shift),abs(H-h-shift))<r
        w1=h*(H-l)*max(abs(l*den-H*a1),abs(h*den-H*a0))
        w2=H**3*den
        z=(l+shift)*den;z1=(h+shift)*den
        P0=dist_series(z,z1,R,angles)
        P1=dist_series(z-H*den,z1-H*den,R,angles)
        Pa=dist_series(z-H*a1,z1-H*a0,R,angles)
        if side==0:
            num,dd=w1,w2
            mult=4 if mode==4 else 6
        else:
            num,dd=(w1*h,w2*H) if mode==4 else (w1*w1,w2*w2)
            mult=3
        num=(e_num*num*angles*H**2)**2
        dd=(e_den*dd)**2*A**mult
        for j,(z0,za,z2) in enumerate(zip(P0,Pa,P1)):
            y=-angles+2*j
            D=angles*(r*r+shift*shift)+2*r*shift*(y if shift>=0 else y+2)
            assert D>0
            prod=z0*za*z2
            if side==0:prod=prod*z0 if mode==4 else prod*prod
            offset=-(l if side==0 else l+shift)*angles-(0 if side==0 else r*y)
            if uniform:
                m,n=max(0,offset),angles*H*2**(power-1)
            else:
                m,n=b*offset,angles*H
            required=first_integer(num*prod,dd*D*D,m,n)
            best=max(best,required)
    return best


@lru_cache(maxsize=1)
def bundle():
    raw=(HERE/"m2_circles.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest()=="742b2f8265d524ed624d51f7d28f354c2b7006895ad105c7b66292266d0f7f55"
    return json.loads(raw)


def uniform_price(mode,fine):
    rows=bundle()[str(mode)]["slabs"]
    end=F(0)
    worst=0
    for row in rows:
        a0,a1,d=row["shape"]
        assert F(a0,d)==end
        end=F(a1,d)
        assert len(row["circles"])==ORIG//2
        for v in range(fine):
            alpha=(fine*a0+v*(a1-a0),fine*a0+(v+1)*(a1-a0),d*fine)
            for i,cs in enumerate(row["circles"]):
                worst=max(worst,*(side_test(mode,k,c,i,alpha,2,True,fine) for k,c in enumerate(cs)))
    assert end==1
    return worst


@lru_cache(None)
def pair_price(a,b,mode,fine):
    assert 1<=a<b
    tab=bundle()[str(mode)]
    slope=F(a,b);alpha=(slope.numerator,slope.numerator,slope.denominator)
    choices=[r['circles'] for r in tab['slabs'] if F(r['shape'][0],r['shape'][2])<=slope<=F(r['shape'][1],r['shape'][2])]
    choices += [r['circles'] for r in tab['pairs'] if F(r['a'],r['b'])==slope]
    worst=0
    for i in range(ORIG//2):
        for k in (0,1):
            bank={tuple(s[i][k]) for s in choices}
            smallest=min(side_test(mode,k,c,i,alpha,b,False,fine) for c in bank)
            worst=max(worst,smallest)
    return worst


def reduced_price(a,b,mode,fine):
    d=gcd(a,b);raw=pair_price(a,b,mode,fine)
    if d==1:return raw
    divisors={g for k in range(1,isqrt(d)+1) if d%k==0 for g in (k,d//k)}
    worst=0
    for g in divisors:
        k=pair_price(a//g,b//g,mode,fine)-1
        while k and gcd(k,d//g)>1:k-=1
        worst=max(worst,g*k)
    return min(raw,worst+1)


def controls():
    if not __debug__:
        raise RuntimeError("Certificate replay requires Python assertions. Disable optimization.")
    for p in (0,1,2,4,17,32):
        for q in (1,2,9):
            for m,n in ((1,1),(-7,3),(2,7)):
                h=first_integer(p,q,m,n)
                b=F(h)-F(m,n);a=F(h-1)-F(m,n)
                assert b>0 and b*b>F(p,q) and (a<0 or a*a<=F(p,q))
    assert dist_series(-3,5,4,8)==[max(8*(v*v+16)+8*v*h for v in (-3,5) for h in (y,y+2)) for y in range(-8,8,2)]


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--fine",type=int,default=2)
    ap.add_argument("--uniform",action="store_true")
    ap.add_argument("--table",action="store_true")
    ap.add_argument("--pair",type=int,nargs=2)
    args=ap.parse_args()
    if args.fine<1:ap.error("positive subdivision factor required")
    controls()
    if args.uniform:
        for mode in (4,6):
            print("uniform",mode,uniform_price(mode,args.fine),"subdivision",args.fine,flush=True)
    pairs=[(a,b) for b in range(2,11) for a in range(1,b)] if args.table else []
    if args.pair:pairs.append(tuple(args.pair))
    for a,b in pairs:
        print("pair",a,b,*(v for mode in (4,6) for v in (pair_price(a,b,mode,args.fine),reduced_price(a,b,mode,args.fine))),flush=True)

