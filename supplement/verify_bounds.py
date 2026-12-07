"""Second implementation of the same check, by the same author as the first."""
from fractions import Fraction as F
from itertools import combinations
from math import prod, factorial
from pathlib import Path
import hashlib
import json

HERE=Path(__file__).resolve().parent
REVIEWED_SHA256="61c4c2c91954b64d4f736652304812e7d2646fd794fa8d885bb7ff21f8a51f4c"


def shifted_coefficients(c,roots):
    d=len(roots)
    shifts=[c-x for x in roots]
    return [sum(prod(s) for s in combinations(shifts,d-j)) for j in range(d+1)]


def norm(co,r):
    return sum(abs(x)*r**j for j,x in enumerate(co))


def audit(r,b,N,universal,B,E):
    alpha=[F(r[i],r["d"]) for i in ("a0","a1")]
    assert 0<=alpha[0]<=alpha[1]<=1
    maximum=F(-1)
    worst=F(0)
    assert len(r["radii"])==B//2
    for index,(h,k) in enumerate(r["radii"]):
        assert type(h) is int and type(k) is int and h>0
        x0=F(2*index+1,B);err=F(1,B);left=x0-err;right=x0+err
        u,v=F(h,B),F(k,B)
        assert v>max(right,1-left)
        Ws=[shifted_coefficients(x0,[0,a,1]) for a in alpha]
        Vs=[shifted_coefficients(x0,[0,0,a,1]) for a in alpha]
        W0=max(norm(w,err) for w in Ws)
        V0=max(norm(z,err) for z in Vs)
        V1=max(norm(z,err+u) for z in Vs)
        W2=max(norm(w,err+v) for w in Ws)
        a1=E*W0*V1/u**2
        a2=E*V0*W2/v**2
        if universal:
            value=max(a1,a2+(v-left)/16)
            assert value<N
        else:
            assert N+b*left-b*v>0
            worst=max(worst,a1*b**5/(N+b*left),a2*b**5/(N+b*left-b*v))
            value=max(a1-left/b**4,a2+(v-left)/b**4)
            assert value*b**5<N
        maximum=max(maximum,value)
    assert maximum==F(*r["maximum"])
    if not universal:
        assert worst<1 and N-1<=maximum*b**5
    return maximum,worst


def run():
    if not __debug__:
        raise RuntimeError("Certificate replay requires Python assertions. Disable optimization.")
    p=HERE/"contour_radii.json"
    raw=p.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=REVIEWED_SHA256:
        raise ValueError("The radius file differs from the reviewed certificate.")
    data=json.loads(raw)
    E=F(*data["exp4_upper"]);B=data["grid"]
    assert B>0 and B%2==0 and E==F(273,5)
    exp_upper=sum(F(4**j,factorial(j)) for j in range(19))+F(4**19,factorial(19))/(1-F(4,20))
    assert exp_upper<E
    slabs=data["slabs"];C=data["uniform_constant"]
    lo=F(0);maxval=F(-1)
    for s in slabs:
        assert F(s["a0"],s["d"])==lo
        lo=F(s["a1"],s["d"])
        v,_=audit(s,2,C,True,B,E);maxval=max(maxval,v)
    assert lo==1 and C-1<=maxval<C
    elementary=maxval*256/E
    assert 119<=elementary<120
    assert sorted((r["a"],r["b"]) for r in data["pairs"])==sorted((a,b) for b in range(2,11) for a in range(1,b))
    print("uniform checked C",C,"exact upper coefficient",maxval)
    print("elementary prime estimate, exact upper coefficient",elementary,"< 120")
    table={}
    for row in data["pairs"]:
        a,b,N=row["a"],row["b"],row["N0"];r=row["certificate"]
        assert F(r["a0"],r["d"])==F(r["a1"],r["d"])==F(a,b)
        _,rate=audit(r,b,N,False,B,E)
        table[a,b]=N
        if (a,b) in ((1,2),(1,3),(2,3),(1,10),(9,10)):
            print("a,b,N0",a,b,N,"paid upper, millionths <=",-((-1_000_000*rate.numerator)//rate.denominator))
    for b in range(2,11):print("b",b,*[table[a,b] for a in range(1,b)])
    print("VERIFIED",len(slabs),"continuous ratio slabs,",len(table),"integer pairs, SHA256",hashlib.sha256(raw).hexdigest())


if __name__=="__main__":run()

