"""Recompute the full integer comparisons for Table 1 of the paper."""
import csv
from fractions import Fraction as F
import json
from math import gcd, isqrt, lcm
from pathlib import Path
import sys

# This command writes only the CSV, including on its first run.
sys.dont_write_bytecode = True
from m3_sources import exact_bounds as ex

if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

HERE = Path(__file__).resolve().parent
S = 1 << 360
EXP18 = ex.positive_exp(18, 360)


def cutoff(C,s=0):
    C=F(C)
    L,U=(6912*v*C.numerator//(S*C.denominator)-s for v in EXP18)
    assert L==U
    return L+1

def normalized_kaw(a,b):
    """All three logarithm origins and ALL common rational scalings in the rational chart.
    q can be replaced by gcd(q,lcm(u,v)); p>H is dominated by p=q=1.
    For each residue class, record its last failing integer and choose the largest.
    """
    mod=lcm(a,b,b-a)
    all_candidates=[]
    for shift,U,V in ((0,a,b),(a,a,b-a),(b,b,b-a)):
        h=max(U,V);g=gcd(U,V);ell=lcm(U,V)
        for q in range(1,ell+1):
            if ell%q:continue
            for p in range(1,h+1):
                if gcd(p,q)!=1:continue
                cost=F(q**8*max(q,p*h)**9*max(q,p*U)**4*max(q,p*V)**4,
                       p*gcd(q,U)**4*gcd(q,V)**4*gcd(q,g)**8)
                # The two strict archimedean domain constraints are far below
                # the V=0 boundary, even at the largest possible gcd(q,N+shift).
                assert 6912*cost/q**8>max(h,F(q,p))
                all_candidates.append((shift,p,q,cost))
    last=0
    for r in range(mod):
        least=min(cutoff(cost/gcd(q,r+s)**8,s) for s,p,q,cost in all_candidates)
        last=max(last,r+mod*((least-1-r)//mod))
    return last+1

def coverage_gcd(a,b,column,rows):
    g=gcd(a,b)
    def first(r):
        choices=[d*rows[a//d,b//d][column] for d in range(1,g+1) if g%d==0 and r%d==0]
        return min(choices)
    return 1+max(r+g*((first(r)-1-r)//g) for r in range(g))

def four_norm_cutoff(a,b):
    """Earlier four-column norm test, using rational enclosures at both stationary points."""
    scale=1<<144
    def root(x):
        k=isqrt(x.numerator*scale**2//x.denominator)
        return F(k,scale),F(k+1,scale)
    r=F(a,b)
    dlo,dhi=root(25-32*r+16*r*r)
    values=[]
    for sign_lo,sign_hi in ((-dhi,-dlo),(dlo,dhi)):
        u=(5+4*r+sign_lo)/12
        v=(5+4*r+sign_hi)/12
        assert 0<u<=v<1 and not u<=r<=v
        diffs=sorted((abs(u-r),abs(v-r)))
        values.append((u*diffs[0]*root(u*(1-v))[0],v*diffs[1]*root(v*(1-u))[1]))
    elo,ehi=ex.positive_exp(4,144)
    wlo,whi=root(F(3125,27))
    c=16*b**4*max(r,1-r)
    tlo=F(elo,scale)*c*wlo*max(lo for lo,hi in values)
    thi=F(ehi,scale)*c*whi*max(hi for lo,hi in values)
    assert tlo>1
    edges=[F(b,4)*(t+1/t-2) for t in (tlo,thi)]
    floors=[v.numerator//v.denominator for v in edges]
    assert floors[0]==floors[1]
    return floors[0]+1

def main():
    ex.controls()
    with (HERE / "comparison_inputs.json").open(encoding="utf-8") as source:
        data = json.load(source)
    uniform = data["uniform"]
    assert uniform == {"4": 19, "6": 45}
    inputs = {}
    for values in data["pairs"]:
        assert len(values) == len(data["columns"])
        record = dict(zip(data["columns"], values))
        key = (record["a"], record["b"])
        assert key not in inputs
        inputs[key] = record
    assert set(inputs) == {(a,b) for b in range(2,11) for a in range(1,b)}
    points = {key: (r["I_four"], r["Iq_six"]) for key,r in inputs.items()}
    raw_prices = {key: (r["N4"], r["N6"]) for key,r in inputs.items()}
    assert points[1,2] == (193,27736)
    out = []
    by_pair = {}
    for b in range(2,11):
        for a in range(1,b):
            four,six=points[a,b]
            h=max(a,b-a)
            raw=cutoff(a**4*b**13)
            center=cutoff(h**9*(a*(b-a))**4,a)
            last=normalized_kaw(a,b)
            assert last<=min(raw,center)
            inputs_ab = inputs[a,b]
            assert raw == inputs_ab["Kawashima_direct"]
            assert center == inputs_ab["Kawashima_centred"]
            g4,g6=ex.galo_min(b,4),ex.galo_min(b,6)
            sg4,sg6=ex.galo_cor(b,4),ex.galo_cor(b,6)
            # Recentring creates X^2 and XY for four terms; for six terms all monomials persist.
            g4chart=min(g4,ex.galo_min(h,5)-a,ex.galo_min(b,5)-b) if h>=1 else g4
            g6chart=min(g6,ex.galo_min(h,6)-a,g6-b)
            O4,O6=(ex.orr(a,b,n) for n in (4,6))
            B4,B6=(ex.bombieri(a,b,n) for n in (4,6))
            so=ex.sorokin(b)
            assert four<=26*b**5 and six<=3600*b**7
            assert max(four,six)<min(last,so,g4chart,g6chart,O4,O6,B4,B6)
            ray=b==2*a
            row=dict(a=a,b=b,I_four=four,Iq_six=six,I_four_with_gcd=coverage_gcd(a,b,0,points),
                     Iq_six_with_gcd=coverage_gcd(a,b,1,points),
                     Kawashima_end_chart=raw,Kawashima_middle_chart=center,Kawashima_best_Q_tail=last,
                     Sorokin_six=so,Galochkin_16_four=sg4,Galochkin_16_six=sg6,
                     Galochkin_Th4_four_integer_chart=g4,Galochkin_Th4_six_integer_chart=g6,
                     Galochkin_Th4_four_best_of_three_unscaled=g4chart,Galochkin_Th4_six_best_of_three_unscaled=g6chart,
                     Orr_4_direct=O4,Orr_6_direct=O6,
                     Bombieri_CDT_4_direct=B4,Bombieri_CDT_6_direct=B6,
                     Krisman_four_all_indices_times_a=84*a if ray else '',Krisman_four_even_indices_times_a=52*a if ray else '',
                     Krisman_six_all_indices_times_a=151*a if ray else '',
                     manuscript_eight_indices_times_a=' '.join(str(i*a) for i in (40,42,44,46,48,50,81,83)) if ray else '',
                     uniform_26=26*b**5,uniform_120=120*b**5,uniform_609=609*b**5,uniform_3600=3600*b**7)
            norm=four_norm_cutoff(a,b)
            assert norm<=609*b**5 and ((a,b)!=(1,2) or norm==4086)
            assert norm == inputs_ab["earlier_norm"]
            row['four_earlier_norm']=norm
            # The 1973 box count is (d1+1)(d2+1). It differs from the 1974
            # support count after changing the origin, and for every full quadratic.
            row['Galochkin_1973_box_four']=min(g4,ex.galo_min(h,6)-a,ex.galo_min(b,6)-b)
            row['Galochkin_1973_box_six']=min(ex.galo_min(b,9),ex.galo_min(h,9)-a,ex.galo_min(b,9)-b)
            row['Galochkin_1996_four_direct']=ex.galo96(a,b,3)
            row['Galochkin_1996_six_direct']=ex.galo96(a,b,5)
            assert six<min(row['Galochkin_1996_four_direct'],row['Galochkin_1996_six_direct'])
            by_pair[a,b]=row
            row['four_earlier_norm_with_gcd']=coverage_gcd(a,b,'four_earlier_norm',by_pair)
            for name in ('Sorokin_six','Galochkin_Th4_four_best_of_three_unscaled',
                         'Galochkin_Th4_six_best_of_three_unscaled','Bombieri_CDT_4_direct',
                         'Bombieri_CDT_6_direct','Orr_4_direct','Orr_6_direct',
                         'Galochkin_1996_four_direct','Galochkin_1996_six_direct',
                         'Galochkin_1973_box_four','Galochkin_1973_box_six'):
                tail=coverage_gcd(a,b,name,by_pair)
                assert row[name]-gcd(a,b)<tail<=row[name]
                row[name+'_with_gcd']=tail
            so=row['Sorokin_six_with_gcd']
            assert so==row['Sorokin_six']-int(gcd(a,b)>1)
            g4chart=row['Galochkin_Th4_four_best_of_three_unscaled_with_gcd']
            g6chart=row['Galochkin_Th4_six_best_of_three_unscaled_with_gcd']
            g96f,g96s=(row[f'Galochkin_1996_{n}_direct_with_gcd'] for n in ('four','six'))
            B4,B6=(row[f'Bombieri_CDT_{n}_direct_with_gcd'] for n in (4,6))
            O4,O6=(row[f'Orr_{n}_direct_with_gcd'] for n in (4,6))
            assert last<min(so,g4chart,g6chart,g96f,g96s,B4,B6,O4,O6)
            n4, n6 = (coverage_gcd(a, b, i, raw_prices) for i in (0, 1))
            assert (n4, n6) == (inputs_ab["N4_star"], inputs_ab["N6_star"])
            assert n4 <= four and n6 <= six
            assert n4 <= uniform["4"] * b**5 and n6 <= uniform["6"] * b**7
            row.update(combined_four=n4, combined_six=n6,
                       uniform_19=uniform["4"]*b**5, uniform_45=uniform["6"]*b**7,
                       elementary_90=90*b**5, elementary_457=457*b**7)
            out.append(row)
    with (HERE / "comparison_full.csv").open("w", encoding="utf-8", newline="") as target:
        writer = csv.DictWriter(target, fieldnames=out[0].keys(), lineterminator="\r\n")
        writer.writeheader()
        writer.writerows(out)
    print("PASS: comparison_full.csv regenerated for all 45 pairs.")


if __name__ == "__main__":
    main()
