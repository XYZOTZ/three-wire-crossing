from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod
from pathlib import Path
from random import Random
import json

from threshold import SIGNS, binary_equal, critical_interval, decide, equal_dimension_certificate
from certificate import issue
from check_certificate import examine


def norm_squared(gram, coordinates):
    return sum(x*y*gram[i][j] for i,x in enumerate(coordinates) for j,y in enumerate(coordinates))


def values(gram, lengths):
    return tuple(norm_squared(gram, [s*x for s,x in zip(signs, lengths)]) for signs in SIGNS)


def certify_three(a, B, triple):
    # 将缺少的读法翻成全正，另外三行以唯一负号的位置重新编号。
    missing, = set(range(4)) - set(triple)
    b = [None]*3
    for row in triple:
        signs = [x*y for x,y in zip(SIGNS[missing], SIGNS[row])]
        if sum(signs) < 0:
            signs = [-x for x in signs]
        b[signs.index(-1)] = B[row]
    V = sum(x*x for x in a)
    x,y,z = (Q(2*V-b[i]-b[j])/(4*a[i]*a[j]) for i,j in ((0,1),(0,2),(1,2)))
    w = (x*z-y, x*y-z, 1-x*x)
    assert min(w) > 0
    C = ((1,x,y), (x,1,z), (y,z,1))
    assert norm_squared(C, w) <= 0
    t = [wi/ai for wi,ai in zip(w,a)]
    weights = [v*(sum(t)-v) for v in t]
    fixed = sum(lam*(V-limit) for lam,limit in zip(weights,b))
    assert fixed + 2*sum(v*v for v in w) == 2*norm_squared(C,w)
    return tuple(weights)


def finite_two():
    # 两个字母时直接给出四个乘积项。第三对取 0 时放正向，取 1 时放反向。
    counts = Counter()
    for x,y,z,u,v,w in product(range(2), repeat=6):
        target = int((x,y,z)==(u,v,w))
        same = (y-x)*(v-u)
        swap = int(x==v)*int(y==u)
        terms = [same*int(z==w==0),same*int(z==w==1),swap*int(z==w==0),swap*int(z==w==1)]
        assert sum(terms) == target
        counts["entries"] += 1
        counts["target_ones"] += target
        counts["cancellations"] += int(min(terms)<0)
    return dict(counts)


def check_square():
    counts = Counter()
    upper = Q(100646649,100000000)
    def one(B):
        counts["inputs"] += 1
        code, triple = decide((1,1,1), B)
        ok = code != "excluded"
        assert ok == equal_dimension_certificate(B)
        witness = issue((1,1,1),B)
        assert ("lambda" in witness) == ok
        counts["certified"] += 1
        counts[code] += 1
        if code == "triangle":
            certify_three((1,1,1), B, triple)
        old = binary_equal(B)
        if old:
            assert ok
        elif ok:
            counts["beyond_two_merges"] += 1
            assert binary_equal([x*upper for x in B])
            b,c,d,_ = sorted(B,reverse=True)
            assert b>c>d
    for indices in combinations_with_replacement(range(37),4):
        one(tuple(Q(i,4) for i in indices))
    for i,j in product(range(80,181,4),range(21,101,4)):
        for S in range(221,240):
            k = S-i-j
            if i >= j >= k >= 21:
                one((Q(i,20),Q(j,20),Q(k,20),0))
    return dict(counts)


def check_gram():
    counts = Counter()
    grids = ((1,1,1), (1,2,3), (2,2,5), (3,4,5), (Q(2,3),Q(3,5),Q(4,7)))
    for i,j,k in product(range(-6,7),repeat=3):
        det = 6**3 + 2*i*j*k - 6*(i*i+j*j+k*k)
        if det < 0:
            continue
        counts["positive_definite" if det else "singular"] += 1
        x,y,z = Q(i,6),Q(j,6),Q(k,6)
        gram = ((1,x,y),(x,1,z),(y,z,1))
        for a in grids:
            q = values(gram,a)
            assert min(q)>=0 and sum(q)==4*sum(v*v for v in a)
            assert decide(a, q)[0] != "excluded"
            assert decide(a,[qv*Q(999999,1000000) for qv in q])[0] == "excluded"
            counts["scaled_pairs"] += 1
    return dict(counts)


def permute_case(a,B,order,flips):
    aa = tuple(a[j] for j in order)
    bb = [None]*4
    for idx,row in enumerate(SIGNS):
        oriented = tuple(row[j]*flips[i] for i,j in enumerate(order))
        if oriented not in SIGNS:
            oriented = tuple(-s for s in oriented)
        bb[SIGNS.index(oriented)]=B[idx]
    return aa,tuple(bb)


def check_unequal():
    rng = Random(345382)
    counts = Counter()
    for run in range(10000):
        a = tuple(rng.randint(1,8) for _ in range(3))
        V = sum(x*x for x in a)
        B = tuple(Q(rng.randrange(0,21*V),10) for _ in range(4))
        code, rows = decide(a, B)
        if code=="triangle":
            certify_three(a, B, rows)
        counts[code]+=1
        witness = issue(a,B)
        assert ("lambda" in witness) == (code != "excluded")
        counts["certified"]+=1
        if run < 120:
            for perm in permutations(range(3)):
                for flips in product((-1,1),repeat=3):
                    A,D = permute_case(a,B,perm,flips)
                    assert decide(A,D)[0]==code
                    counts["relabelled"] += 1
    return dict(counts)


def check_boundary():
    B = Q(29,5),Q(17,5),Q(13,5),Q(1,10)
    a = (1,1,1)
    weights = certify_three(a, B, (0,1,2))
    assert tuple(Q(94)*w/sum(weights) for w in weights)==(35,32,27)
    u = ((Q(-3,5),Q(4,5)),(0,-1),(1,0))
    gram = tuple(tuple(sum(x*y for x,y in zip(v,w)) for v in u) for w in u)
    q = values(gram, a)
    assert q==(*B[:3],Q(1,5))
    assert sum(x*y for x,y in zip((35,32,27),q))==382
    assert decide(a,B)==("triangle",(0,1,2))
    assert not binary_equal(B)
    assert not binary_equal((*B[:3],0))
    tiny = Q(1,10**30)
    assert decide(a,[v*(1-tiny) for v in B])[0]=="excluded"
    assert critical_interval(a,B,22)==(1-Q(1,10**22),Q(1))
    assert not examine(issue(a,[v*(1-tiny) for v in B]))["feasible"]
    assert not examine(issue(a,[0,0,0,0]))["feasible"]
    for name in ("boundary","below"):
        file = Path(__file__).with_name(name+".json")
        record = json.loads(file.read_text(encoding="utf-8"))
        assert record == issue(record["a"],record["b2"])
        assert examine(record)["feasible"] == (name == "boundary")
    expected = (9,5,4,3)
    for count,L in enumerate(expected,1):
        limits = [L]*count + [0]*(4-count)
        assert decide(a,limits)[0]!="excluded"
        assert decide(a,[v*(1-tiny) for v in limits])[0]=="excluded"
    # 六边形的每条边恰好翻转一个符号。
    pairs = ((0,1),(1,-1),(2,1),(0,-1),(1,1),(2,-1))
    rows = SIGNS[:3]
    path = [tuple(s*row[j] for row in rows) for j,s in pairs]
    edge_labels = []
    for x,y in zip(path,path[1:]+path[:1]):
        label, = [i+1 for i in range(3) if x[i]!=y[i]]
        edge_labels.append(label)
    assert edge_labels==[3,1,2,3,1,2]
    return {"perimeter_labels":edge_labels, "q":[str(x) for x in q], "integer_weights":[35,32,27], "upper_sum":382, "strict_shrink_test":str(tiny)}


def check_algebraic():
    from threshold import critical_formula,rational_squared
    base = (Q(29,5),Q(17,5),Q(13,5),Q(1,10))
    below = (base[0],base[1],Q(12,5),base[3])
    a = (1,1,1)
    assert critical_formula(a,(0,0,0,0)) is None
    assert critical_formula(a,below)==(Q(40,39),(0,1,2),(27347,-42945,17400,-2000))
    assert rational_squared(a,below,critical_formula(a,below)) is None
    assert rational_squared(a,base,critical_formula(a,base))==1
    assert rational_squared(a,[1]*4,critical_formula(a,[1]*4))==3
    counts=Counter()
    rng=Random(143512)
    for _ in range(3600):
        a=tuple(Q(rng.randint(1,7)) for i in range(3))
        B=tuple(Q(rng.randrange(0,36)) for i in range(4))
        if not any(B):
            continue
        data=critical_formula(a,B)
        z0,triple,coeff=data
        assert decide(a,[z0*x for x in B])[0]!="excluded"
        if not triple:
            assert decide(a,[z0*x*(1-Q(1,10**20)) for x in B])[0]=="excluded"
            counts["simple"]+=1
            continue
        counts["cubic"]+=1
        assert coeff[0]>0
        # 复核四个不同自变量处的行列式，足以确定三次多项式的全部系数。
        ratio=None
        V=sum(a_i*a_i for a_i in a)
        for z in (0,Q(2,5),Q(3,7),Q(1),z0):
            c=[]
            for s,t in combinations(triple,2):
                cols=[i for i in range(3) if SIGNS[s][i]==SIGNS[t][i]]
                if len(cols)==1:
                    cols=[i for i in range(3) if i not in cols]
                i,j=cols
                c.append((2*V-z*(B[s]+B[t]))/(4*a[i]*a[j]))
            val=sum(h*z**(3-j) for j,h in enumerate(coeff))
            det=1+2*prod(c)-sum(t*t for t in c)
            if det:
                if ratio is None:
                    ratio=val/det
                assert ratio<0 and val==ratio*det
            else:
                assert val==0
        z=rational_squared(a,B,data)
        if z is not None:
            counts["rational_cubic"]+=1
            assert decide(a,[z*t for t in B])[0]=="triangle"
            assert decide(a,[z*t*(1-Q(1,10**20)) for t in B])[0]=="excluded"
    return dict(counts)


def main():
    if not __debug__:
        raise RuntimeError("核验程序必须启用 assert，请移除 -O。")
    result = {}
    for key,test in (("two_letters",finite_two),("critical_example",check_boundary),("algebraic",check_algebraic),("unequal",check_unequal),("gram",check_gram),("square",check_square)):
        result[key] = test()
        print(key, result[key], flush=True)
    Path(__file__).with_name("checks.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
