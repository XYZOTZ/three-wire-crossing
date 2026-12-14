import argparse
from fractions import Fraction as Q
from itertools import combinations
import json
from math import gcd, lcm
from pathlib import Path

from threshold import AXES, SIGNS, decide
from check_certificate import examine


def primitive(values):
    unit = lcm(*(x.denominator for x in values))
    integers = [int(x*unit) for x in values]
    scale = Q(unit,gcd(*integers))
    return [x*scale for x in values], scale


def separator(a, B, kind, indices):
    # 用三个对角项消去所有内积变量。核验者只需判断一个三阶矩阵半正定。
    lam = [Q(int(i in indices)) for i in range(4)]
    d = [len(indices)*x*x for x in a]
    if kind == "single":
        d = [sum(a)*x for x in a]
    elif kind == "pair":
        i,j = AXES[indices]
        d[i] += 2*a[i]*a[j]
        d[j] += 2*a[i]*a[j]
    elif kind == "triangle":
        missing, = set(range(4)) - set(indices)
        order = [None]*3
        for row in indices:
            column = [x*y for x,y in zip(SIGNS[row],SIGNS[missing])]
            if sum(column) < 0:
                column = [-s for s in column]
            order[column.index(-1)] = row
        V = sum(x*x for x in a)
        x,y,z = ((2*V-B[order[i]]-B[order[j]])/(4*a[i]*a[j])
                 for i,j in combinations(range(3),2))
        w = (x*z-y, x*y-z, 1-x*x)
        t = [v/l for v,l in zip(w,a)]
        for i, row in enumerate(order):
            lam[row] = t[i]*(sum(t)-t[i])
        lam,scale = primitive(lam)
        d = [l*l*sum(lam)+2*scale*v*v for v,l in zip(w,a)]
    elif kind != "four":
        raise ValueError(kind)
    return {"lambda":list(map(str,lam)), "diagonal":list(map(str,d))}


def inner_products(a,B):
    # 先留出正余量。然后依次抬高三个下界，把未知的严格解限定在一个小盒子内。
    V = sum(x*x for x in a)
    margin = (4*V-sum(B))/8
    while decide(a, [v+margin for v in B])[0] != "excluded":
        margin /= 2
    alpha = margin/(8*V)
    width = alpha*min(a)**2/2
    bounds = [v+margin for v in B]
    for i in range(3):
        upper = 4*V
        while upper-bounds[i] > width:
            mid = (bounds[i]+upper)/2
            trial = bounds.copy()
            trial[i] = mid
            if decide(a,trial)[0] == "excluded":
                bounds[i] = mid
            else:
                upper = mid
    # 用单位矩阵给最小特征值留出余量，不需要浮点特征值分解。
    g = [(1-alpha)*(2*V-bounds[i]-bounds[j])/(4*a[i]*a[j])
         for i,j in combinations(range(3),2)]
    # 先在粗网格上尝试更简短的分数，严格不等式保证不断细分后必会成功。
    scale = 1
    while True:
        x,y,z = (Q(round(v*scale),scale) for v in g)
        if max(abs(x),abs(y),abs(z)) < 1 and 1+2*x*y*z > x*x+y*y+z*z:
            q = [V+2*(i*j*a[0]*a[1]*x + i*k*a[0]*a[2]*y + j*k*a[1]*a[2]*z)
                 for i,j,k in SIGNS]
            if all(v>lower for v,lower in zip(q,B)):
                return {"g12_g13_g23":list(map(str,(x,y,z)))}
        scale *= 2


def issue(a,B):
    a,B = tuple(map(Q,a)), tuple(map(Q,B))
    kind,indices = decide(a,B)
    witness = inner_products(a,B) if kind == "excluded" else separator(a,B,kind,indices)
    result = {"a":list(map(str,a)), "b2":list(map(str,B)), **witness}
    decision = examine(result)
    if decision["feasible"] != (kind != "excluded"):
        raise ArithmeticError("判据与独立核验不符。")
    return result


def main():
    parser = argparse.ArgumentParser(description="为六栏精确分解问题生成一份可独立核验的有理数证书。")
    parser.add_argument("--a", nargs=3, type=Q, default=(1,1,1))
    parser.add_argument("--b2", nargs=4, type=Q, required=True)
    parser.add_argument("--save", type=Path, help="另存为 JSON 文件。")
    args = parser.parse_args()
    result = json.dumps(issue(args.a,args.b2), indent=2) + "\n"
    if args.save:
        args.save.write_text(result,encoding="utf-8")
    print(result,end="")


if __name__ == "__main__":
    main()
