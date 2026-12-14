import argparse
import json
from fractions import Fraction as Q
from itertools import combinations
from math import prod, gcd, lcm


# 每行选择三对位置中的一端。颠倒所有符号得到同一种分组。
SIGNS = ((-1, 1, 1), (1, -1, 1), (1, 1, -1), (1, 1, 1))
PAIRS = tuple(combinations(range(4), 2))
TRIPLES = tuple(combinations(range(4), 3))


def axes(s, t):
    same = tuple(i for i in range(3) if SIGNS[s][i] == SIGNS[t][i])
    return same if len(same) == 2 else tuple(i for i in range(3) if i not in same)


AXES = {pair: axes(*pair) for pair in PAIRS}


def decide(a, B):
    """a 是字母数的三个指数，B 是四个项数指数的平方。输入为整数或 Fraction。"""
    a = tuple(map(Q, a))
    B = tuple(map(Q, B))
    if len(a) != 3 or len(B) != 4 or min(a) <= 0 or min(B) < 0:
        raise ValueError("需要三个正的尺寸指数和四个非负的项数指数平方。")
    V = sum(x*x for x in a)
    for i, value in enumerate(B):
        if value >= sum(a)**2:
            return "single", (i,)
    c = {}
    for pair, (i, j) in AXES.items():
        s, t = pair
        c[pair] = (2*V - B[s] - B[t]) / (4*a[i]*a[j])
        if c[pair] <= -1:
            return "pair", pair
    for triple in TRIPLES:
        x, y, z = sorted(c[p] for p in combinations(triple, 2))
        if y+z < 0 and 1+2*x*y*z <= x*x+y*y+z*z:
            return "triangle", triple
    if sum(B) >= 4*V:
        return "four", (0, 1, 2, 3)
    return "excluded", ()


def critical_interval(a, B, digits=10):
    """给出临界倍数的十进制上下界。下端不可行，上端可行。"""
    if digits < 0:
        raise ValueError("小数位数不能为负。")
    a = tuple(map(Q, a))
    B = tuple(map(Q, B))
    decide(a, B)
    if max(B) == 0:
        return None
    scale = 10**digits

    def enough(tick):
        square = Q(tick, scale)**2
        return decide(a, tuple(x*square for x in B))[0] != "excluded"

    low, high = 0, scale
    while not enough(high):
        high *= 2
    while high - low > 1:
        mid = (high + low)//2
        if enough(mid):
            high = mid
        else:
            low = mid
    return Q(low, scale), Q(high, scale)


def critical_formula(a, B):
    """返回临界倍数平方的简单上界、唯一活跃的三元组和降幂排列的整系数。"""
    a, B = tuple(map(Q,a)), tuple(map(Q,B))
    decide(a,B)
    if not any(B):
        return None
    V = sum(x*x for x in a)
    upper = min([sum(a)**2/max(B), 4*V/sum(B)] +
                [(2*V+4*a[i]*a[j])/(B[s]+B[t])
                 for (s,t),(i,j) in AXES.items() if B[s]+B[t]>0])
    slopes = {pair: (2*V/(4*a[i]*a[j]), (B[pair[0]]+B[pair[1]])/(4*a[i]*a[j]))
              for pair,(i,j) in AXES.items()}
    active = []
    for triple in TRIPLES:
        entries = [slopes[p] for p in combinations(triple,2)]
        x,y,z = sorted(c-upper*s for c,s in entries)
        if y+z<0 and 1+2*x*y*z < x*x+y*y+z*z:
            active.append((triple,entries))
    if not active:
        return upper,(),()
    (triple,entries), = active
    (x,u),(y,v),(z,w) = entries
    # 展开负的行列式。三个参数分别为 x-uT、y-vT、z-wT。
    coeff = [2*u*v*w,
             u*u+v*v+w*w-2*(x*v*w+y*u*w+z*u*v),
             2*(u*y*z+v*x*z+w*x*y-x*u-y*v-z*w),
             x*x+y*y+z*z-1-2*x*y*z]
    unit = lcm(*(c.denominator for c in coeff))
    integers = [int(c*unit) for c in coeff]
    factor = gcd(*integers)
    return upper,triple,tuple(c//factor for c in integers)


def rational_squared(a,B,formula):
    """若指定根是有理数，用有理根定理和二分精确恢复。"""
    high,triple,coeff = formula
    if not triple:
        return high
    low = Q(0)
    cap = coeff[0]
    if cap <= 0:
        raise ArithmeticError("活跃的三次式需要三个正斜率。")
    while (high-low)*(2*cap**2) >= 1:
        mid = (high+low)/2
        if decide(a,[mid*Q(v) for v in B])[0] == "excluded":
            low = mid
        else:
            high = mid
    root = ((low+high)/2).limit_denominator(cap)
    value = sum(c*root**(3-i) for i,c in enumerate(coeff))
    if low < root <= high and value==0 and decide(a,[root*Q(v) for v in B])[0] != "excluded":
        return root
    return None


def describe_threshold(a,B):
    formula = critical_formula(a,B)
    if formula is None:
        return "任意有限倍数都不够"
    exact = rational_squared(a,B,formula)
    if exact is not None:
        return {"临界倍数平方":str(exact)}
    upper,triple,(p,q,r,s) = formula
    return {"临界倍数平方":f"方程在开区间 (0, {upper}) 中的最大实根",
            "方程":f"{p}z^3 {q:+d}z^2 {r:+d}z {s:+d} = 0",
            "涉及分组":[i+1 for i in triple]}


def binary_equal(B):
    """等尺寸时，文中两次合并的四项判据。"""
    A, C, D, E = sorted(map(Q, B), reverse=True)
    S = A + C + D
    if A >= 9 or A+C >= 10 or S+E >= 12:
        return True
    for x in (A, C, D):
        # S+(sqrt(x)-2)^2 >= 12 且 sqrt(x) >= 1。
        if x >= 1 and S+x >= 8 and (S+x-8)**2 >= 16*x:
            return True
    return False


def equal_dimension_certificate(B):
    """用补齐到 12 的平方长度构造等尺寸情形的独立判据。"""
    B = sorted(map(Q, B), reverse=True)
    if sum(B) >= 12:
        return True
    for j in range(4):
        level = (12-sum(B[:j]))/(4-j) if j else Q(3)
        if level >= B[j]:
            break
    q = [max(x, level) for x in B]
    assert sum(q) == 12
    c = [(6-q[i]-q[j])/4 for i,j in combinations(range(3), 2)]
    det = 1 + 2*prod(c) - sum(x*x for x in c)
    return max(map(abs, c)) >= 1 or det <= 0


def main():
    parser = argparse.ArgumentParser(description="检验六栏复制表的渐近项数上限。输入支持整数、有限小数或分数。")
    parser.add_argument("--a", nargs=3, type=Q, default=(1,1,1), help="三对字母数的指数，默认为 1 1 1。")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--b", nargs=4, type=Q, help="四个项数上限的指数，顺序为 -++、+-+、++-、+++。")
    group.add_argument("--b2", nargs=4, type=Q, help="直接输入四个项数指数的平方。")
    parser.add_argument("--digits", type=int, default=10)
    args = parser.parse_args()
    if args.b is not None and min(args.b) < 0:
        parser.error("项数指数不能为负。")
    B = args.b2 if args.b2 is not None else [x*x for x in args.b]
    code, indices = decide(args.a, B)
    names = {"single":"单组", "pair":"两组", "triangle":"三角形", "four":"四组总和", "excluded":"严格排除"}
    result = {
        "字母数指数": list(map(str, args.a)),
        "项数指数平方": list(map(str, B)),
        "渐近精确分解可行": code != "excluded",
        "命中判据": names[code],
        "涉及分组": [i+1 for i in indices],
    }
    bounds = critical_interval(args.a, B, args.digits)
    if bounds is None:
        result["临界倍数"] = "任意有限倍数都不够"
    else:
        result["精确门槛"] = describe_threshold(args.a,B)
        unit = 10**args.digits
        def decimal_text(x):
            whole, tail = divmod(int(x*unit), unit)
            return f"{whole}.{tail:0{args.digits}d}" if args.digits else str(whole)
        result["临界倍数所在区间"] = f"({decimal_text(bounds[0])}, {decimal_text(bounds[1])}]"
    if tuple(args.a) == (1,1,1):
        result["两次合并判据通过"] = binary_equal(B)
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
