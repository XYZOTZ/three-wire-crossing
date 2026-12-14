import json
from pathlib import Path

import sympy as sp


def confirm(expr):
    assert sp.cancel(sp.expand(expr)) == 0


def symbolic():
    x,y,z = sp.symbols("x y z")
    a,b,c = sp.symbols("a b c", positive=True)
    v = a*a+b*b+c*c
    L = sp.Matrix([[1,x,y],[x,1,z],[y,z,1]])
    w = sp.Matrix([x*z-y,x*y-z,1-x*x])
    assert (L*w).applyfunc(sp.expand) == sp.Matrix([0,0,sp.expand(L.det())])
    confirm(L.det() - (1+2*x*y*z-x*x-y*y-z*z))

    d,e,f=sp.symbols("d e f")
    G = sp.Matrix([[1,d,e],[d,1,f],[e,f,1]])
    s = sp.ones(3)-2*sp.eye(3)
    q = (s*sp.diag(a,b,c)*G*sp.diag(a,b,c)*s.T).diagonal().T
    q4 = (sp.Matrix([a,b,c]).T*G*sp.Matrix([a,b,c]))[0]
    confirm(sum(q)+q4-4*v)
    limits = sp.Matrix([v-2*a*b*x-2*a*c*y+2*b*c*z,
                        v-2*a*b*x+2*a*c*y-2*b*c*z,
                        v+2*a*b*x-2*a*c*y-2*b*c*z])
    t = sp.diag(1/a,1/b,1/c)*w
    lam = sp.Matrix([u*(sum(t)-u) for u in t])
    confirm((lam.T*(q-limits))[0]-2*(w.T*(L-G)*w)[0])
    # 六边形的线性恒等式对每个平面坐标单独成立。
    vectors = sp.Matrix([d,e,f])
    halves = (sp.ones(3)-sp.eye(3))*vectors/2
    assert (s*halves-vectors).applyfunc(sp.expand)==sp.zeros(3,1)

    # 检查 D 对两个变量做反向移动时的导数。
    D = L.det()
    confirm(sp.diff(D,x)-sp.diff(D,y)+2*(x-y)*(1+z))
    h,u,r = sp.symbols("h u r")
    B = ((2+h)**2,4-3*h*h,(2-h)**2)
    cs = [(6*r-B[i]-B[j])/(4*r) for i,j in ((1,2),(0,2),(0,1))]
    P=sp.cancel(4*r**3*D.subs(dict(zip((x,y,z),cs)),simultaneous=True)).expand().subs(h**2,u)
    confirm(P.subs(r,1)+u*(u-1)**2)
    confirm(sp.diff(P,r)-6*(u+ r-2)*(-u+2*r-8))
    F=297*r**3-3132*r**2+10800*r-8000
    disc=sp.discriminant(P,u)
    confirm(disc-16*(r-4)*(r-1)**2*F)
    poly=sp.Poly(F,r)
    assert poly.count_roots(1,sp.Rational(12,11))==1
    lo=sp.Rational(10032280336933,10**13)
    hi=sp.Rational(10032280336934,10**13)
    assert F.subs(r,lo**2) < 0 < F.subs(r,hi**2)
    root=next(y for y in sp.nroots(F,n=54) if y.is_real and 1<y<sp.Rational(12,11))
    # 较小的临界点是三次多项式关于 u 的局部最小点。
    roots=sp.nroots(sp.diff(P,u).subs(r,root),n=40)
    u_star=min(roots)
    assert 0 < u_star < 1
    assert abs(P.subs({r:root,u:u_star}))<sp.Rational(1,10**28)
    # 第 22 页的例子。精确判定临界倍数的次数确实为 6。
    Z=sp.Symbol("Z")
    cub=27347*Z**3-42945*Z**2+17400*Z-2000
    cs=[(30-t*Z)/20 for t in (46,41,29)]
    confirm(cub+2000*(1+2*sp.prod(cs)-sum(v*v for v in cs)))
    assert sp.Poly(cub,Z,modulus=7).is_irreducible
    assert sp.Poly(cub.subs(Z,Z**2),Z).is_irreducible
    assert sp.Poly(cub,Z).count_roots(1,sp.Rational(40,39))==1
    assert sp.Poly(cub.subs(Z,Z**2),Z).count_roots(
        sp.Rational(10069942314,10**10),sp.Rational(10069942315,10**10))==1
    return {
        "degree_six":"irreducible over Q",
        "triangular_certificate":"exact identity",
        "hexagon_inverse":"exact identity",
        "extreme_determinant":str(P),
        "discriminant":str(sp.factor(disc)),
        "ratio_interval":[str(lo),str(hi)],
        "ratio_approx":str(sp.N(sp.sqrt(root),26)),
        "u_approx":str(sp.N(u_star,22)),
        "example_exponents":[str(sp.N(sp.sqrt(val.subs(h,sp.sqrt(u_star))/root),19)) for val in B]+["0"],
    }


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("核验程序必须启用 assert，请移除 -O。")
    result=symbolic()
    output=json.dumps(result, indent=2)+"\n"
    print(output,end="")
    Path(__file__).with_name("symbolic.json").write_text(output, encoding="utf-8")
