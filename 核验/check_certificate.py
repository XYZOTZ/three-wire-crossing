import argparse
from fractions import Fraction as Q
import json
from pathlib import Path


# 本文件只依赖 Python 标准库。它直接核对内积或分离不等式，不调用判定程序。
CUTS = ((-1,1,1),(1,-1,1),(1,1,-1),(1,1,1))


def require(statement, reason):
    if not statement:
        raise ValueError(reason)


def read_list(obj,key,size):
    values = obj[key]
    require(isinstance(values,list) and len(values)==size and all(isinstance(v,str) for v in values),
            f"{key} 必须是长度为 {size} 的有理数字符串列表。")
    return tuple(Q(v) for v in values)


def principal_minors(M):
    a,x,y = M[0]
    _,b,z = M[1]
    _,_,c = M[2]
    return (a,b,c,a*b-x*x,a*c-y*y,b*c-z*z,
            a*b*c+2*x*y*z-a*z*z-b*y*y-c*x*x)


def examine(obj):
    a = read_list(obj,"a",3)
    B = read_list(obj,"b2",4)
    require(min(a)>0 and min(B)>=0,"字母数指数应为正，项数指数平方不能为负。")
    vectors = [[x*s for x,s in zip(a,row)] for row in CUTS]
    if "g12_g13_g23" in obj:
        require(set(obj)=={"a","b2","g12_g13_g23"},"内积证书字段有误。")
        x,y,z = read_list(obj,"g12_g13_g23",3)
        G = ((1,x,y),(x,1,z),(y,z,1))
        require(min(principal_minors(G))>0,"内积矩阵不满足正定条件。")
        q = [sum(v[i]*G[i][j]*v[j] for i in range(3) for j in range(3)) for v in vectors]
        gap = min(v-b for v,b in zip(q,B))
        require(gap>0,"四个平方长度没有全部严格超出上限。")
        return {"feasible":False,"q":list(map(str,q)),"min_square_gap":str(gap),
                "decay_exponent_lower_bound":str(gap**2/(24*sum(a)**3))}

    require(set(obj)=={"a","b2","lambda","diagonal"},"分离证书字段有误。")
    weights = read_list(obj,"lambda",4)
    diagonal = read_list(obj,"diagonal",3)
    require(min(weights)>=0 and max(weights)>0,"分离权重须非负，且不能全为零。")
    M = [[(diagonal[i] if i==j else 0) -
          sum(l*v[i]*v[j] for l,v in zip(weights,vectors)) for j in range(3)] for i in range(3)]
    require(min(principal_minors(M))>=0,"对角矩阵与加权和之差不满足半正定条件。")
    rhs = sum(l*b for l,b in zip(weights,B))
    require(sum(diagonal)<=rhs,"对角线之和超过预算。")
    return {"feasible":True,"upper_bound":str(sum(diagonal)), "weighted_budget":str(rhs)}


def main():
    parser = argparse.ArgumentParser(description="检查手稿第 18、19 页的有理数证书。无需生成程序。")
    parser.add_argument("path",type=Path)
    args = parser.parse_args()
    report = examine(json.loads(args.path.read_text(encoding="utf-8-sig")))
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    main()
