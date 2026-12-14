import argparse
import json
from collections import Counter
from itertools import permutations, product
from pathlib import Path

from threshold import SIGNS


WORDS = tuple(product(range(2),repeat=3))
FRONTIER = ((1,1,1,1),(2,1,1,0),(2,2,0,0),(5,1,0,0),(8,0,0,0))


def index(bits):
    return 4*bits[0] + 2*bits[1] + bits[2]


def basis(word):
    return [int(x == word) for x in WORDS]


def standard_forms():
    # 每一项由分组编号和左右两个八维向量指定，向量的下标依次为 000 到 111。
    def direct(z,group=4):
        v = [(y-x)*int(t==z) for x,y,t in WORDS]
        return [group,v,v]

    def crossed(z,group=2):
        v = [int(x==y and t==z) for x,y,t in WORDS]
        return [group,v,v]

    full = [[4,basis(word),basis(word)] for word in WORDS]
    return [
        [crossed(1,1),crossed(0),direct(1,3),direct(0)],
        [crossed(1,1),crossed(0),direct(1),direct(0)],
        [crossed(1),crossed(0),direct(1),direct(0)],
        [crossed(0),direct(0)]+[t for t,word in zip(full,WORDS) if word[2]==1],
        full
    ]


def action(order,flips):
    # 交换同一对的两端或改变三对的顺序，并统一左右两边的朝向。
    rows = []
    for signs in SIGNS:
        new = tuple(signs[j]*flips[i] for i,j in enumerate(order))
        swap = new not in SIGNS
        label = SIGNS.index(tuple(-s for s in new) if swap else new)+1
        rows.append((label,swap))
    indices = [index(tuple(bits[order.index(i)] for i in range(3))) for bits in WORDS]
    return rows,indices


def transform(terms,rows,indices):
    output = []
    for label,left,right in terms:
        target,swap = rows[label-1]
        if swap:
            left,right = right,left
        output.append([target,[left[i] for i in indices],[right[i] for i in indices]])
    return sorted(output)


def counts(terms):
    freq = Counter(t[0] for t in terms)
    return tuple(freq[i] for i in range(1,5))


def all_forms():
    forms = {}
    base = standard_forms()
    assert [tuple(sorted(counts(f),reverse=True)) for f in base] == list(FRONTIER)
    for order, flips in product(permutations(range(3)),product((1,-1),repeat=3)):
        rows,indices = action(order,flips)
        for terms in base:
            oriented = transform(terms,rows,indices)
            forms.setdefault(counts(oriented),oriented)
    return forms


def verify_form(terms):
    for p,n in product(WORDS,repeat=2):
        result = 0
        for label,left,right in terms:
            choices = SIGNS[label-1]
            u = [x if s==1 else y for x,y,s in zip(p,n,choices)]
            v = [y if s==1 else x for x,y,s in zip(p,n,choices)]
            result += left[index(u)]*right[index(v)]
        assert result == int(p==n)


def feasible(caps):
    u,v,w,z = sorted(caps,reverse=True)
    return z>=1 or (u>=2 and w>=1) or v>=2 or (u>=5 and v>=1) or u>=8


def find(caps,forms):
    if len(caps)!=4 or min(caps)<0:
        raise ValueError("请给出四个非负整数上限。")
    for count in sorted(forms,key=lambda c:(sum(c),c)):
        if all(v<=b for v,b in zip(count,caps)):
            return forms[count]
    return None


def verify(forms):
    # 枚举所有位置排列和完整整数范围。大于 8 的上限等价于 8。
    assert set(forms)=={p for family in FRONTIER for p in permutations(family)}
    for terms in forms.values():
        verify_form(terms)
    histogram = Counter()
    for caps in product(range(9),repeat=4):
        terms = find(caps,forms)
        assert (terms is not None)==feasible(caps)
        histogram[str(len(terms)) if terms else "infeasible"]+=1
    print(json.dumps({"decompositions":len(forms),"integer_entry_checks":len(forms)*64,
                      "budget_vectors":sum(histogram.values()),"minimum_total":histogram},indent=2))
    data = [{"counts":key,"terms":forms[key]} for key in sorted(forms,key=lambda c:(sum(c),c))]
    Path(__file__).with_name("binary_forms.json").write_text(
        json.dumps(data,separators=(",",":"))+"\n",encoding="utf-8")


def main():
    if not __debug__:
        raise RuntimeError("运行核验时请勿设置 -O。")
    parser = argparse.ArgumentParser(description="检查每栏只有 0 或 1 时的所有整数分配。")
    parser.add_argument("--caps",type=int,nargs=4,help="四种分组的项数上限，不填时核验所有方案。")
    args=parser.parse_args()
    forms = all_forms()
    if args.caps is None:
        verify(forms)
        return
    terms=find(args.caps,forms)
    if terms is None:
        print("无法精确还原，排除证明见手稿第 20、21 页。")
        return
    verify_form(terms)
    print("各组实际用量",counts(terms))
    print("每项依次给出分组编号、左边向量、右边向量。下标顺序为 000 到 111。")
    print(json.dumps(terms))


if __name__=="__main__":
    main()
