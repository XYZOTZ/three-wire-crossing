# 六栏复制表的 Lean 证明

**[Astra](https://github.com/AstraCrossing)** · [研究手稿第 20、21 页](../../六栏复制表的精确分解门槛.pdf#page=20) · [返回六栏复制表](../../README.md)

给两组分别分配 4 项和 1 项，还原不了这张表。两组各给 2 项就够了。保留 4 和 1 这两个上限，任选一组再增加 1 项，也够了。

[FourOne.lean](SixColumns/FourOne.lean) 把最后一句写成了一个更一般的命题。只要 `left` 和 `right` 是非负整数，对任意域 `K`，都有

```lean
theorem one_more (left right : ℕ) :
    Can K (4 + left) (1 + right) 0 0 ↔ 0 < left + right
```

这里 `Can K a b c d` 表示能选出一些函数，使四种分组分别最多用 `a,b,c,d` 个乘积项，全部 64 行都算对。同一项在每行用的是同一对函数。函数值取自 `K`，可以是有理数、实数、复数，也可以是有限域里的数。域是一套可以做加、减、乘、除运算的数，除数须非零。

## Lean 证明了什么

| 定理 | 内容 |
| --- | --- |
| [four_one_vs_two_two](SixColumns/FourOne.lean) | 四项加一项不可行，两项加两项可行。 |
| [classification](SixColumns.lean) | 四个上限可以是任意自然数，顺序任意。排序后满足下表某一行的要求，当且仅当能精确还原。 |
| [minimal_iff](SixColumns.lean) | 四个上限按降序记录时，下表列出了全部逐项最小的分配。任何一组再少一项都不够。 |
| [minimum_four](SixColumns.lean) | 精确分解的总项数至少为 4。 |
| [no_three](SixColumns/Slices.lean) | 三组各一项不可行。这个证明直接在原来的域上进行。 |

| 最大 | 第二大 | 第三大 | 最小 |
| ---: | ---: | ---: | ---: |
| 8 | 0 | 0 | 0 |
| 5 | 1 | 0 | 0 |
| 2 | 2 | 0 | 0 |
| 2 | 1 | 1 | 0 |
| 1 | 1 | 1 | 1 |

[Model.lean](SixColumns/Model.lean) 从六个字母定义 `Can`。三对分别是 $(x,u),(y,v),(z,w)$。文件里的分组按手稿第 4、3、2、1 组排列，方便先写左边为 $(x,y,z)$ 的情形。三个交换定理证明，分组的顺序不会影响答案。

[Constructions.lean](SixColumns/Constructions.lean) 给出五种分配的全部函数，并证明它们逐行成立。Lean 只读取数学定义和证明，运行时无需 Python 生成的表格。

## 两项加两项怎样做到

用 $[x=u]$ 表示相等得 1 分，不等得 0 分。记 $D(x,y)=[y=1]-[x=1]$。前两对字母有一个小恒等式。

$$
[x=u][y=v] = D(x,y)D(u,v)+[x=v][u=y].
$$

代入 0 和 1，逐一检查 16 种情况就能证明。[two_pairs](SixColumns/Constructions.lean) 完成了这一步。右侧第一个乘积采用 $(x,y)$ 和 $(u,v)$，第二个乘积采用 $(x,v)$ 和 $(u,y)$。把等式两边同时乘以

$$
[z=w] = [z=0][w=0]+[z=1][w=1]
$$

再展开，右边的两种分组就各有两个乘积。两边的函数值只需要 0、1 和 −1。

## 四项加一项为什么不够

把左边的三个字母用作行号，右边的三个字母用作列号。目标变成八阶单位矩阵。前四个乘积项合起来可以写成 $UV$，其中矩阵 $U$ 有四列，矩阵 $V$ 有四行。

另一组的一项交换了最后一对字母。把前两对字母各自的左端合并成一个四选一的字母，右端也这样做，行号记作 $(i,j)$，列号记作 $(k,l)$。这项在表中的值为 $A(i,l)B(j,k)$。引入两个二进制字母 $(d,r)$，就能把它写成 $LR$，其中

$$
L_{(i,j),(d,r)} = A(i,d)[r=j],\qquad R_{(d,r),(k,l)} = [d=l]B(r,k).
$$

如果 $UV+LR=I$，把 $U,L$ 并排拼接，把 $V,R$ 上下拼接，就得到两张相乘为单位矩阵的方阵。交换乘法顺序后结果仍是单位矩阵，右下角那一块给出 $RL=I$。

取 $d=0$ 和 $r=1$。计算 $RL$ 的这个对角元素时，每个乘积都要求同一个字母同时等于 0 和 1，因此这个位置等于 0。单位矩阵的对角元素必须等于 1，产生矛盾。

对应的三个定理是 [reverseBlock、twist_obstruction、no_four_one](SixColumns/Blocks.lean)。

## 三组各一项为什么也不够

固定最后一对字母 $(z,w)$，只看剩余四栏。前两项能直接相加，合起来的矩阵秩至多为 2。秩表示最多有多少列彼此线性无关。第三项的系数是 $P_z(x,v)Q_w(y,u)$，其中 $P_z$ 和 $Q_w$ 是二阶矩阵。

1. 在 $(0,0)$ 这个切片上，目标是四阶单位矩阵。若 $P_0$ 不可逆，就能把它拆成一个列向量乘一个行向量。沿用前面的拼接办法，会得到一个秩至多为 1 的二阶单位矩阵，矛盾。故 $P_0$ 可逆。
2. 对 $(1,1)$ 这个切片把行列互换，同理得到 $Q_1$ 可逆。
3. 看 $(0,1)$。此时目标全为零。第三项由两个可逆矩阵组合而成，交换列的顺序后就是它们的克罗内克积，也就是把第一个矩阵的每个数换成该数乘第二个矩阵。得到的矩阵可逆，秩为 4。前两项的秩合计至多为 2，无法把它抵消。

[Slices.lean](SixColumns/Slices.lean) 给出了这三个切片的完整证明。它避开了手稿第 21 页选择代数闭包中根的步骤。

## 怎样复核

用 Lean 4.37.0-rc2 和项目指定的 Mathlib 数学库。在本目录打开终端，已安装 Elan（Lean 版本管理器）时，`lean-toolchain` 会指定 Lean 的版本。首次使用需要联网取得依赖。可先下载用到的预编译文件，缩短等待时间。

```powershell
lake exe cache get Mathlib.LinearAlgebra.Matrix.Rank Mathlib.LinearAlgebra.Matrix.Kronecker Mathlib.Data.Matrix.Block Mathlib.Tactic.FinCases Mathlib.Tactic.Ring Mathlib.Algebra.Field.ZMod
lake build
lake env lean -DwarningAsError=true Check.lean
lake env leanchecker -v SixColumns
```

[Check.lean](Check.lean) 会列出结论和所用公理，并把定理分别用于有理数和二元有限域。七个被检查的定理只依赖 Lean 的标准公理 `propext`、`Classical.choice`、`Quot.sound`。最后一条命令让 Lean 内核重新检查项目中的声明。

## 进一步复核

下面两条命令可以分别运行。第一条命令让 Lean 从空白内核环境重新检查整个模块和它导入的声明，耗时较长。

```powershell
lake env leanchecker --fresh -v SixColumns
```

第二条命令将 [Check.lean](Check.lean) 列出的七条定理和它们依赖的声明直接传给 Nanoda。它使用独立的检查程序。[nanoda.json](nanoda.json) 只允许上面列出的三条公理。在 Linux 的 Bash 终端中，用 Lean 4.37.0-rc2 附带的 Nanoda 0.4.31 共核验了 18,617 条声明，包含这七条定理所依赖的定义和定理。

```bash
lake env leanexport SixColumns -- SixColumns.classification SixColumns.minimum_four SixColumns.minimal_iff SixColumns.four_one_vs_two_two SixColumns.one_more SixColumns.no_three SixColumns.twist_obstruction | lake env nanoda_bin nanoda.json
```

这里完整证明的是手稿的定理 6。大尺寸下的增长指数、相似度极限以及一般矩形矩阵的最优公式仍以手稿中的数学论证为准。
