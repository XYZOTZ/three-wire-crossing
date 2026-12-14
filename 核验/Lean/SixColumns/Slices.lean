module

public import SixColumns.Blocks
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
排除三组各用一项。只需比较 z=w=0、z=w=1、z=0 且 w=1 这三个切片。
-/

@[expose] public section

namespace SixColumns
open Matrix
open scoped Kronecker

variable {K : Type*} [Field K]

/-- 二阶矩阵行列式为零时，任选一个非零元素就能分出行因子和列因子。 -/
theorem split_singular (A : Matrix Bit Bit K) (h : A.det = 0) :
    ∃ a g : Bit → K, ∀ i j, A i j = a i * g j := by
  rw [Matrix.det_fin_two, sub_eq_zero] at h
  have minor (i j x y : Bit) : A i j * A x y = A i y * A x j := by
    fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;>
      first | rfl | exact mul_comm _ _ | exact h | exact h.symm |
        exact (mul_comm _ _).trans (h.trans (mul_comm _ _)) |
        exact (mul_comm _ _).trans (h.symm.trans (mul_comm _ _))
  by_cases nz : ∃ x y, A x y ≠ 0
  · obtain ⟨x,y,hn⟩ := nz
    refine ⟨fun i => A i y, fun j => A x j / A x y, ?_⟩
    intro i j
    rw [← mul_div_assoc, eq_div_iff hn, minor]
  · refine ⟨fun _ => 0, fun _ => 0, ?_⟩
    intro i j
    rw [zero_mul]
    exact of_not_not fun hn => nz ⟨i,j,hn⟩

/-- 对角切片的跨组项左因子必须可逆，否则反向乘积只有至多一维的像。 -/
theorem diag_left (U : Matrix Pair Bit K) (V : Matrix Bit Pair K) (A B : Matrix Bit Bit K)
    (h : U * V + twist A B = 1) : A.det ≠ 0 := by
  intro hs
  obtain ⟨a, g, hg⟩ := split_singular A hs
  let L : Matrix Pair Bit K := Matrix.of fun p r => if r = p.2 then a p.1 else 0
  let R : Matrix Bit Pair K := Matrix.of fun r q => B r q.1 * g q.2
  have hLR : L * R = twist A B := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [L, R, Matrix.mul_apply, ite_mul, twist, hg]
    ring
  rw [← hLR] at h
  have rev := reverseBlock U V L R (by decide) h
  let f : Bit → K := fun i => ∑ k, B i k * a k
  have outer : R * L = Matrix.vecMulVec f g := by
    ext i j
    simp [L, R, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, f, Matrix.vecMulVec_apply]
    ring
  rw [rev] at outer
  have bound := Matrix.rank_vecMulVec_le f g
  rw [← outer, Matrix.rank_one] at bound
  exact (by decide : ¬ Fintype.card Bit ≤ 1) bound

theorem diag_right (U : Matrix Pair Bit K) (V : Matrix Bit Pair K) (A B : Matrix Bit Bit K)
    (h : U * V + twist A B = 1) : B.det ≠ 0 := by
  have swap : (twist A B)ᵀ = twist Bᵀ Aᵀ := by
    ext ⟨i,j⟩ ⟨k,l⟩
    exact mul_comm _ _
  have ht := congrArg Matrix.transpose h
  rw [transpose_add, transpose_mul, swap, transpose_one] at ht
  simpa only [det_transpose] using diag_left Vᵀ Uᵀ Bᵀ Aᵀ ht

/-- 非对角切片的目标全为零。跨组因子都可逆时，它的秩为 4，另外两项无法抵消。 -/
theorem off_diag (U : Matrix Pair Bit K) (V : Matrix Bit Pair K) (A B : Matrix Bit Bit K)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) : U * V + twist A B ≠ 0 := by
  intro h
  have full : (twist A B).rank = Fintype.card Pair := by
    have prod : (A ⊗ₖ B).det ≠ 0 := by
      rw [Matrix.det_kronecker]
      exact mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB)
    have swap : twist A B =
        (A ⊗ₖ B).submatrix (Equiv.refl Pair) (Equiv.prodComm Bit Bit) := by
      ext ⟨i,j⟩ ⟨k,l⟩
      rfl
    rw [swap, Matrix.rank_submatrix, Matrix.rank_of_det_ne_zero prod]
  have he : U * (-V) = twist A B := by
    rw [Matrix.mul_neg]
    exact neg_eq_iff_add_eq_zero.mpr h
  have bound := (Matrix.rank_mul_le_left U (-V)).trans (Matrix.rank_le_card_width U)
  rw [he, full] at bound
  exact (by decide : ¬ Fintype.card Pair ≤ Fintype.card Bit) bound

/-- 固定最后一对字母。两项同向排列，第三项交叉排列。 -/
theorem no_three (K : Type*) [Field K] : ¬ Can K 1 1 1 0 := by
  rintro ⟨A,B,C,D,H⟩
  let U (z w : Bit) : Matrix Pair Bit K := Matrix.of fun p i =>
    if i = 0 then A.left 0 p.1 p.2 z else B.left 0 p.1 p.2 w
  let V (z w : Bit) : Matrix Bit Pair K := Matrix.of fun i q =>
    if i = 0 then A.right 0 q.1 q.2 w else B.right 0 q.1 q.2 z
  let P (z : Bit) : Matrix Bit Bit K := Matrix.of fun i j => C.left 0 i j z
  let Q (w : Bit) : Matrix Bit Bit K := Matrix.of fun i j => C.right 0 j i w
  have slices (z w : Bit) :
      U z w * V z w + twist (P z) (Q w) = if z = w then 1 else 0 := by
    ext ⟨x,y⟩ ⟨u,v⟩
    have he := H x y z u v w
    simp only [Terms.empty_value, add_zero, Terms.one_value] at he
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [U, V, P, Q, twist, Matrix.of_apply, ite_true, one_ne_zero, ite_false, he]
    by_cases hz : z = w
    · simp [hz, Matrix.one_apply, eqScore, ite_and]
      split_ifs <;> rfl
    · simp [hz, eqScore]
  have p := diag_left (U 0 0) (V 0 0) (P 0) (Q 0) (by simpa using slices 0 0)
  have q := diag_right (U 1 1) (V 1 1) (P 1) (Q 1) (by simpa using slices 1 1)
  exact off_diag (U 0 1) (V 0 1) (P 0) (Q 1) p q (by simpa using slices 0 1)

end SixColumns
