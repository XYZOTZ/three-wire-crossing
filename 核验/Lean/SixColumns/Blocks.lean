module

public import SixColumns.Model

/-!
两种分组的下界。等式 UV + LR = I 若恰好用完与矩阵阶数相同的列数，
把两块横向和纵向拼接，就得到一对互逆的方阵，因而 RL = I。
-/

@[expose] public section

namespace SixColumns
open Matrix
variable {K : Type*} [Field K]

theorem reverseBlock {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] [DecidableEq S]
    (U : Matrix I J K) (V : Matrix J I K) (L : Matrix I S K) (R : Matrix S I K)
    (size : Fintype.card I = Fintype.card J + Fintype.card S)
    (h : U * V + L * R = 1) : R * L = 1 := by
  let e : I ≃ J ⊕ S := Fintype.equivOfCardEq (by rw [Fintype.card_sum, size])
  rw [← Matrix.fromCols_mul_fromRows] at h
  have hf := (Matrix.mul_eq_one_comm_of_equiv e).mp h
  rw [Matrix.fromRows_mul_fromCols] at hf
  ext i j
  simpa only [fromBlocks_apply₂₂, Matrix.one_apply, Sum.inr.injEq] using
    congrArg (fun M => M (Sum.inr i) (Sum.inr j)) hf

/-- 跨组的一项。行标 (i,j)、列标 (k,l)，系数为 A(i,l) B(j,k)。 -/
def twist {M N : Type*} (A : Matrix M N K) (B : Matrix N M K) :
    Matrix (M × N) (M × N) K :=
  Matrix.of fun p q => A p.1 q.2 * B p.2 q.1

/-- 第二对至少有两个字母时，恰好补足列数的分解必然失败。 -/
theorem twist_obstruction {M N J : Type*}
    [Fintype M] [Fintype N] [Fintype J] [DecidableEq M] [DecidableEq N]
    [DecidableEq J] [Nontrivial N]
    (U : Matrix (M × N) J K) (V : Matrix J (M × N) K)
    (A : Matrix M N K) (B : Matrix N M K)
    (size : Fintype.card (M × N) = Fintype.card J + Fintype.card (N × N)) :
    U * V + twist A B ≠ 1 := by
  let L : Matrix (M × N) (N × N) K :=
    Matrix.of fun p t => if t.2 = p.2 then A p.1 t.1 else 0
  let R : Matrix (N × N) (M × N) K :=
    Matrix.of fun t q => if t.1 = q.2 then B t.2 q.1 else 0
  have hLR : L * R = twist A B := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [L, R, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, twist]
  intro h
  rw [← hLR] at h
  have rev := reverseBlock U V L R size h
  obtain ⟨d, r, hdr⟩ := exists_pair_ne N
  have zero : (R * L) (d,r) (d,r) = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ _
    by_cases h : d = j
    · simp [R, L, ← h, Ne.symm hdr]
    · simp [R, L, h]
  rw [rev, Matrix.one_apply_eq] at zero
  exact one_ne_zero zero

theorem score_one (x y z u v w : Bit) :
    eqScore K x u * eqScore K y v * eqScore K z w =
      (1 : Matrix Triple Triple K) ((x,y),z) ((u,v),w) := by
  simp [Matrix.one_apply, eqScore, ite_and]
  split_ifs <;> rfl

def leftMat {n : ℕ} (A : Terms K n) : Matrix Triple (Fin n) K :=
  Matrix.of fun p i => A.left i p.1.1 p.1.2 p.2

def rightMat {n : ℕ} (A : Terms K n) : Matrix (Fin n) Triple K :=
  Matrix.of fun i p => A.right i p.1.1 p.1.2 p.2

theorem single_needs_eight {a : ℕ} (h : Can K a 0 0 0) : 8 ≤ a := by
  obtain ⟨A, B, C, D, H⟩ := h
  have hAV : leftMat A * rightMat A = 1 := by
    ext ⟨⟨x,y⟩,z⟩ ⟨⟨u,v⟩,w⟩
    have h := H x y z u v w
    simp only [Terms.empty_value, add_zero, score_one] at h
    exact h
  have bound := (Matrix.rank_mul_le_left (leftMat A) (rightMat A)).trans
    (Matrix.rank_le_card_width (leftMat A))
  rw [hAV, Matrix.rank_one] at bound
  simpa [Triple, Pair, Bit] using bound

theorem no_four_one (K : Type*) [Field K] : ¬ Can K 4 1 0 0 := by
  rintro ⟨A,B,C,D,H⟩
  let P : Matrix Pair Bit K := Matrix.of fun p t => B.left 0 p.1 p.2 t
  let Q : Matrix Bit Pair K := Matrix.of fun t q => B.right 0 q.1 q.2 t
  apply twist_obstruction (leftMat A) (rightMat A) P Q (by decide)
  ext ⟨⟨x,y⟩,z⟩ ⟨⟨u,v⟩,w⟩
  have h := H x y z u v w
  simp only [Terms.empty_value, add_zero, Terms.one_value, score_one] at h
  exact h

end SixColumns
