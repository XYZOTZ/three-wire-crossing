module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
《六栏复制表的精确分解门槛》定理 6，Astra。

三对位置是 (x,u)、(y,v)、(z,w)。依次使用手稿第 4、3、2、1 组，
使得第一种写法恰好是把 (x,y,z) 放在左边，后三种各交换一对。
-/

@[expose] public section

namespace SixColumns

abbrev Bit := Fin 2
abbrev Pair := Bit × Bit
abbrev Triple := Pair × Bit

variable {K : Type*} [Field K] {a b c d : ℕ}

/-- 两个字母相同得一分。 -/
def eqScore (K : Type*) [Field K] (x u : Bit) : K := if x = u then 1 else 0

/-- 一组最多用 n 项。给某项的左右函数恒取零，就能少用一项。 -/
structure Terms (K : Type*) (n : ℕ) where
  left : Fin n → Bit → Bit → Bit → K
  right : Fin n → Bit → Bit → Bit → K

namespace Terms

def value (A : Terms K a) (x y z u v w : Bit) : K :=
  ∑ i, A.left i x y z * A.right i u v w

def blank (K : Type*) [Field K] (n : ℕ) : Terms K n :=
  ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩

def join (A : Terms K a) (B : Terms K b) : Terms K (a+b) :=
  ⟨Fin.append A.left B.left, Fin.append A.right B.right⟩

@[simp] theorem blank_value (n : ℕ) (x y z u v w : Bit) :
    (blank K n).value x y z u v w = 0 := by
  simp [value, blank]

@[simp] theorem empty_value (A : Terms K 0) (x y z u v w : Bit) :
    A.value x y z u v w = 0 := by
  simp [value]

theorem one_value (A : Terms K 1) (x y z u v w : Bit) :
    A.value x y z u v w = A.left 0 x y z * A.right 0 u v w := by
  simp [value]

@[simp] theorem join_value (A : Terms K a) (B : Terms K b) (x y z u v w : Bit) :
    (A.join B).value x y z u v w = A.value x y z u v w + B.value x y z u v w := by
  simp [value, join, Fin.sum_univ_add]

theorem extend (A : Terms K a) (h : a ≤ b) :
    ∃ B : Terms K b, B.value = A.value := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨A.join (blank K m), ?_⟩
  funext x y z u v w
  simp

def xy (A : Terms K a) : Terms K a :=
  ⟨fun i x y z => A.left i y x z, fun i x y z => A.right i y x z⟩

def yz (A : Terms K a) : Terms K a :=
  ⟨fun i x y z => A.left i x z y, fun i x y z => A.right i x z y⟩

def rev (A : Terms K a) : Terms K a := ⟨A.right, A.left⟩

@[simp] theorem xy_value (A : Terms K a) (x y z u v w : Bit) :
    A.xy.value x y z u v w = A.value y x z v u w := rfl

@[simp] theorem yz_value (A : Terms K a) (x y z u v w : Bit) :
    A.yz.value x y z u v w = A.value x z y u w v := rfl

@[simp] theorem rev_value (A : Terms K a) (x y z u v w : Bit) :
    A.rev.value x y z u v w = A.value u v w x y z := by
  simp [rev, value, mul_comm]

end Terms

/-- 四组函数任取域 K 中的值。等式必须对 64 行同时成立。 -/
def Can (K : Type*) [Field K] (a b c d : ℕ) : Prop :=
  ∃ (A : Terms K a) (B : Terms K b) (C : Terms K c) (D : Terms K d),
    ∀ x y z u v w : Bit,
      A.value x y z u v w + B.value x y w u v z +
      C.value x v z u y w + D.value u y z x v w =
      eqScore K x u * eqScore K y v * eqScore K z w

theorem Can.mono {a' b' c' d' : ℕ} (h : Can K a b c d)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d') :
    Can K a' b' c' d' := by
  obtain ⟨A, B, C, D, H⟩ := h
  obtain ⟨A', hA⟩ := A.extend ha
  obtain ⟨B', hB⟩ := B.extend hb
  obtain ⟨C', hC⟩ := C.extend hc
  obtain ⟨D', hD⟩ := D.extend hd
  exact ⟨A', B', C', D', by simpa only [hA, hB, hC, hD] using H⟩

theorem Can.swap12 (h : Can K a b c d) : Can K b a c d := by
  obtain ⟨A, B, C, D, H⟩ := h
  refine ⟨B.xy, A.xy, C.xy.rev, D.xy.rev, ?_⟩
  intro x y z u v w
  have hzw : eqScore K w z = eqScore K z w := by simp [eqScore, eq_comm]
  simp only [Terms.rev_value, Terms.xy_value]
  rw [add_comm (B.value ..), H, hzw, mul_comm (eqScore K y v)]

theorem Can.swap23 (h : Can K a b c d) : Can K a c b d := by
  obtain ⟨A, B, C, D, H⟩ := h
  refine ⟨A.yz, C.yz, B.yz, D.yz, ?_⟩
  intro x y z u v w
  simp only [Terms.yz_value]
  rw [add_right_comm (A.value ..), H, mul_right_comm]

theorem Can.swap34 (h : Can K a b c d) : Can K a b d c := by
  obtain ⟨A, B, C, D, H⟩ := h
  refine ⟨A.xy, B.xy, D.xy, C.xy, ?_⟩
  intro x y z u v w
  simp only [Terms.xy_value]
  rw [add_right_comm (_ + _), H, mul_comm (eqScore K y v)]

end SixColumns
