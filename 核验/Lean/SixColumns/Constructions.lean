module

public import SixColumns.Model

/-!
五种最小分配的构造。每个函数只取 0、1、−1。恒等式在特征 2 下仍成立。
-/

@[expose] public section

namespace SixColumns

variable {K : Type*} [Field K]

def diff (K : Type*) [Field K] (x y : Bit) : K := eqScore K y 1 - eqScore K x 1

theorem two_pairs (x y u v : Bit) :
    diff K x y * diff K u v + eqScore K x v * eqScore K u y =
    eqScore K x u * eqScore K y v := by
  fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;>
    simp [diff, eqScore]

theorem sum_slices (z w : Bit) :
    eqScore K z 0 * eqScore K w 0 + eqScore K z 1 * eqScore K w 1 = eqScore K z w := by
  fin_cases z <;> fin_cases w <;> simp [eqScore]

def squareTerm (f : Bit → Bit → Bit → K) : Terms K 1 :=
  ⟨fun _ => f, fun _ => f⟩

def straight (K : Type*) [Field K] (t : Bit) : Terms K 1 :=
  squareTerm fun x y z => diff K x y * eqScore K z t

def crossed (K : Type*) [Field K] (t : Bit) : Terms K 1 :=
  squareTerm fun x y z => eqScore K x y * eqScore K z t

def point (K : Type*) [Field K] (a b t : Bit) : Terms K 1 :=
  squareTerm fun x y z => eqScore K x a * eqScore K y b * eqScore K z t

def fourPoints (K : Type*) [Field K] (t : Bit) : Terms K 4 :=
  ((point K 0 0 t).join (point K 0 1 t)).join
    ((point K 1 0 t).join (point K 1 1 t))

theorem straight_value (t x y z u v w : Bit) :
    (straight K t).value x y z u v w =
      diff K x y * diff K u v * (eqScore K z t * eqScore K w t) := by
  rw [Terms.one_value]
  simp only [straight, squareTerm]
  ring

theorem crossed_value (t x y z u v w : Bit) :
    (crossed K t).value x y z u v w =
      eqScore K x y * eqScore K u v * (eqScore K z t * eqScore K w t) := by
  rw [Terms.one_value]
  simp only [crossed, squareTerm]
  ring

theorem fourPoints_value (t x y z u v w : Bit) :
    (fourPoints K t).value x y z u v w =
      eqScore K x u * eqScore K y v * (eqScore K z t * eqScore K w t) := by
  simp only [fourPoints, Terms.join_value, Terms.one_value, point, squareTerm]
  rw [← sum_slices x u, ← sum_slices y v]
  ring

theorem split_slice (t x y z u v w : Bit) :
    (straight K t).value x y z u v w + (crossed K t).value x v z u y w =
      (fourPoints K t).value x y z u v w := by
  rw [straight_value, crossed_value, fourPoints_value, ← add_mul, two_pairs]

theorem all_points (x y z u v w : Bit) :
    (fourPoints K 0).value x y z u v w + (fourPoints K 1).value x y z u v w =
      eqScore K x u * eqScore K y v * eqScore K z w := by
  rw [fourPoints_value, fourPoints_value, ← mul_add, sum_slices]

theorem eight (K : Type*) [Field K] : Can K 8 0 0 0 := by
  refine ⟨(fourPoints K 0).join (fourPoints K 1), Terms.blank K 0, Terms.blank K 0,
    Terms.blank K 0, ?_⟩
  intro x y z u v w
  simp only [Terms.join_value, Terms.blank_value, add_zero, all_points]

theorem five_one (K : Type*) [Field K] : Can K 5 1 0 0 := by
  apply Can.swap23
  refine ⟨(straight K 0).join (fourPoints K 1), Terms.blank K 0, crossed K 0,
    Terms.blank K 0, ?_⟩
  intro x y z u v w
  simp only [Terms.join_value, Terms.blank_value, add_zero]
  rw [add_right_comm, split_slice, all_points]

theorem two_two (K : Type*) [Field K] : Can K 2 2 0 0 := by
  apply Can.swap23
  refine ⟨(straight K 0).join (straight K 1), Terms.blank K 0,
    (crossed K 0).join (crossed K 1), Terms.blank K 0, ?_⟩
  intro x y z u v w
  simp only [Terms.join_value, Terms.blank_value, add_zero]
  rw [add_add_add_comm, split_slice, split_slice, all_points]

theorem two_one_one (K : Type*) [Field K] : Can K 2 1 1 0 := by
  apply Can.swap34
  apply Can.swap23
  refine ⟨(straight K 0).join (straight K 1), Terms.blank K 0,
    crossed K 0, crossed K 1, ?_⟩
  intro x y z u v w
  have t : (crossed K 1).value u y z x v w = (crossed K 1).value x v z u y w := by
    rw [crossed_value, crossed_value, mul_comm (eqScore K u y)]
  simp only [Terms.join_value, Terms.blank_value, add_zero, t]
  rw [add_assoc (_ + _), add_add_add_comm, split_slice, split_slice, all_points]

theorem one_each (K : Type*) [Field K] : Can K 1 1 1 1 := by
  refine ⟨straight K 0, straight K 1, crossed K 0, crossed K 1, ?_⟩
  intro x y z u v w
  have s : (straight K 1).value x y w u v z = (straight K 1).value x y z u v w := by
    rw [straight_value, straight_value, mul_comm (eqScore K w 1)]
  have t : (crossed K 1).value u y z x v w = (crossed K 1).value x v z u y w := by
    rw [crossed_value, crossed_value, mul_comm (eqScore K u y)]
  rw [s, t, add_assoc (_ + _), add_add_add_comm, split_slice, split_slice, all_points]

end SixColumns
