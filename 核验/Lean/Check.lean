module

import SixColumns
import Mathlib.Algebra.Field.ZMod

open SixColumns

#check @classification
#check @minimum_four
#check @SixColumns.minimal_iff
#check @four_one_vs_two_two
#check @one_more

#print axioms SixColumns.classification
#print axioms SixColumns.minimum_four
#print axioms SixColumns.minimal_iff
#print axioms SixColumns.four_one_vs_two_two
#print axioms SixColumns.one_more
#print axioms SixColumns.no_three
#print axioms SixColumns.twist_obstruction

example : ¬ Can ℚ 4 1 0 0 := no_four_one ℚ
example : Can ℚ 0 2 0 2 := (two_two ℚ).swap23.swap12.swap34
example : Can (ZMod 2) 4 2 0 0 := (one_more (ZMod 2) 0 1).mpr (by decide)
example : ¬ Can (ZMod 2) 0 1 1 1 := fun h => no_three _ h.swap12.swap23.swap34
example : Can (ZMod 2) 1 1 1 1 := one_each _
