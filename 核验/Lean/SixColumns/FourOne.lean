module

public import SixColumns.Blocks
public import SixColumns.Constructions

/-!
两组分配。先分别允许 4 项、1 项。任意增加一项即足够。
-/

@[expose] public section

namespace SixColumns

variable (K : Type*) [Field K]

theorem four_one_vs_two_two :
    ¬ Can K 4 1 0 0 ∧ Can K 2 2 0 0 :=
  ⟨no_four_one K, two_two K⟩

theorem one_more (left right : ℕ) :
    Can K (4 + left) (1 + right) 0 0 ↔ 0 < left + right := by
  constructor
  · intro h
    by_contra hn
    have hl : left = 0 := by omega
    have hr : right = 0 := by omega
    subst left right
    exact no_four_one K h
  · intro h
    by_cases hl : 0 < left
    · exact (five_one K).mono (by omega) (by omega) le_rfl le_rfl
    · exact (two_two K).mono (by omega) (by omega) le_rfl le_rfl

end SixColumns
