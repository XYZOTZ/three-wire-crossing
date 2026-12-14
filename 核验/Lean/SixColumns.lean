module

public import SixColumns.FourOne
public import SixColumns.Slices

/-!
手稿定理 6。先证明按降序排列的判据，再将任何输入的四个上限排序。
-/

@[expose] public section

namespace SixColumns

variable {K : Type*} [Field K] {a b c d : ℕ}

/-- 已按降序排列时，五条中满足任意一条即足够。 -/
def Enough (a b c d : ℕ) : Prop :=
  8 ≤ a ∨ (5 ≤ a ∧ 1 ≤ b) ∨ 2 ≤ b ∨ (2 ≤ a ∧ 1 ≤ c) ∨ 1 ≤ d

theorem sorted_criterion (K : Type*) [Field K] (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) :
    Can K a b c d ↔ Enough a b c d := by
  constructor
  · intro h
    unfold Enough
    by_contra fail
    by_cases zb : b = 0
    · have h0 : Can K a 0 0 0 := h.mono le_rfl (by omega) (by omega) (by omega)
      exact fail (.inl (single_needs_eight h0))
    by_cases zc : c = 0
    · exact no_four_one K (h.mono (by omega) (by omega) (by omega) (by omega))
    · exact no_three K (h.mono (by omega) (by omega) (by omega) (by omega))
  · rintro (h | ⟨ha,hb⟩ | h | ⟨ha,hc⟩ | h)
    · exact (eight K).mono h (by omega) (by omega) (by omega)
    · exact (five_one K).mono ha hb (by omega) (by omega)
    · exact (two_two K).mono (by omega) h (by omega) (by omega)
    · exact (two_one_one K).mono ha (by omega) hc (by omega)
    · exact (one_each K).mono (by omega) (by omega) (by omega) h

/-- 先给两对上限各自排序。两组较大值里最大的放在第一位，较小值里
最小的放在末位。最后比较中间两个值。 -/
def sortFour (a b c d : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let p := max a b
  let q := min a b
  let r := max c d
  let s := min c d
  (max p r, max (min p r) (max q s), min (min p r) (max q s), min q s)

theorem sort_spec (a b c d : ℕ) :
    let (w,x,y,z) := sortFour a b c d
    x ≤ w ∧ y ≤ x ∧ z ≤ y ∧ w + x + y + z = a + b + c + d := by
  simp only [sortFour]
  omega

theorem order12 :
    Can K a b c d ↔ Can K (max a b) (min a b) c d := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]
    exact ⟨Can.swap12, Can.swap12⟩
  · rw [max_eq_left h, min_eq_right h]

theorem order23 :
    Can K a b c d ↔ Can K a (max b c) (min b c) d := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, min_eq_left h]
    exact ⟨Can.swap23, Can.swap23⟩
  · rw [max_eq_left h, min_eq_right h]

theorem order34 :
    Can K a b c d ↔ Can K a b (max c d) (min c d) := by
  rcases le_total c d with h | h
  · rw [max_eq_right h, min_eq_left h]
    exact ⟨Can.swap34, Can.swap34⟩
  · rw [max_eq_left h, min_eq_right h]

theorem sort_can :
    Can K a b c d ↔
      (let (w,x,y,z) := sortFour a b c d
       Can K w x y z) := by
  exact order12.trans (order34.trans ((Iff.intro Can.swap23 Can.swap23).trans
    (order12.trans (order34.trans order23))))

/-- 定理 6 的任意顺序版本。四个上限可以是任意自然数。 -/
theorem classification (K : Type*) [Field K] (a b c d : ℕ) :
    Can K a b c d ↔
      (let (w,x,y,z) := sortFour a b c d
       Enough w x y z) := by
  rw [sort_can]
  have spec := sort_spec a b c d
  generalize sortFour a b c d = t at spec ⊢
  obtain ⟨w,x,y,z⟩ := t
  dsimp at spec ⊢
  exact sorted_criterion K spec.1 spec.2.1 spec.2.2.1

theorem minimum_four (h : Can K a b c d) : 4 ≤ a + b + c + d := by
  have test := (classification K a b c d).mp h
  have spec := sort_spec a b c d
  generalize sortFour a b c d = t at spec test
  obtain ⟨w,x,y,z⟩ := t
  dsimp [Enough] at test
  dsimp at spec
  omega

/-- 每一项上限都不能再降。被比较的较小分配可以是任意顺序。 -/
def Minimal (K : Type*) [Field K] (a b c d : ℕ) : Prop :=
  Can K a b c d ∧ ∀ w x y z : ℕ, w ≤ a → x ≤ b → y ≤ c → z ≤ d →
    Can K w x y z → w = a ∧ x = b ∧ y = c ∧ z = d

theorem minimal_at_four (h : Can K a b c d) (cost : a+b+c+d = 4) : Minimal K a b c d := by
  refine ⟨h, ?_⟩
  intro w x y z hw hx hy hz small
  have bound := minimum_four small
  omega

theorem minimal_eight (K : Type*) [Field K] : Minimal K 8 0 0 0 := by
  refine ⟨eight K, ?_⟩
  intro w x y z hw hx hy hz small
  have bound := single_needs_eight (small.mono le_rfl hx hy hz)
  omega

theorem minimal_five_one (K : Type*) [Field K] : Minimal K 5 1 0 0 := by
  refine ⟨five_one K, ?_⟩
  intro w x y z hw hx hy hz small
  by_cases h : w ≤ 4
  · exact (no_four_one K (small.mono h hx hy hz)).elim
  by_cases h' : x = 0
  · have bound := single_needs_eight (small.mono le_rfl (by omega) hy hz)
    omega
  omega

/-- 按降序记录时，逐项最小的分配恰好是手稿中的五行。 -/
theorem minimal_iff (K : Type*) [Field K] (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) :
    Minimal K a b c d ↔
      (a = 8 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
      (a = 5 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
      (a = 2 ∧ b = 2 ∧ c = 0 ∧ d = 0) ∨
      (a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨
      (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) := by
  constructor
  · rintro ⟨h, min⟩
    rcases (sorted_criterion K hab hbc hcd).mp h with h | ⟨ha,hb⟩ | h | ⟨ha,hc⟩ | h
    · have eq := min 8 0 0 0 h (by omega) (by omega) (by omega) (eight K)
      omega
    · have eq := min 5 1 0 0 ha hb (by omega) (by omega) (five_one K)
      omega
    · have eq := min 2 2 0 0 (by omega) h (by omega) (by omega) (two_two K)
      omega
    · have eq := min 2 1 1 0 ha (by omega) hc (by omega) (two_one_one K)
      omega
    · have eq := min 1 1 1 1 (by omega) (by omega) (by omega) h (one_each K)
      omega
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩)
    · exact minimal_eight K
    · exact minimal_five_one K
    · exact minimal_at_four (two_two K) rfl
    · exact minimal_at_four (two_one_one K) rfl
    · exact minimal_at_four (one_each K) rfl

end SixColumns
