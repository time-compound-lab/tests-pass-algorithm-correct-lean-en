import Mathlib

/-! Chapter 6  Merge Sort -/

namespace Ch06

-- 6.1 Merge two sorted lists (core Lean's merge)
#eval List.merge [1, 4, 9] [2, 3, 10] (· ≤ ·)

-- 6.1 Merge sort: length under 2, return as is
def msort (l : List ℕ) : List ℕ :=
  if h : l.length < 2 then l
  else
    List.merge (msort (l.take (l.length / 2)))
      (msort (l.drop (l.length / 2))) (· ≤ ·)
termination_by l.length
decreasing_by
  all_goals simp_wf
  all_goals omega

#eval msort [5, 2, 9, 1, 5, 6]

-- 6.5 It is a rearrangement
theorem msort_perm (l : List ℕ) :
    (msort l).Perm l := by
  fun_induction msort l with
  | case1 l h => rfl
  | case2 l h ih1 ih2 =>
    refine List.Perm.trans
      (List.merge_perm_append _) ?_
    conv_rhs =>
      rw [← List.take_append_drop (l.length / 2) l]
    exact ih1.append ih2

-- 6.6 It is sorted
def Sorted (l : List ℕ) : Prop := l.Pairwise (· ≤ ·)

theorem msort_sorted (l : List ℕ) :
    Sorted (msort l) := by
  fun_induction msort l with
  | case1 l h =>
    match l, h with
    | [], _ => simp [Sorted]
    | [a], _ => simp [Sorted]
  | case2 l h ih1 ih2 =>
    have := List.pairwise_merge
      (le := fun a b : ℕ => decide (a ≤ b))
      (by intro a b c h1 h2; simp at *; omega)
      (by intro a b; simp; omega)
      _ _ (by simpa [Sorted] using ih1)
      (by simpa [Sorted] using ih2)
    simpa [Sorted] using this

end Ch06
