import Mathlib

/-! Chapter 5  Insertion Sort -/

namespace Ch05

-- 5.1 Insertion sort
def ins (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
    if x ≤ y then x :: y :: ys else y :: ins x ys

def isort : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (isort xs)

#eval isort [5, 2, 9, 1, 5, 6]

-- 5.3 "Sorted"
def Sorted (l : List ℕ) : Prop := l.Pairwise (· ≤ ·)

-- 5.3 If sorted is all, return nothing at all
def cheat (_ : List ℕ) : List ℕ := []

example (l : List ℕ) : Sorted (cheat l) := by
  simp [cheat, Sorted]

-- 5.3 Matching the length is still not enough
def cheat2 (l : List ℕ) : List ℕ :=
  List.replicate l.length 0

example (l : List ℕ) :
    Sorted (cheat2 l) ∧
      (cheat2 l).length = l.length := by
  simp [cheat2, Sorted, List.pairwise_replicate]

-- 5.6 Inserting only rearranges
theorem ins_perm (x : ℕ) (l : List ℕ) :
    (ins x l).Perm (x :: l) := by
  induction l with
  | nil => simp [ins]
  | cons y ys ih =>
    unfold ins
    split_ifs
    · rfl
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

-- 5.6 Inserting into a sorted list keeps it sorted
theorem ins_sorted (x : ℕ) (l : List ℕ)
    (h : Sorted l) :
    Sorted (ins x l) := by
  induction l with
  | nil => simp [ins, Sorted]
  | cons y ys ih =>
    unfold Sorted at h
    rw [List.pairwise_cons] at h
    obtain ⟨hy, hys⟩ := h
    unfold ins
    split_ifs with hxy
    · unfold Sorted
      rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, hy, hys⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact le_trans hxy (hy z hz)
    · unfold Sorted
      rw [List.pairwise_cons]
      refine ⟨?_, ih hys⟩
      intro z hz
      have := (ins_perm x ys).mem_iff.mp hz
      rcases List.mem_cons.mp this with rfl | hz
      · omega
      · exact hy z hz

-- 5.6 The two halves of the spec
theorem isort_perm (l : List ℕ) :
    (isort l).Perm l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    exact (ins_perm x (isort xs)).trans (ih.cons x)

theorem isort_sorted (l : List ℕ) :
    Sorted (isort l) := by
  induction l with
  | nil => simp [isort, Sorted]
  | cons x xs ih => exact ins_sorted x (isort xs) ih

-- 5.7 With both halves, the answer is unique
theorem sort_unique (l m : List ℕ)
    (hl : Sorted l) (hm : Sorted m) (h : l.Perm m) :
    l = m :=
  h.eq_of_pairwise' hl hm

-- 5.8 The same answer as Mathlib's insertion sort
example (l : List ℕ) :
    isort l = l.insertionSort (· ≤ ·) :=
  sort_unique _ _ (isort_sorted l)
    (List.pairwise_insertionSort _ l)
    ((isort_perm l).trans
      (List.perm_insertionSort _ l).symm)

end Ch05
