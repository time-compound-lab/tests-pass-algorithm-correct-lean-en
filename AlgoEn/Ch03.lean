import Mathlib

/-! Chapter 3  Loop Invariants -/

namespace Ch03

-- 3.1 A sum written with for
def sumFor (n : ℕ) : ℕ := Id.run do
  let mut s := 0
  for i in [1:n+1] do
    s := s + i
  return s

#eval sumFor 100

-- 3.2 The same loop as recursion (k left, sum s)
def loop : ℕ → ℕ → ℕ
  | 0, s => s
  | k + 1, s => loop k (s + (k + 1))

def total (n : ℕ) : ℕ := loop n 0

#eval total 100

-- 3.6 Invariant: prove it for every s
theorem loop_inv (k s : ℕ) :
    2 * loop k s = 2 * s + k * (k + 1) := by
  induction k generalizing s with
  | zero => simp [loop]
  | succ k ih =>
    simp only [loop]
    rw [ih]
    ring

theorem total_eq (n : ℕ) :
    2 * total n = n * (n + 1) := by
  unfold total
  rw [loop_inv]
  ring

end Ch03
