import Mathlib

/-! Chapter 10  Dynamic Programming -/

namespace Ch10

-- 10.1 Fibonacci, straight from the definition
def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

#eval fib 25

-- 10.1 Carry only the last two entries of the table
def fibLoop : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k + 1, a, b => fibLoop k b (a + b)

def fastFib (n : ℕ) : ℕ := fibLoop n 0 1

#eval fastFib 100

-- 10.4 Invariant: (a, b) is always two neighbors
theorem fibLoop_inv (k i : ℕ) :
    fibLoop k (fib i) (fib (i + 1))
      = fib (i + k) := by
  induction k generalizing i with
  | zero => simp [fibLoop]
  | succ k ih =>
    simp only [fibLoop]
    have h : fib i + fib (i + 1) = fib (i + 2) := rfl
    rw [h, ih (i + 1)]
    ring_nf

theorem fastFib_eq (n : ℕ) : fastFib n = fib n := by
  have := fibLoop_inv n 0
  simpa [fastFib, fib] using this

-- 10.5 The same as Mathlib's Fibonacci
theorem fib_eq : ∀ n, fib n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [fib, Nat.fib_add_two, fib_eq n,
      fib_eq (n + 1)]

-- 10.6 Fewest coins of 1, 3, 4 that make n
def best (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let a := best (n - 1) + 1
    let b := if 3 ≤ n then best (n - 3) + 1 else a
    let c := if 4 ≤ n then best (n - 4) + 1 else a
    min a (min b c)
termination_by n
decreasing_by all_goals omega

#eval best 6

-- 10.7 No way to pay uses fewer coins than best
theorem best_le (l : List ℕ)
    (hl : ∀ c ∈ l, c = 1 ∨ c = 3 ∨ c = 4) :
    best l.sum ≤ l.length := by
  induction l with
  | nil => simp [best]
  | cons c rest ih =>
    have ih' := ih (fun d hd => hl d (by simp [hd]))
    have hc := hl c (by simp)
    simp only [List.sum_cons, List.length_cons]
    rw [best]
    rcases hc with rfl | rfl | rfl <;>
      split_ifs <;>
      (try simp only [Nat.add_sub_cancel_left]) <;>
      omega

-- 10.7 You really can pay n with best n coins
theorem best_pays (n : ℕ) : ∃ l : List ℕ,
    (∀ c ∈ l, c = 1 ∨ c = 3 ∨ c = 4) ∧
      l.sum = n ∧ l.length = best n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨[], by simp [best]⟩
    have h : ∃ c, (c = 1 ∨ c = 3 ∨ c = 4) ∧ c ≤ n ∧
        best n = best (n - c) + 1 := by
      simp only [or_and_right, exists_or,
        exists_eq_left]
      rw [best]
      split_ifs <;> simp <;> omega
    obtain ⟨c, hc, hcn, hb⟩ := h
    obtain ⟨l, hl, hs, hk⟩ := ih (n - c) (by omega)
    refine ⟨c :: l, by simpa [hc] using hl, ?_, ?_⟩
    · rw [List.sum_cons]
      omega
    · rw [List.length_cons]
      omega

end Ch10
