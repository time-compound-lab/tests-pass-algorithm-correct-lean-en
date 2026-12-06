import Mathlib

/-! Chapter 2  Proving That It Stops -/

namespace Ch02

-- 2.2 Recursion Lean sees will stop on its own
def sumTo : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

#eval sumTo 100

-- 2.3 Write down what decreases
def digits (n : ℕ) : ℕ :=
  if n < 10 then 1 else digits (n / 10) + 1
termination_by n
decreasing_by omega

#eval digits 2100

-- 2.4 Two quantities decrease lexicographically
def acker : ℕ → ℕ → ℕ
  | 0, n => n + 1
  | m + 1, 0 => acker m 1
  | m + 1, n + 1 => acker m (acker (m + 1) n)
termination_by m n => (m, n)

#eval acker 2 3

-- 2.5 Collatz: no one knows whether it stops
partial def collatz (n : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else if n % 2 = 0 then collatz (n / 2) + 1
  else collatz (3 * n + 1) + 1

#eval collatz 27

-- 2.6 Give it fuel and try a finite range
def reaches : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, n =>
    if n ≤ 1 then true
    else if n % 2 = 0 then reaches fuel (n / 2)
    else reaches fuel (3 * n + 1)

example : ∀ n < 100, reaches 120 n = true := by
  decide +kernel

end Ch02
