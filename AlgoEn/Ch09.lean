import Mathlib

/-! Chapter 9  Solving Recurrences -/

namespace Ch09

-- 9.1 Estimating merge sort's comparisons
def T (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else 2 * T (n / 2) + n
termination_by n
decreasing_by omega

#eval T 1024

-- 9.4 For n a power of 2, it solves exactly
theorem T_pow (k : ℕ) :
    T (2 ^ k) = 2 ^ k * (k + 1) := by
  induction k with
  | zero => simp [T]
  | succ k ih =>
    have h1 : 1 < 2 ^ (k + 1) :=
      Nat.one_lt_two_pow (by omega)
    rw [T]
    split_ifs with h2
    · omega
    have h : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [pow_succ]
      simp
    rw [h, ih]
    ring

theorem T_pos (n : ℕ) : 1 ≤ T n := by
  rw [T]
  split_ifs <;> omega

-- 9.6 Behind the stumbling line: T increases
theorem T_mono (n : ℕ) : ∀ m ≤ n, T m ≤ T n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hmn
    conv_lhs => rw [T]
    conv_rhs => rw [T]
    split_ifs with hm hn hn
    · omega
    · have := T_pos (n / 2)
      omega
    · omega
    · have := ih (n / 2) (by omega) (m / 2)
        (Nat.div_le_div_right hmn)
      omega

-- 9.7 Squeeze between powers of 2
theorem T_bound (n : ℕ) (hn : 1 ≤ n) :
    T n ≤ 2 * n * (Nat.log 2 n + 2) := by
  set k := Nat.log 2 n
  have h1 : n < 2 ^ (k + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : 2 ^ k ≤ n :=
    Nat.pow_log_le_self 2 (by omega)
  calc T n ≤ T (2 ^ (k + 1)) := T_mono _ n h1.le
    _ = 2 ^ k * 2 * (k + 2) := by rw [T_pow]; ring
    _ ≤ n * 2 * (k + 2) := by gcongr
    _ = 2 * n * (k + 2) := by ring

end Ch09
