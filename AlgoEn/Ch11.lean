import Mathlib

/-! Chapter 11  When Is Greedy Right? -/

namespace Ch11

-- 11.1 Use the largest coin as much as possible
def greedy : List ℕ → ℕ → List ℕ
  | [], _ => []
  | c :: cs, n =>
    List.replicate (n / c) c ++ greedy cs (n % c)

#eval greedy [500, 100, 50, 10, 5, 1] 1234
#eval greedy [4, 3, 1] 6

-- 11.2 With coins 4, 3, 1, greedy is not fewest
example : (greedy [4, 3, 1] 6).length = 3 ∧
    [3, 3].sum = 6 ∧ [3, 3].length = 2 := by
  decide

-- 11.4 The coins greedy uses with Japanese coins
def yenG (n : ℕ) : ℕ :=
  n / 500 + n % 500 / 100 + n % 100 / 50
    + n % 50 / 10 + n % 10 / 5 + n % 5

theorem greedy_yen (n : ℕ) :
    (greedy [500, 100, 50, 10, 5, 1] n).length
      = yenG n := by
  simp only [greedy, List.length_append,
    List.length_replicate, List.length_nil, yenG]
  omega

-- 11.5 Exchange argument: swap while you can
-- a, b, c, d, e, f: counts of 1, 5, 10, 50, 100, 500
theorem yen_best : ∀ k a b c d e f : ℕ,
    a + b + c + d + e + f = k →
    yenG (a + 5 * b + 10 * c + 50 * d
      + 100 * e + 500 * f) ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a b c d e f hk
  by_cases ha : 5 ≤ a
  · -- five 1-yen coins into one 5-yen coin
    have h := ih (k - 4) (by omega)
      (a - 5) (b + 1) c d e f (by omega)
    have hv : a - 5 + 5 * (b + 1) + 10 * c + 50 * d
        + 100 * e + 500 * f
        = a + 5 * b + 10 * c + 50 * d
          + 100 * e + 500 * f := by omega
    rw [hv] at h
    omega
  by_cases hb : 2 ≤ b
  · -- two 5-yen coins into one 10-yen coin
    have h := ih (k - 1) (by omega)
      a (b - 2) (c + 1) d e f (by omega)
    have hv : a + 5 * (b - 2) + 10 * (c + 1) + 50 * d
        + 100 * e + 500 * f
        = a + 5 * b + 10 * c + 50 * d
          + 100 * e + 500 * f := by omega
    rw [hv] at h
    omega
  by_cases hc : 5 ≤ c
  · -- five 10-yen coins into one 50-yen coin
    have h := ih (k - 4) (by omega)
      a b (c - 5) (d + 1) e f (by omega)
    have hv : a + 5 * b + 10 * (c - 5) + 50 * (d + 1)
        + 100 * e + 500 * f
        = a + 5 * b + 10 * c + 50 * d
          + 100 * e + 500 * f := by omega
    rw [hv] at h
    omega
  by_cases hd : 2 ≤ d
  · -- two 50-yen coins into one 100-yen coin
    have h := ih (k - 1) (by omega)
      a b c (d - 2) (e + 1) f (by omega)
    have hv : a + 5 * b + 10 * c + 50 * (d - 2)
        + 100 * (e + 1) + 500 * f
        = a + 5 * b + 10 * c + 50 * d
          + 100 * e + 500 * f := by omega
    rw [hv] at h
    omega
  by_cases he : 5 ≤ e
  · -- five 100-yen coins into one 500-yen coin
    have h := ih (k - 4) (by omega)
      a b c d (e - 5) (f + 1) (by omega)
    have hv : a + 5 * b + 10 * c + 50 * d
        + 100 * (e - 5) + 500 * (f + 1)
        = a + 5 * b + 10 * c + 50 * d
          + 100 * e + 500 * f := by omega
    rw [hv] at h
    omega
  -- a payment with no swap left is greedy's
  unfold yenG
  set n := a + 5 * b + 10 * c + 50 * d
    + 100 * e + 500 * f
  have h1 : n % 5 = a := by omega
  have h2 : n % 10 / 5 = b := by omega
  have h3 : n % 50 / 10 = c := by omega
  have h4 : n % 100 / 50 = d := by omega
  have h5 : n % 500 / 100 = e := by omega
  have h6 : n / 500 = f := by omega
  omega

-- 11.6 The same claim is false for coins 4, 3, 1
example : ¬ ∀ a b c : ℕ,
    (greedy [4, 3, 1] (a + 3 * b + 4 * c)).length
      ≤ a + b + c := by
  intro h
  have := h 0 2 0
  revert this
  decide

end Ch11
