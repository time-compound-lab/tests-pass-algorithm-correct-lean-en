import Mathlib

/-! Chapter 8  Big-O Notation -/

namespace Ch08

-- 8.2 f is bounded by a constant times g (from N on)
def BigO (f g : ℕ → ℕ) : Prop :=
  ∃ c N, ∀ n ≥ N, f n ≤ c * g n

-- 8.3 3n + 5 = O(n)
example : BigO (fun n => 3 * n + 5) (fun n => n) := by
  refine ⟨4, 5, ?_⟩
  intro n hn
  show 3 * n + 5 ≤ 4 * n
  omega

-- 8.4 n² = O(n³)
example : BigO (fun n => n ^ 2) (fun n => n ^ 3) := by
  refine ⟨1, 1, ?_⟩
  intro n hn
  show n ^ 2 ≤ 1 * n ^ 3
  rw [one_mul]
  exact Nat.pow_le_pow_right hn (by norm_num)

-- 8.4 n³ is not O(n²)
theorem not_cube_sq :
    ¬ BigO (fun n => n ^ 3) (fun n => n ^ 2) := by
  rintro ⟨c, N, h⟩
  have hm := h (max N (c + 1)) (le_max_left _ _)
  have hc : c + 1 ≤ max N (c + 1) := le_max_right _ _
  set m := max N (c + 1)
  have hpos : 0 < m ^ 2 := by positivity
  have : (c + 1) * m ^ 2 ≤ m * m ^ 2 :=
    Nat.mul_le_mul_right _ hc
  have : m ^ 3 = m * m ^ 2 := by ring
  nlinarith

-- 8.5 O chains like "at most"
theorem BigO.trans {f g h : ℕ → ℕ}
    (hfg : BigO f g) (hgh : BigO g h) : BigO f h := by
  obtain ⟨c, N, hf⟩ := hfg
  obtain ⟨d, M, hg⟩ := hgh
  refine ⟨c * d, max N M, ?_⟩
  intro n hn
  have h1 := hf n (le_of_max_le_left hn)
  have h2 := hg n (le_of_max_le_right hn)
  calc f n ≤ c * g n := h1
    _ ≤ c * (d * h n) := Nat.mul_le_mul_left c h2
    _ = c * d * h n := by ring

-- 8.7 Mathlib's O: real functions, large enough n
example : (fun n : ℕ => ((n : ℝ) ^ 2))
    =O[Filter.atTop] (fun n => (n : ℝ) ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1]
    with n hn
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [Real.norm_eq_abs, abs_pow, Nat.abs_cast,
    one_mul]
  nlinarith [pow_nonneg
    (show (0 : ℝ) ≤ n by positivity) 2]

end Ch08
