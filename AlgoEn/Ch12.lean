import Mathlib

/-! Chapter 12  Interval Scheduling -/

namespace Ch12

-- 12.1 (start, end), sorted by earliest end
-- t is "now". Take a booking that starts at t or later
def pick : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | t, x :: xs =>
    if t ≤ x.1 then x :: pick x.2 xs else pick t xs

#eval pick 0
  [(1, 3), (2, 5), (4, 6), (6, 8), (5, 9), (8, 10)]

-- 12.2 Bookings that fit in order from time t
def Fits : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | t, x :: xs => t ≤ x.1 ∧ Fits x.2 xs

-- 12.3 Greedy's answer really does not overlap
theorem pick_fits (t : ℕ) (xs : List (ℕ × ℕ)) :
    Fits t (pick t xs) := by
  induction xs generalizing t with
  | nil => simp [pick, Fits]
  | cons x xs ih =>
    unfold pick
    split_ifs with h
    · exact ⟨h, ih x.2⟩
    · exact ih t

-- 12.5 Starting earlier, the same list still fits
theorem Fits.mono {t t' : ℕ} {c : List (ℕ × ℕ)}
    (h : t' ≤ t) (hc : Fits t c) : Fits t' c := by
  cases c with
  | nil => trivial
  | cons y c => exact ⟨le_trans h hc.1, hc.2⟩

-- 12.6 Exchange argument: no fewer than any c
theorem pick_best (xs : List (ℕ × ℕ))
    (hs : xs.Pairwise (fun x y => x.2 ≤ y.2)) :
    ∀ (t : ℕ) (c : List (ℕ × ℕ)), c.Sublist xs →
      Fits t c → c.length ≤ (pick t xs).length := by
  induction xs with
  | nil =>
    intro t c hc _
    simp [List.sublist_nil.mp hc]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hs
    obtain ⟨hx, hs⟩ := hs
    intro t c hc hf
    cases c with
    | nil => simp
    | cons y c =>
      unfold pick
      split_ifs with ht
      · -- greedy takes x
        simp only [List.length_cons,
          add_le_add_iff_right]
        rcases List.sublist_cons_iff.mp hc with
          hc | ⟨r, hr, hc⟩
        · -- c's head y comes after x: swap in x
          have hy : x.2 ≤ y.2 :=
            hx y (hc.subset (by simp))
          exact ih hs x.2 c
            ((c.sublist_cons_self y).trans hc)
            (Fits.mono hy hf.2)
        · -- c's head is x itself
          simp only [List.cons.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact ih hs y.2 c hc hf.2
      · -- greedy skips x (it starts too early)
        rcases List.sublist_cons_iff.mp hc with
          hc | ⟨r, hr, hc⟩
        · exact ih hs t (y :: c) hc hf
        · simp only [List.cons.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact absurd hf.1 ht

-- 12.6 The chosen bookings come from the list
theorem pick_sublist (t : ℕ) (xs : List (ℕ × ℕ)) :
    (pick t xs).Sublist xs := by
  induction xs generalizing t with
  | nil => simp [pick]
  | cons x xs ih =>
    unfold pick
    split_ifs
    · exact (ih x.2).cons_cons x
    · exact (ih t).cons x

end Ch12
