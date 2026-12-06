import Mathlib

/-! Chapter 13  Shortest Paths (Dijkstra) -/

namespace Ch13

-- 13.1 Dijkstra's algorithm (no edge = 1000)
def dijkstra (n : ℕ) (w : ℕ → ℕ → ℤ) (s : ℕ) :
    List ℤ :=
  go n [] (fun v => if v = s then 0 else 1000)
where
  go : ℕ → List ℕ → (ℕ → ℤ) → List ℤ
    | 0, _, d => (List.range n).map d
    | k + 1, S, d =>
      match ((List.range n).filter (· ∉ S)).argmin d
        with
      | none => (List.range n).map d
      | some u =>
        go k (u :: S)
          (fun y => min (d y) (d u + w u y))

def G1 : ℕ → ℕ → ℤ
  | 0, 1 => 4
  | 0, 2 => 1
  | 2, 1 => 2
  | 1, 3 => 1
  | 2, 3 => 5
  | _, _ => 1000

#eval dijkstra 4 G1 0

-- 13.2 With one negative edge
def G2 : ℕ → ℕ → ℤ
  | 0, 1 => 2
  | 0, 2 => 4
  | 2, 1 => -3
  | 1, 3 => 1
  | _, _ => 1000

#eval dijkstra 4 G2 0

-- 13.5 A path: start at x, visit p in order
def ends {V : Type} : V → List V → V
  | x, [] => x
  | _, y :: ys => ends y ys

def wlen {V : Type} (w : V → V → ℕ) : V → List V → ℕ
  | _, [] => 0
  | x, y :: ys => w x y + wlen w y ys

-- 13.6 The u we pick has d no longer than any path
theorem settle {V : Type} (w : V → V → ℕ) (d : V → ℕ)
    (S : V → Prop) (u : V)
    (hrel : ∀ x, S x → ∀ y, d y ≤ d x + w x y)
    (hu : ¬ S u) (hmin : ∀ y, ¬ S y → d u ≤ d y) :
    ∀ (p : List V) (x : V), S x → ends x p = u →
      d u ≤ d x + wlen w x p := by
  intro p
  induction p with
  | nil =>
    intro x hx he
    simp only [ends] at he
    subst he
    exact absurd hx hu
  | cons y p ih =>
    intro x hx he
    simp only [ends] at he
    simp only [wlen]
    by_cases hy : S y
    · have h1 := ih y hy he
      have h2 := hrel x hx y
      omega
    · have h1 := hmin y hy
      have h2 := hrel x hx y
      omega

-- 13.6 No path from the start to u beats d u
theorem settle_from {V : Type}
    (w : V → V → ℕ) (d : V → ℕ)
    (S : V → Prop) (s u : V) (hs : S s) (hd : d s = 0)
    (hrel : ∀ x, S x → ∀ y, d y ≤ d x + w x y)
    (hu : ¬ S u) (hmin : ∀ y, ¬ S y → d u ≤ d y)
    (p : List V) (he : ends s p = u) :
    d u ≤ wlen w s p := by
  have := settle w d S u hrel hu hmin p s hs he
  omega

-- 13.7 Settling u and relaxing keeps hrel
-- (settled vertices have d at most u's d: hle)
theorem relax_keeps {V : Type}
    (w : V → V → ℕ) (d : V → ℕ) (S : V → Prop) (u : V)
    (hrel : ∀ x, S x → ∀ y, d y ≤ d x + w x y)
    (hle : ∀ x, S x → d x ≤ d u) :
    let d' := fun y => min (d y) (d u + w u y)
    ∀ x, (S x ∨ x = u) →
      ∀ y, d' y ≤ d' x + w x y := by
  intro d' x hx y
  rcases hx with hx | rfl
  · have h1 := hrel x hx y
    have h2 := hle x hx
    simp only [d']
    omega
  · simp only [d']
    omega

end Ch13
