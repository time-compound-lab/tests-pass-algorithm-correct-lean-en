import Mathlib

/-! Chapter 7  No Comparison Sort Beats n log n -/

namespace Ch07

-- 7.3 Comparison tree: leaf = order, node = a i < a j?
inductive DTree (n : ℕ) where
  | leaf (σ : Equiv.Perm (Fin n))
  | node (i j : Fin n) (yes no : DTree n)

namespace DTree

variable {n : ℕ}

-- Given input a, return the order at the leaf
def run : DTree n → (Fin n → ℕ) → Equiv.Perm (Fin n)
  | leaf σ, _ => σ
  | node i j t f, a =>
    if a i < a j then t.run a else f.run a

-- The longest path (never fewer than the comparisons)
def depth : DTree n → ℕ
  | leaf _ => 0
  | node _ _ t f => max t.depth f.depth + 1

def leaves : DTree n → List (Equiv.Perm (Fin n))
  | leaf σ => [σ]
  | node _ _ t f => t.leaves ++ f.leaves

-- 7.5 We always arrive at one of the leaves
theorem run_mem (t : DTree n) (a : Fin n → ℕ) :
    t.run a ∈ t.leaves := by
  induction t with
  | leaf σ => simp [run, leaves]
  | node i j t f iht ihf =>
    simp only [run, leaves]
    split_ifs <;> simp [iht, ihf]

-- 7.5 At most 2 ^ (depth) leaves
theorem length_leaves (t : DTree n) :
    t.leaves.length ≤ 2 ^ t.depth := by
  induction t with
  | leaf σ => simp [leaves, depth]
  | node i j t f iht ihf =>
    simp only [leaves, depth, List.length_append,
      pow_succ]
    have h1 : 2 ^ t.depth ≤ 2 ^ max t.depth f.depth :=
      Nat.pow_le_pow_right (by norm_num)
        (le_max_left _ _)
    have h2 : 2 ^ f.depth ≤ 2 ^ max t.depth f.depth :=
      Nat.pow_le_pow_right (by norm_num)
        (le_max_right _ _)
    omega

-- 7.4 A correct tree: sorts distinct inputs
def Sorts (t : DTree n) : Prop :=
  ∀ a : Fin n → ℕ, Function.Injective a →
    Monotone (a ∘ t.run a)

end DTree

open DTree

-- 7.6 Feed the order σ itself as the input
def inp {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Fin n → ℕ :=
  fun i => (σ i : ℕ)

-- 7.6 For input σ, only σ⁻¹ is a correct answer
theorem run_inp {n : ℕ} (t : DTree n) (ht : t.Sorts)
    (σ : Equiv.Perm (Fin n)) :
    σ * t.run (inp σ) = 1 := by
  have hinj : Function.Injective (inp σ) :=
    fun i j h => σ.injective (Fin.ext h)
  have hmono := ht (inp σ) hinj
  have hsm : StrictMono
      (fun i => (σ * t.run (inp σ)) i) := by
    apply Monotone.strictMono_of_injective
    · intro i j hij
      exact hmono hij
    · exact (σ * t.run (inp σ)).injective
  ext i
  exact congrArg Fin.val (congrFun hsm.eq_id i)

-- 7.6 n! ≤ 2 ^ depth
theorem lower_bound {n : ℕ} (t : DTree n)
    (ht : t.Sorts) :
    n.factorial ≤ 2 ^ t.depth := by
  have hinj : Function.Injective
      (fun σ => t.run (inp σ)) := by
    intro σ τ h
    have h1 := run_inp t ht σ
    have h2 := run_inp t ht τ
    simp only at h
    rw [h] at h1
    exact mul_right_cancel (h1.trans h2.symm)
  calc n.factorial
      = (Finset.univ :
          Finset (Equiv.Perm (Fin n))).card := by
        simp [Fintype.card_perm]
    _ ≤ t.leaves.toFinset.card := by
        apply
          Finset.card_le_card_of_injOn
          (fun σ => t.run (inp σ))
        · intro σ _
          simp [run_mem]
        · intro σ _ τ _ h
          exact hinj h
    _ ≤ t.leaves.length := List.toFinset_card_le _
    _ ≤ 2 ^ t.depth := t.length_leaves

-- 7.7 Sorting 3 items takes 3 comparisons
example (t : DTree 3) (ht : t.Sorts) :
    3 ≤ t.depth := by
  have h := lower_bound t ht
  by_contra hd
  have : 2 ^ t.depth ≤ 2 ^ 2 :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  simp [Nat.factorial] at h
  omega

-- 7.8 The stumbling line: m ^ m ≤ (2m)!
theorem pow_le_factorial (m : ℕ) :
    m ^ m ≤ (2 * m).factorial := by
  have h1 := Nat.pow_sub_le_descFactorial (2 * m) m
  have h2 := Nat.factorial_mul_descFactorial
    (show m ≤ 2 * m by omega)
  have h3 : m ^ m ≤ (2 * m + 1 - m) ^ m :=
    Nat.pow_le_pow_left (by omega) m
  have h4 : (2 * m).descFactorial m
      ≤ (2 * m).factorial := by
    rw [← h2]
    exact Nat.le_mul_of_pos_left _
      (Nat.factorial_pos _)
  omega

end Ch07
