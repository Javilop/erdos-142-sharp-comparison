/- Copyright 2026 Javi Lopez, with OpenAI Codex (Astra). Apache 2.0.
The 54-part lower estimate is due to Alexander Stephen Donahue, 2026.
This file checks it abstractly for natural-valued comparison functions.
See the paper, Section 2, for attribution and a shorter proof.
-/
module
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace Sharp
set_option autoImplicit false

structure Mesh (F : ℕ → ℕ) : Prop where
  small : ∀ i j, i + j = 54 → F 54 ≤ F i + F j
  large : ∀ i j, j ≤ i → F i + F j ≤ F (2*i+j)

set_option maxHeartbeats 1500000 in
theorem cert108 (F : ℕ → ℕ) (h : Mesh F) :
    160 * F 54 ≤ 137 * F 108 := by
  have combined :=
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left 12 (h.large 13 13 (by decide))) (Nat.add_le_add
      (Nat.mul_le_mul_left 8 (h.large 14 9 (by decide)))
      (Nat.mul_le_mul_left 8 (h.large 14 10 (by decide))))) (Nat.add_le_add
      (Nat.mul_le_mul_left 8 (h.large 14 11 (by decide))) (Nat.add_le_add
      (Nat.mul_le_mul_left 4 (h.large 36 36 (by decide)))
      (Nat.mul_le_mul_left 8 (h.large 37 34 (by decide)))))) (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left 8 (h.large 38 32 (by decide))) (Nat.add_le_add
      (Nat.mul_le_mul_left 20 (h.large 39 30 (by decide)))
      (Nat.mul_le_mul_left 24 (h.large 40 28 (by decide))))) (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left 24 (h.large 41 26 (by decide)))
      (Nat.mul_le_mul_left 20 (h.large 42 24 (by decide)))) (Nat.add_le_add
      (Nat.mul_le_mul_left 8 (h.large 43 22 (by decide)))
      (Nat.mul_le_mul_left 8 (h.large 44 20 (by decide))))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left 8 (h.large 45 18 (by decide))) (Nat.add_le_add
      (Nat.mul_le_mul_left 5 (h.large 36 36 (by decide)))
      (Nat.mul_le_mul_left 10 (h.large 12 12 (by decide))))) (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left 24 (h.small 28 26 (by decide)))
      (Nat.mul_le_mul_left 20 (h.small 30 24 (by decide)))) (Nat.add_le_add
      (Nat.mul_le_mul_left 8 (h.small 32 22 (by decide)))
      (Nat.mul_le_mul_left 8 (h.small 34 20 (by decide)))))) (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left 8 (h.small 36 18 (by decide))) (Nat.add_le_add
      (Nat.mul_le_mul_left 24 (h.small 40 14 (by decide)))
      (Nat.mul_le_mul_left 24 (h.small 41 13 (by decide))))) (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left 20 (h.small 42 12 (by decide)))
      (Nat.mul_le_mul_left 8 (h.small 43 11 (by decide)))) (Nat.add_le_add
      (Nat.mul_le_mul_left 8 (h.small 44 10 (by decide)))
      (Nat.mul_le_mul_left 8 (h.small 45 9 (by decide))))))))
  norm_num only [Nat.reduceAdd, Nat.reduceMul] at combined
  omega


/-- The strong separation rule permits nearest-integer rounding, with ties up. -/
theorem strong_lower (f : ℕ → ℕ) (d : ℕ)
    (mono : Monotone f) (zero : f 0 = 0)
    (sub : ∀ x y, f (x+y) ≤ f x + f y)
    (sep : ∀ x y, 0 < x → y ≤ x → f x + f y ≤ f (2*x+y-1)) :
    160 * f d ≤ 137 * f (2*d) := by
  let m := fun i : ℕ => (i*d+27)/54
  have h : Mesh (fun i => f (m i)) := by
    constructor
    · intro i j e
      refine le_trans (mono ?_) (sub (m i) (m j))
      have ht := congrArg (· * d) e
      rw [Nat.add_mul] at ht
      unfold m
      omega
    · intro i j e
      have cmp := Nat.mul_le_mul_right d e
      have ord : m j ≤ m i := by unfold m; omega
      by_cases pos : 0 < m i
      · apply le_trans (sep _ _ pos ord)
        apply mono
        unfold m
        rw [Nat.add_mul, Nat.mul_assoc]
        omega
      · have hx : m i = 0 := by omega
        have hy : m j = 0 := by omega
        simp only [hx, hy, zero, Nat.add_zero, Nat.zero_le]
  have z := cert108 _ h
  change 160 * f (m 54) ≤ 137 * f (m 108) at z
  rwa [show m 54 = d by unfold m; omega, show m 108 = 2*d by unfold m; omega] at z

/-- At every multiple of 54 the weak rule suffices. -/
theorem weak_mesh (f : ℕ → ℕ) (n : ℕ)
    (sub : ∀ x y, f (x+y) ≤ f x + f y)
    (sep : ∀ x y, y ≤ x → f x + f y ≤ f (2*x+y)) :
    160 * f (54*n) ≤ 137 * f (108*n) := by
  apply cert108 (fun i => f (i*n))
  constructor
  · intro i j e
    rw [← e, Nat.add_mul]
    exact sub _ _
  · intro i j e
    rw [Nat.add_mul, Nat.mul_assoc]
    exact sep _ _ (Nat.mul_le_mul_right n e)

end Sharp
