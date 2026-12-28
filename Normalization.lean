/- Copyright 2026 Javi Lopez, with OpenAI Codex (Astra). Apache 2.0. -/
module
public import RoundingSharp

@[expose] public section
namespace Sharp
set_option autoImplicit false

/-- All conclusions of the integer normalization step. For each d the paper
supplies B from its knots, e = 32400 / d, and b(a) = r₃(a). The profile
inequalities and the finite table in the paper are external inputs here. -/
theorem normalize (B : ℕ → ℚ) (e : ℚ) (d : ℕ) (b : ℕ → ℕ)
    (h : Sample B e)
    (scale : e*d = 32400)
    (l : 324 * B d = 137 * d)
    (r : 324 * B (2*d) = 160 * d)
    (size : ∀ a, b a ≤ a)
    (short : ∀ a, 2 ≤ a → a ≤ 35 → ∀ x : ℕ, b a * B x ≤ B ((2*a-1)*x))
    (tail : ∀ a, 36 ≤ a → 81*b a ≤ 20*(2*a-1)) :
    ∃ f : ℕ → ℕ, f 0 = 0 ∧ f 1 = 1 ∧ Monotone f ∧
      (∀ x y, f (x+y) ≤ f x + f y) ∧
      (∀ x y, 0 < x → y ≤ x → f x + f y ≤ f (2*x+y-1)) ∧
      (∀ a, 1 ≤ a → ∀ x : ℕ, b a * f x ≤ f ((2*a-1)*x)) ∧
      160 * f d ≤ 137 * f (2*d) ∧
      137 * f (2*d) ≤ 160 * f d + 3693737 ∧ 137*d ≤ 324*f d := by
  have zero := h.initial_up 0 (by norm_num)
  refine ⟨up B e, zero, h.one, h.nondec, h.sub_up, h.strong, ?_,
    strong_lower _ d h.nondec zero h.sub_up h.strong, h.costs _ scale l r⟩
  intro a ha x
  have s := size a
  by_cases first : a = 1
  · subst a
    have j := Nat.mul_le_mul_right (up B e x) s
    simpa using j
  by_cases small : a ≤ 35
  · exact h.lift_small _ _ _ (by omega) (by omega) (short a (by omega) small x)
  exact h.lift_tail _ _ _ (tail a (by omega))

end Sharp
