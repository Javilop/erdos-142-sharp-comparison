/- Copyright 2026 Javi Lopez, with OpenAI Codex (Astra). Apache 2.0.
Integer normalisation from the sampled rational profile in Section 6.
The hypotheses on that profile are proved in the paper. -/
module
public import Lower
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Sharp
set_option autoImplicit false

/-- B(n) = H(162 n / d) d / 324, with e = 32400 / d. -/
structure Sample (B : ℕ → ℚ) (e : ℚ) : Prop where
  pos : 0 ≤ e
  le : e ≤ 1
  mono : Monotone B
  sub : ∀ x y, B (x+y) ≤ B x + B y
  sep : ∀ x y, y ≤ x → B x + B y ≤ B (2*x+y)
  cap : ∀ x : ℕ, 20 * (x : ℚ) ≤ 81 * B x
  lin : ∀ x : ℕ, e * (x : ℚ) ≤ 200 → B x = (x : ℚ)

def mix (B : ℕ → ℚ) (e : ℚ) (x : ℕ) := (1-e)*B x + e*x
def up (B : ℕ → ℚ) (e : ℚ) (x : ℕ) := ⌈mix B e x⌉₊

namespace Sample
variable {B : ℕ → ℚ} {e : ℚ}

theorem initial (h : Sample B e) (x : ℕ) (u : e*x ≤ 200) : mix B e x = x := by
  unfold mix
  rw [h.lin x u]
  ring

theorem initial_up (h : Sample B e) (x : ℕ) (u : e*x ≤ 200) : up B e x = x := by
  unfold up
  rw [h.initial x u, Nat.ceil_natCast]

theorem cap_mix (h : Sample B e) (x : ℕ) : 20 * (x : ℚ) ≤ 81 * mix B e x := by
  have t := mul_le_mul_of_nonneg_left (h.cap x) (sub_nonneg.mpr h.le)
  unfold mix
  linarith only [t, mul_nonneg h.pos (Nat.cast_nonneg (α := ℚ) x)]

theorem above (h : Sample B e) (x : ℕ) : (up B e x : ℚ) < mix B e x + 1 := by
  apply Nat.ceil_lt_add_one
  linarith only [h.cap_mix x, Nat.cast_nonneg (α := ℚ) x]

theorem nondec (h : Sample B e) : Monotone (up B e) := by
  intro x y le
  apply Nat.ceil_le_ceil
  exact add_le_add (mul_le_mul_of_nonneg_left (h.mono le) (sub_nonneg.mpr h.le))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) h.pos)

theorem sub_mix (h : Sample B e) (x y : ℕ) :
    mix B e (x+y) ≤ mix B e x + mix B e y := by
  unfold mix
  rw [Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_left (h.sub x y) (sub_nonneg.mpr h.le)]

theorem sub_up (h : Sample B e) (x y : ℕ) :
    up B e (x+y) ≤ up B e x + up B e y :=
  le_trans (Nat.ceil_le_ceil (h.sub_mix x y)) (Nat.ceil_add_le _ _)

theorem one (h : Sample B e) : up B e 1 = 1 :=
  h.initial_up 1 (by simpa using (show e ≤ 200 by linarith [h.le]))

theorem bounded (h : Sample B e) (n : ℕ) : up B e n ≤ n := by
  induction n with
  | zero => rw [h.initial_up 0 (by norm_num)]
  | succ n ih => exact le_trans (h.sub_up n 1) (Nat.add_le_add ih h.one.le)

theorem strong (h : Sample B e) (x y : ℕ) (hx : 0 < x) (le : y ≤ x) :
    up B e x + up B e y ≤ up B e (2*x+y-1) := by
  by_cases p : e*(3*(x : ℚ)) ≤ 200
  · have u : 2*x+y-1 ≤ 3*x := by omega
    rw [h.initial_up (2*x+y-1) (by exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr u) h.pos) (by push_cast; exact p))]
    have a := h.bounded x
    have b := h.bounded y
    omega
  · have t : mix B e x + mix B e y + e*x ≤ mix B e (2*x+y) := by
      unfold mix
      push_cast
      linarith only [mul_le_mul_of_nonneg_left (h.sep x y le) (sub_nonneg.mpr h.le)]
    have r := h.sub_mix (2*x+y-1) 1
    rw [show 2*x+y-1+1 = 2*x+y by omega, h.initial 1 (by push_cast; linarith [h.le]), Nat.cast_one] at r
    have o : mix B e (2*x+y-1) ≤ (up B e (2*x+y-1) : ℚ) := Nat.le_ceil _
    apply (Nat.cast_le (α := ℚ)).mp
    rw [Nat.cast_add]
    linarith only [t, r, o, h.above x, h.above y, p]


/-- This covers q = 2a-1, b = r₃(a), 2 ≤ a ≤ 35. -/
theorem lift_small (h : Sample B e) (q b x : ℕ) (hb : b ≤ 35)
    (margin : 3*b ≤ 2*q) (lift : b * B x ≤ B (q*x)) :
    b * up B e x ≤ up B e (q*x) := by
  by_cases p : e * ((q*x : ℕ) : ℚ) ≤ 200
  · rw [h.initial_up _ p]
    exact le_trans (Nat.mul_le_mul_left b (h.bounded x)) (Nat.mul_le_mul_right x (by omega))
  · have r : 3 * (b : ℚ) ≤ 2 * q := by exact_mod_cast margin
    have t : (b : ℚ) ≤ 35 := by exact_mod_cast hb
    have u := mul_le_mul_of_nonneg_left r (mul_nonneg h.pos (Nat.cast_nonneg (α := ℚ) x))
    have v := mul_le_mul_of_nonneg_left lift (sub_nonneg.mpr h.le)
    have w := mul_le_mul_of_nonneg_left (h.above x).le (Nat.cast_nonneg (α := ℚ) b)
    have l : mix B e (q*x) ≤ (up B e (q*x) : ℚ) := Nat.le_ceil _
    apply (Nat.cast_le (α := ℚ)).mp
    rw [Nat.cast_mul]
    unfold mix at l w
    rw [Nat.cast_mul] at l p
    linarith only [u, v, w, l, p, t]

/-- The paper checks 81 b ≤ 20 q for every a ≥ 36. -/
theorem lift_tail (h : Sample B e) (q b x : ℕ) (hb : 81*b ≤ 20*q) :
    b * up B e x ≤ up B e (q*x) := by
  have cap := h.cap_mix (q*x)
  have l : mix B e (q*x) ≤ (up B e (q*x) : ℚ) := Nat.le_ceil _
  have j : 20 * (q*x) ≤ 81 * up B e (q*x) := by
    have t : 20 * (↑(q*x : ℕ) : ℚ) ≤ 81 * (up B e (q*x) : ℚ) := by linarith only [cap,l]
    exact_mod_cast t
  have v := Nat.mul_le_mul_right x hb
  rw [Nat.mul_assoc, Nat.mul_assoc] at v
  have w := Nat.mul_le_mul_left b (h.bounded x)
  omega

/-- An explicit finite excess above the lower certificate, prior to division. -/
theorem costs (h : Sample B e) (d : ℕ)
    (scale : e*d = 32400)
    (l : 324 * B d = 137 * d)
    (r : 324 * B (2*d) = 160 * d) :
    137 * up B e (2*d) ≤ 160 * up B e d + 3693737 ∧
    137 * d ≤ 324 * up B e d := by
  have j : mix B e d ≤ (up B e d : ℚ) := Nat.le_ceil _
  have k := h.above (2*d)
  have t := congrArg (e * ·) l
  have u := congrArg (e * ·) r
  unfold mix at j k
  push_cast at k
  have low : 137 * (d : ℚ) ≤ 324 * (up B e d : ℚ) := by linarith only [j,l,t,scale]
  have hi : 137 * (up B e (2*d) : ℚ) ≤ 160 * (up B e d : ℚ) + 3693737 := by
    linarith only [l,r,j,k,t,u,scale]
  constructor
  · exact_mod_cast hi
  · exact_mod_cast low

end Sample
end Sharp
