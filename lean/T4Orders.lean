import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace T4.Orders

/-- Here m and j are even, K is odd and K > j > m.
    Write the resonance after moving the subtraction to the right. -/
theorem resonance {m j K : ℕ} (hm : 6 ≤ m)
    (me : m % 2 = 0) (je : j % 2 = 0) (ko : K % 2 = 1)
    (mj : m < j) (jk : j < K)
    (eq : 2*m*(2*K+1) = j*(2*K+1) + j*(2*m+1)) :
    46 ≤ m+j+K+3 := by
  by_contra h
  have lim : j < 2*m := by
    by_contra! h'
    have hi := Nat.mul_le_mul_right (2*K+1) h'
    have hp : 0 < j*(2*m+1) := Nat.mul_pos (by omega) (by omega)
    omega
  have ms : m = 6 ∨ m = 8 ∨ m = 10 ∨ m = 12 := by omega
  rcases ms with rfl|rfl|rfl|rfl
  · have js : j = 8 ∨ j = 10 := by omega
    rcases js with rfl|rfl <;> omega
  · have js : j = 10 ∨ j = 12 ∨ j = 14 := by omega
    rcases js with rfl|rfl|rfl <;> omega
  · have js : j = 12 ∨ j = 14 ∨ j = 16 := by omega
    rcases js with rfl|rfl|rfl <;> omega
  · have js : j = 14 := by omega
    subst j
    omega

theorem first_example :
    2*12*(2*17+1) = 14*(2*17+1) + 14*(2*12+1) ∧
    12+14+17+3 = (46 : ℕ) := by decide

/-- The cost of two equal even orders after the two curvature exclusions. -/
theorem matching {m n : ℕ} (me : m % 2 = 0) (hm : 6 < m)
    (h : 2*m+2 ≤ n) (h₂ : n ≠ 2*m+2) (h₃ : n ≠ 2*m+3) :
    20 ≤ n ∧ (n = 20 → m = 8) := by omega

theorem count {turns exceptional n N : ℕ}
    (cost : turns + 2*exceptional ≤ n) (bound : N ≤ turns + 2*exceptional) :
    N ≤ n := by omega

end T4.Orders
#print axioms T4.Orders.resonance
#print axioms T4.Orders.first_example
#print axioms T4.Orders.matching
#print axioms T4.Orders.count
