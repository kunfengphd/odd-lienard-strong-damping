import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace T4.First

/-- No compatible strict first variations in the constant and one
    additional shape direction implies equality of normalized slopes. -/
theorem equal_slope {a b : ℝ}
    (block : ∀ x y : ℝ, ¬ (x + a*y < 0 ∧ 0 < x + b*y)) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (block (-(a+b)/2) 1 ⟨by linarith, by linarith⟩)
  · exact h
  · exact False.elim (block ((a+b)/2) (-1) ⟨by linarith, by linarith⟩)

theorem order_at_decrease {a b : ℝ}
    (block : ∀ x : ℝ, ¬ (x-a < 0 ∧ 0 < x-b)) : a ≤ b := by
  by_contra! h
  exact block ((a+b)/2) ⟨by linarith, by linarith⟩

/-- The Euler identity at two multiple zeros in the normalized quartic. -/
theorem fourth_moment {p q r a b c d e f : ℝ}
    (h₁ : p+2*q*a+3*r*b+4*c = 0)
    (h₂ : p+2*q*d+3*r*e+4*f = 0)
    (h₃ : a = d) (h₄ : b = e) : c = f := by
  rw [h₃,h₄] at h₁
  linarith

/-- Finite counting after transverse splittings have been ruled out.
    A and B count the two directions of quadratic tangency. -/
theorem first_pattern {s A B : ℕ} (bad : 6 ≤ s+2*(A+B)) (par : s%2=0)
    (simple : s < 6) (one : 4 ≤ s → A+B = 0)
    (same : s = 0 → A+B < 3)
    (pair : s = 2 → A ≤ 1 ∧ B ≤ 1) :
    s = 2 ∧ A = 1 ∧ B = 1 := by omega

theorem five_changes {k : ℕ} (orth : 4 ≤ k) (opposite : k%2 = 1) :
    5 ≤ k := by omega

end T4.First

#print axioms T4.First.equal_slope
#print axioms T4.First.order_at_decrease
#print axioms T4.First.fourth_moment
#print axioms T4.First.first_pattern
#print axioms T4.First.five_changes
