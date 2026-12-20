import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Algebraic and order comparisons for the real-root arc test.
The differential and integral estimates supplying the inputs are not assumed
to be formalized by these lemmas. -/
namespace T4.RealArcs
variable {s p K c d r : ℝ}

theorem root_curvature (hr : 0 < r) (hc : 2 * r < c) :
    (c - r)^2 < c^2 - 2 * r^2 := by
  nlinarith [mul_lt_mul_of_pos_left hc hr]

theorem two_roots (hr : 0 < r) (hc : 2 * r < c) :
    (c + d - r)^2 < 2 * (c^2 + d^2 - 2*r^2) := by
  nlinarith [root_curvature hr hc, sq_nonneg (c - r - d)]

theorem first_arc (hs : 0 ≤ s) (hp : 3 + 4*s ≤ 5*p)
    (hk : 1 + p^2 ≤ K) : (2 + s)^2 < 4*K := by
  have hh : (3+4*s)^2 ≤ (5*p)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 5*p-(3+4*s) by linarith)
      (show 0 ≤ 5*p+(3+4*s) by linarith)]
  nlinarith [sq_nonneg (39*s-2)]

theorem middle_arc (hs : 0 ≤ s) (hp : 3 + 4*s ≤ 5*p)
    (hk : 2 + 2*s^2 + p^2 ≤ 2*K) : (2 + s)^2 < 4*K := by
  have hh : (3+4*s)^2 ≤ (5*p)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 5*p-(3+4*s) by linarith)
      (show 0 ≤ 5*p+(3+4*s) by linarith)]
  nlinarith [sq_nonneg (107*s-26)]

theorem third_arc (hk : 1 < K) : (2 : ℝ)^2 < 4*K := by
  linarith

/-- A second downward crossing using the same branch would force
    its accumulated integral to be strictly larger at the cut. -/
theorem repeated_branch {A B L a b : ℝ} (hprev : L < a)
    (hnext : b < L) (ha : a ≤ A) (hb : B ≤ b) : B < A :=
  lt_of_le_of_lt hb (lt_trans hnext (lt_of_lt_of_le hprev ha))

end T4.RealArcs
#print axioms T4.RealArcs.root_curvature
#print axioms T4.RealArcs.two_roots
#print axioms T4.RealArcs.first_arc
#print axioms T4.RealArcs.middle_arc
#print axioms T4.RealArcs.third_arc
#print axioms T4.RealArcs.repeated_branch