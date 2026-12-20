import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory
noncomputable section
namespace T4.Terminal

/-- The weight can be extended by zero below the moving endpoint.
    In the application it is m y^(m-1) (u-U+v). -/
theorem moment_bound (w : ℝ → ℝ) (r : ℝ)
    (hw : Integrable w) (hx : Integrable (fun y => y * w y))
    (hn : ∀ y, 0 ≤ w y) (hs : ∀ y, y < r → w y = 0) :
    r * (∫ y, w y) ≤ ∫ y, y * w y := by
  rw [← integral_const_mul]
  apply integral_mono (hw.const_mul r) hx
  intro y
  change r * w y ≤ y * w y
  rcases lt_or_ge y r with h|h
  · rw [hs y h, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right h (hn y)

/-- Positive incoming offset from the two moment identities.
    d represents r^m. The ODE derivation of the identities is separate. -/
theorem positive_offset (w : ℝ → ℝ) {m U r W F d : ℝ}
    (hm : 0 < m) (hu : 0 < U) (hr : 0 < r) (hd : 0 < d)
    (hw : Integrable w) (hx : Integrable (fun y => y * w y))
    (hn : ∀ y, 0 ≤ w y) (hs : ∀ y, y < r → w y = 0)
    (h₀ : (∫ y, w y) = U * (W + d))
    (h₁ : (m+1) * (∫ y, y * w y) = m * U * ((m+1)*F+r*d))
    (hW : 0 ≤ W) : 0 < F := by
  have h := moment_bound w r hw hx hn hs
  rw [h₀] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ m+1 by linarith)
  rw [h₁] at h'
  have hpos : 0 < r*U*d := mul_pos (mul_pos hr hu) hd
  have hw' : 0 ≤ (m+1)*r*U*W :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hr.le) hu.le) hW
  have hfin : 0 < (m*U*(m+1))*F := by linarith
  exact pos_of_mul_pos_right hfin (mul_nonneg (mul_pos hm hu).le (by linarith))

theorem exponent (m j K : ℝ) :
    (2*K+1-j)*(2*m+1) - (j+1)*(2*K+1) =
      (2*m-j)*(2*K+1)-j*(2*m+1) := by ring

/-- Strict comparison after multiplying the difference of the
    two beta moment estimates by (2m+4)/m. -/
theorem beta_gap {a b : ℝ} (ha : 2 ≤ a) (hb : 7/13 ≤ b) :
    (27/64 : ℝ)*(a+144/7) < a + 30/7 + 300/49*b := by linarith

theorem resonance_degree {n j m k : ℕ} (hm : 3 ≤ m) (hj : m < j)
    (hk : k = m) (hn : m+j+k+3 ≤ n) : 13 ≤ n := by omega

theorem equal_order_degree {n m : ℕ} (hm : 4 ≤ m)
    (hn : m+m+2 ≤ n) (ht : n ≤ 11) : m = 4 ∧ (n = 10 ∨ n = 11) := by omega

end T4.Terminal
#print axioms T4.Terminal.moment_bound
#print axioms T4.Terminal.positive_offset
#print axioms T4.Terminal.exponent
#print axioms T4.Terminal.beta_gap
#print axioms T4.Terminal.resonance_degree
#print axioms T4.Terminal.equal_order_degree
