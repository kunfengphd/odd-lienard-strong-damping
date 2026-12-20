import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set
namespace T4.Strength

/-- A strict gap at one strength propagated by a chord below it
and a normalized upper bound above it. -/
theorem propagate {A B : ℝ → ℝ} {s d m : ℝ}
    (pos : 0 < s) (cv : ConvexOn ℝ (Ici 0) A)
    (test : A s < m*s) (bridge : m*s ≤ A 0 + d*s)
    (tangent : ∀ t, 0 ≤ t → A 0 + d*t ≤ B t)
    (recordB : ∀ t, 0 ≤ t → m*t ≤ B t)
    (scaleA : ∀ t, s ≤ t → s*A t ≤ t*A s)
    {t : ℝ} (pt : 0 < t) : A t < B t := by
  rcases le_total t s with ts|st
  · have q := div_pos pt pos
    have p : 0 ≤ 1-t/s := sub_nonneg.mpr ((div_le_one pos).mpr ts)
    have h := cv.2 (show (0 : ℝ) ∈ Ici 0 from by simp)
      (show s ∈ Ici 0 from pos.le) p q.le (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ pos.ne'] at h
    have v := mul_lt_mul_of_pos_left (test.trans_le bridge) q
    rw [mul_add,← mul_assoc,show t / s * d * s = d*t by field_simp] at v
    linarith [tangent t pt.le]
  · have h := mul_lt_mul_of_pos_left test pt
    have k := mul_le_mul_of_nonneg_left (recordB t pt.le) pos.le
    exact lt_of_mul_lt_mul_left (by linarith [scaleA t st] : s*A t < s*B t) pos.le

/-- Transfer the differentiated width inequality and exclude the
low positive matched levels, for arbitrary contact order. -/
theorem width {m r c w s v d e f : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hs : 0 < s) (hf : 0 < f)
    (hd : 0 ≤ d) (he : m*e ≤ c*(w+s)+m*w*d)
    (der : r*v = m*(1-e)+c*(w+s))
    (mom : (m+1)*r*w = (m+1)*m*(f-d)-r*s)
    (small : f*w ≤ 1) : w < f*v := by
  have b : m*(1-w*d) ≤ r*v := by linarith
  have r1 := mul_le_mul_of_nonneg_left b (mul_pos (show 0 < m+1 by linarith) hf).le
  have r2 := mul_le_mul_of_nonneg_left small
    (mul_nonneg (mul_pos (show 0 < m+1 by linarith) hm).le hd)
  have ans : (m+1)*r*w < (m+1)*r*(f*v) := by linarith [mul_pos hr hs]
  exact lt_of_mul_lt_mul_left ans (mul_pos (by linarith : 0 < m+1) hr).le

end T4.Strength
#print axioms T4.Strength.propagate
#print axioms T4.Strength.width