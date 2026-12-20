import T4Abel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-! Algebraic end of the strengthened Abel comparison for the quartic.
    The stationary and first-moment estimates are analytic inputs. -/
namespace T4.QuarticAbel

private theorem exp_two : 7 < Real.exp 2 := by
  have h : (33/32 : ℝ) ≤ Real.exp (1/32) := by
    linarith [Real.add_one_le_exp (1/32)]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 33/32) h 64
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh
  linarith

private theorem log_six : Real.log 6 < 2 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 6)).mpr
  linarith [exp_two]

private theorem log_fortynine : Real.log 49 < 4 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 49)).mpr
  rw [show (4:ℝ) = 2+2 by norm_num, Real.exp_add]
  nlinarith [exp_two]

/-- At x=e^3/Q, b=1/(e A(m)), v=u/e and r=(p-e)/e the stationary
inequality retains the negative contribution from the lower cut. -/
theorem scale {x b v r : ℝ} (hx : 0 < x) (hb : 0 ≤ b) (hA : 3*x*b ≤ 2)
    (hv : 1 ≤ v) (hr : 1 ≤ r)
    (h : x*v ≤ x*b*(v-r)+3+Real.log (1+x)) : x < 5 := by
  by_contra! h5
  have bx : 0 ≤ x*b := mul_nonneg hx.le hb
  have xb : x*b ≤ x := by linarith
  have low : x ≤ x*v-x*b*(v-r) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr xb) (sub_nonneg.mpr hv),
      mul_nonneg bx (sub_nonneg.mpr hr)]
  have ht := Real.log_le_sub_one_of_pos (by linarith : 0 < (1+x)/6)
  rw [Real.log_div (by linarith : 1+x ≠ 0) (by norm_num : (6:ℝ) ≠ 0)] at ht
  linarith only [h5,low,h,ht,log_six]

/-- A tangent bound for q log q, with q=1-e∫V. -/
theorem tangent {q : ℝ} (hq : 0 < q) :
    -3*q-1/49 < q*Real.log q := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 49*q))
  rw [Real.log_inv, Real.log_mul (by norm_num : (49:ℝ) ≠ 0) hq.ne'] at h
  have t := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 49*q)
  rw [mul_sub, mul_inv_cancel₀ (by linarith : 49*q ≠ 0)] at t
  linarith only [t,mul_lt_mul_of_pos_left log_fortynine hq]

theorem mass {q x : ℝ} (hq : 0 < q) (hx : x < 5)
    (moment : (1-q^2)/2 + q*Real.log q ≤ 4*x*q) : 1/49 < q := by
  by_contra! small
  have hq2 : q^2 ≤ (1/49:ℝ)^2 := pow_le_pow_left₀ hq.le small 2
  linarith only [small,hq2,tangent hq,moment,mul_lt_mul_of_pos_right hx hq]

/-- The sum of the two positive contributions is bounded by U.
The inequality A*(B*V)*V ≤ 1 follows by integrating the derivative
of A*(B*V) and using S*V ≤ 1. -/
theorem remainder {A B U V u y : ℝ}
    (ha : 0 < A) (hu : 0 ≤ u) (huU : u ≤ U) (hv : 0 ≤ V)
    (hb : 0 ≤ B*V) (haU : 1 ≤ A*U) (hd : A*(U-u) ≤ 1)
    (hab : A*(B*V)*V ≤ 1) (hy : 0 ≤ y) (hq : 1/49 ≤ 1-y) :
    U/49 ≤ U-u*y+V*(B*V)+(U-u)*(A*U-1) ∧
    U-u*y+V*(B*V)+(U-u)*(A*U-1) ≤ 2*U := by
  have hU := hu.trans huU
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hq hU, mul_le_mul_of_nonneg_right huU hy,
      mul_nonneg hv hb, mul_nonneg (sub_nonneg.mpr huU) (sub_nonneg.mpr haU)]
  · apply le_of_mul_le_mul_left _ ha
    linarith only [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr haU),
      hab, mul_nonneg ha.le (mul_nonneg hu hy)]

/-- Integrals and the completion of the square at a stationary shot. -/
theorem curvature {s H J X Y Z p u e I N H₁ H₂ T : ℝ}
    (hs : 0 < s) (hl : s*(H/49) ≤ X) (hr : Y ≤ s*(2*J)) (test : 98*J ≤ H)
    (he : 0 ≤ e) (hu : 0 ≤ u) (hT : 0 ≤ T)
    (h₁ : H₁ < 0) (h₂ : H₂ < 0) (hlp : -H₁+I+T-N = 0)
    (hz : Z ≤ 3*H₂+p*u*I-I^2/2-u*e*N-u^2*(p-e)^2/2-(X-Y)) :
    Z < 0 := by
  have ab : Y ≤ X := hr.trans ((mul_le_mul_of_nonneg_left
    (by linarith : 2*J ≤ H/49) hs.le).trans hl)
  exact T4.Abel.stationarity (p := p) he hu hT h₁ h₂ hlp (by linarith only [hz,ab])

end T4.QuarticAbel
#print axioms T4.QuarticAbel.scale
#print axioms T4.QuarticAbel.tangent
#print axioms T4.QuarticAbel.mass
#print axioms T4.QuarticAbel.remainder
#print axioms T4.QuarticAbel.curvature
