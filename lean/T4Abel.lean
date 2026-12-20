import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise algebra for the Abel curvature test. The comparison of
solutions and the integral transforms are proved in the manuscript. -/
namespace T4.Abel
variable {A B U V u e D : ℝ}

/-- Here R and S denote the integrals of U and V, K and L those
    of kU and k. The terms on the right are in the manuscript order. -/
theorem split (R S K L len : ℝ) (h : A*U = 1+K) :
    A*U^2+B*V^2 =
    u*e*(R+S) + u^2*(L-e*len) + u*(K-e*R-u*(L-e*len)) +
    (U-u*e*S+V*(B*V)+(U-u)*(A*U-1)) := by
  rw [show K = A*U-1 by linarith]
  ring

theorem bracket {S : ℝ} (hu : 0 ≤ u) (huU : u ≤ U)
    (hv : 0 ≤ V) (hvU : V ≤ U)
    (ha : 1 ≤ A*U) (hb : 0 ≤ B*V) (hb1 : B*V ≤ 1)
    (ha1 : (U-u)*A ≤ 1) (hs : 0 ≤ e*S) (hs1 : e*S ≤ D) :
    (1-D)*U ≤ U-u*e*S+V*(B*V)+(U-u)*(A*U-1) ∧
    U-u*e*S+V*(B*V)+(U-u)*(A*U-1) ≤ 3*U := by
  have hU := hu.trans huU
  have h1 : u*(e*S) ≤ U*D := mul_le_mul huU hs1 hs hU
  have h2 : 0 ≤ (U-u)*(A*U-1) := mul_nonneg (sub_nonneg.mpr huU) (sub_nonneg.mpr ha)
  have h3 : (U-u)*A*U ≤ 1*U := mul_le_mul_of_nonneg_right ha1 hU
  constructor
  · linarith [mul_nonneg hv hb]
  · linarith [mul_nonneg hu hs, mul_le_mul_of_nonneg_left hb1 hv]

/-- Integral bounds after multiplying by the weight at the inflection. -/
theorem compare {s M N X Y : ℝ} (hs : 0 < s)
    (hl : s*((1-D)*M) ≤ X) (hr : Y ≤ s*(3*N))
    (h : 3*N ≤ (1-D)*M) : 0 ≤ X-Y :=
  sub_nonneg.mpr (hr.trans ((mul_le_mul_of_nonneg_left h hs.le).trans hl))

theorem stationarity {Z p I N H₁ H₂ J : ℝ}
    (he : 0 ≤ e) (hu : 0 ≤ u) (hJ : 0 ≤ J)
    (h₁ : H₁ < 0) (h₂ : H₂ < 0)
    (hl : -H₁+I+J-N = 0)
    (hz : Z ≤ 3*H₂+p*u*I-I^2/2-u*e*N-u^2*(p-e)^2/2) :
    Z < 0 := by
  have hN : N = -H₁+I+J := by linarith
  rw [hN] at hz
  have hneg : u*e*(H₁-J) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu he) (by linarith)
  linarith [sq_nonneg (I-u*(p-e))]

end T4.Abel
#print axioms T4.Abel.split
#print axioms T4.Abel.bracket
#print axioms T4.Abel.compare
#print axioms T4.Abel.stationarity