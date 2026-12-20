import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

namespace T4.Effective

/-- The degree left by the first untreated equal contact and the first
    possible resonance. K is an odd critical order in the second case. -/
theorem cost {m j K n : ℕ} (hm : 14 ≤ m)
    (h : (m = j ∧ 2*m+4 ≤ n) ∨
         (m < j ∧ j < K ∧ j%2=0 ∧ m+j+K+3 ≤ n)) :
    32 ≤ n ∧ (n = 32 → m = 14 ∧ j = 14) := by omega

/-- Transfer the two strict slope margins without a division by the
    possibly small positive values W,p. -/
theorem separate {m F W p z q s t : ℝ}
    (hm : 0 < m) (hf : 0 < F) (hq : 0 < q) (hp : 0 < p)
    (he : W = q*p) (hz : z = q*F)
    (hw : (10000*m-10001)*W ≤ 10000*m*(F*s))
    (ht : 1000*m*(z*t) ≤ (1000*m-1001)*p) :
    q^2*t < s := by
  subst W
  subst z
  have v := mul_le_mul_of_nonneg_left ht hq.le
  have u : 0 < q*p := mul_pos hq hp
  by_contra! c
  have a := mul_le_mul_of_nonneg_left c (mul_pos hm hf).le
  linarith

/-- The middle-scale curvature inequality at any matched point.
    The two interval tests bound the dimensionless curvatures. -/
theorem bend {F W p z q s t : ℝ}
    (hq : 0 < q) (he : W = q*p) (hz : z = q*F)
    (hw : 100*F^2*s+4*W < 0)
    (ht : 0 < 100*z^2*t+4*p) :
    s < q^3*t := by
  subst z
  subst W
  by_contra! c
  have h := mul_le_mul_of_nonneg_left c (sq_nonneg F)
  linarith [mul_pos hq ht]

/-- Quantitative propagation of the lower estimates on the two highest
    derivatives of the loss Q, once the differential identities hold. -/
theorem loss {m N V a b c d : ℝ}
    (hm : 10^40 ≤ m) (hn : 0 < N) (hv : 1 ≤ V)
    (h1 : (8:ℝ)/10*m*N ≤ a) (h2 : 8/10*m^2*N ≤ b)
    (hc : -(10^14) ≤ c) (hd : -(10^30)*m ≤ d)
    (ha : a ≤ 3*m*N) (hv' : 8/5 ≤ V) :
    m*N ≤ V^2*a+V*c*N ∧
    m^2*N ≤ V^3*b+3*V^2*c*a+(V*c^2+V^2*d)*N := by
  have pm : 0 < m := by linarith
  have pv : 0 < V := by linarith
  have pa : 0 < a := by have : 0 < m*N := mul_pos pm hn; linarith
  have p1 : 0 < m*N := mul_pos pm hn
  have p2 : 0 < m^2*N := mul_pos (sq_pos_of_pos pm) hn
  have small : (10:ℝ)^32*m*N ≤ m^2*N := by
    have r := mul_le_mul_of_nonneg_right (show (10:ℝ)^32 ≤ m by linarith) p1.le
    linarith
  constructor
  · have r : m*N ≤ V*a+c*N := by
      have r1 := mul_le_mul_of_nonneg_right hv' pa.le
      have r2 := mul_le_mul_of_nonneg_right hc hn.le
      have r3 := mul_le_mul_of_nonneg_right hm hn.le
      linarith
    linarith [mul_le_mul_of_nonneg_left r pv.le, mul_le_mul_of_nonneg_right hv p1.le]
  · have pb : 0 < b := by linarith
    have r : m^2*N ≤ V*b+3*c*a+d*N := by
      have r1 := mul_le_mul_of_nonneg_right hv' pb.le
      have r2 := mul_le_mul_of_nonneg_right hc pa.le
      have r3 := mul_le_mul_of_nonneg_right hd hn.le
      linarith
    have hvs : 1 ≤ V^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left r (sq_nonneg V),
      mul_le_mul_of_nonneg_right hvs p2.le,
      mul_nonneg (mul_nonneg pv.le (sq_nonneg c)) hn.le]


/-- After both order-twelve tests the first possible unresolved
    integer resonance costs 66. The arithmetic does not assert that
    all the needed balance conditions can be simultaneously met. -/
theorem resonance66 {m j K : ℕ} (hm : 14 ≤ m)
    (me : m % 2 = 0) (je : j % 2 = 0) (ko : K % 2 = 1)
    (mj : m < j) (jk : j < K)
    (eq : 2*m*(2*K+1) = j*(2*K+1) + j*(2*m+1)) :
    66 ≤ m+j+K+3 := by
  by_contra h
  have ms : m = 14 ∨ m = 16 ∨ m = 18 := by omega
  rcases ms with rfl|rfl|rfl
  · have js : j = 16 ∨ j = 18 ∨ j = 20 ∨ j = 22 := by omega
    rcases js with rfl|rfl|rfl|rfl <;> omega
  · have js : j = 18 ∨ j = 20 ∨ j = 22 := by omega
    rcases js with rfl|rfl|rfl <;> omega
  · have js : j = 20 := by omega
    subst j
    omega

end T4.Effective
#print axioms T4.Effective.resonance66

#print axioms T4.Effective.cost
#print axioms T4.Effective.separate
#print axioms T4.Effective.bend
#print axioms T4.Effective.loss