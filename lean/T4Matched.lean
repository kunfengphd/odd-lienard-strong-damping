import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace T4.Matched

/-- At any matched value at least one, the incoming loss is at least 1/2. -/
theorem basic_inflow {x v L : ℝ} (le : x ≤ 1) (hv : 1 ≤ v)
    (gap : (1-x)*v + x^2/2 ≤ L) : 1/2 ≤ L := by
  linarith [sq_nonneg (1-x), mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hv)]

/-- Quantitative version in the large product regime, in scaled variables. -/
theorem inflow {n x v i L : ℝ} (n0 : 270 ≤ n)
    (lower : 98/100*n ≤ v) (left : 1-9/n ≤ x)
    (right : 162/100/n ≤ 1-x) (integral : 1/2-15/n ≤ i)
    (gap : (1-x)*v + x^2/2 + 3*i ≤ L) : 3 < L := by
  have np : 0 < n := by linarith
  have b := mul_le_mul right lower (by positivity : 0 ≤ 98/100*n) (by
    exact le_trans (by positivity) right)
  rw [show 162/100/n*(98/100*n) = 162/100*(98/100) by field_simp] at b
  have a := (div_le_iff₀ np).mpr (show (9:ℝ) ≤ 1/30*n by linarith)
  have c := (div_le_iff₀ np).mpr (show (15:ℝ) ≤ 1/18*n by linarith)
  linarith [sq_nonneg (x-1)]

/-- The cut identity after scaling and differentiation. The variable d is
    f times the outgoing contribution. The variable cost is the elasticity term. -/
theorem cut_loss {a b i e d cost w v : ℝ}
    (value : w = a-b+d)
    (deriv : v = a^2/2-3*i-e+(a-b)*d-cost) :
    w-v = a-a^2/2+3*i-b+e+(1-a+b)*d+cost := by
  rw [value,deriv]
  ring

theorem outflow {a b i e d cost w v m δ : ℝ}
    (value : w = a-b+d)
    (deriv : v = a^2/2-3*i-e+(a-b)*d-cost)
    (mp : 1098 ≤ m) (dm : m*δ ≤ 201/100)
    (low : 1+19/10/m ≤ a) (hi : i ≤ 53/100)
    (be : -b+e ≤ 1/1000) (bp : b ≤ 1/1000000/m)
    (dp : 0 ≤ d) (dl : d ≤ 103/100*m)
    (elastic : cost ≤ d*(125/100*δ+1/100000/m)) : w-v < 3 := by
  have p : 0 < m := by linarith
  have slope : 1-a+b+(125/100*δ+1/100000/m) ≤ 63/100/m := by
    apply le_of_mul_le_mul_right _ p
    have h := (div_le_iff₀ p).mp (show 19/10/m ≤ a-1 by linarith)
    have k := (le_div_iff₀ p).mp bp
    rw [div_mul_cancel₀ _ p.ne', add_mul, add_mul (125/100*δ), div_mul_cancel₀ _ p.ne']
    linarith
  have h := mul_le_mul_of_nonneg_left slope dp
  have k := mul_le_mul_of_nonneg_right dl (by positivity : 0 ≤ 63/100/m)
  rw [show 103/100*m*(63/100/m) = 103/100*(63/100) by field_simp] at k
  rw [cut_loss value deriv]
  linarith [sq_nonneg (a-1)]

/-- Both slope comparisons follow without dividing by a small value of W. -/
theorem matched {f z w v p t q : ℝ}
    (hz : z=q*f) (eq : f*w=z*p)
    (gap : f*(w-f*v)<z*(p-z*t)) : q^2*t < v := by
  subst z
  have a : f^2*(q^2*t) < f^2*v := by linarith
  exact lt_of_mul_lt_mul_left a (sq_nonneg f)

theorem constant {f w v : ℝ} (gap : f*(w-f*v)<f*w) : 0 < v := by
  exact lt_of_mul_lt_mul_left (show f^2*0 < f^2*v by linarith) (sq_nonneg f)

theorem order_cost {n m : ℕ} (cost : 2*m+4 ≤ n) (bound : n ≤ 35)
    (large : 14 < m) (even : ∃ a : ℕ, m=2*a) : False := by
  obtain ⟨a,ha⟩ := even
  omega

end T4.Matched
#print axioms T4.Matched.basic_inflow
#print axioms T4.Matched.inflow
#print axioms T4.Matched.cut_loss
#print axioms T4.Matched.outflow
#print axioms T4.Matched.matched
#print axioms T4.Matched.constant
#print axioms T4.Matched.order_cost
