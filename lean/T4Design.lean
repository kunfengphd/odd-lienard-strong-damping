import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace T4.Design

/-- The comparison of losses at a moving match is exactly a comparison of slopes. -/
theorem slope {F W W' q p p' : ℝ} (matchPoint : W = q*p)
    (loss : F*(W-F*W') < (q*F)*(p-(q*F)*p')) :
    q^2*p' < W' := by
  have e : 0 < F^2*(W'-q^2*p') := by
    rw [matchPoint] at loss
    linarith
  by_contra! h
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg F)
    (sub_nonpos.mpr h))) e

theorem rising {F W W' : ℝ} (loss : F*(W-F*W') < F*W) : 0 < W' := by
  by_contra! h
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg F) h]

/-- The transport bound for H uses f P X ≥ f and X ≤ f + z. -/
theorem offset {f P X z : ℝ} (hf : 0 ≤ f)
    (hP : 1 ≤ P*X) (hX : X ≤ f+z) :
    0 ≤ z-X+f*X*P := by
  linarith [mul_le_mul_of_nonneg_left hP hf]

theorem losses {L U V T : ℝ} (h : L ≤ (31/32)*T)
    (p : 0 < T) (a : T ≤ U) (b : T ≤ V) : L < U ∧ L < V := by
  constructor <;> linarith

theorem orders {P : ℕ → Prop}
    (small : ∀ m : ℕ, m % 2 = 0 → 2 ≤ m → m ≤ 14 → P m)
    (middle : ∀ m : ℕ, m % 2 = 0 → 16 ≤ m → m ≤ 998 → P m)
    (large : ∀ m : ℕ, m % 2 = 0 → 1000 ≤ m → P m)
    {m : ℕ} (even : m % 2 = 0) (hm : 2 ≤ m) : P m := by
  by_cases h : m ≤ 14
  · exact small m even hm h
  by_cases k : m ≤ 998
  · exact middle m even (by omega) k
  exact large m even (by omega)

/-- In velocity coordinates u is displacement divided by a, x velocity divided by V₀.
    The differentiated damping force is p*x'. -/
theorem coordinate {u x v xp up vp p ε F : ℝ}
    (dx : xp = -u-ε*F) (du : up = x)
    (change : v = -u-ε*F) (dv : vp = -up-ε*(p*xp)) :
    xp = v ∧ vp = -x-ε*p*v ∧ u = -(v+ε*F) := by
  rw [dv, dx, du, change]
  exact ⟨rfl, by ring, by ring⟩

theorem work {x v xp vp ε p : ℝ}
    (dx : xp = v) (dv : vp = -x-ε*p*v) :
    x*xp+v*vp = -ε*p*v^2 := by rw [dx, dv]; ring

theorem shifted_work {x y xp yp ε f : ℝ}
    (dx : xp = y-ε*x*f) (dy : yp = -x) :
    x*xp+y*yp = -ε*x^2*f := by rw [dx, dy]; ring

end T4.Design

#print axioms T4.Design.slope
#print axioms T4.Design.rising
#print axioms T4.Design.offset
#print axioms T4.Design.losses
#print axioms T4.Design.orders
#print axioms T4.Design.coordinate
#print axioms T4.Design.work
#print axioms T4.Design.shifted_work
