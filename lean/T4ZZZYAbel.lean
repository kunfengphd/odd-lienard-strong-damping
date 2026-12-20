import T4ZZZQuartic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set
namespace T4.VariableAbel

def cap (y : ℝ) := 5*y/(4*(1+y))
def gap (y : ℝ) := -cap y - Real.log (1-cap y) - y + Real.log (1+y)

theorem cap_lt {y : ℝ} (hy : 0 ≤ y) (h : y < 4) : cap y < 1 :=
  (div_lt_iff₀ (by positivity : 0 < 4*(1+y))).mpr (by linarith)

theorem gap_deriv {y : ℝ} (hy : 0 ≤ y) (h : y < 4) :
    HasDerivAt gap (y*(2*y-3)^2/(4*(4-y)*(1+y)^2)) y := by
  have d := (hasDerivAt_id' y).const_add (1:ℝ)
  have dc : HasDerivAt cap (5/(4*(1+y)^2)) y := by
    have q := ((hasDerivAt_id' y).const_mul 5).div (d.const_mul 4)
      (by change 4*(1+y) ≠ 0; positivity)
    convert! q using 1
    have a : 0 < 1+y := by positivity
    field_simp
    ring
  have a : 0 < 1+y := by positivity
  have b := sub_pos.mpr (cap_lt hy h)
  have c := sub_pos.mpr h
  have l := (dc.const_sub 1).log b.ne'
  have z := ((dc.neg.sub l).sub (hasDerivAt_id' y)).add (d.log a.ne')
  convert! z using 1
  unfold cap
  have hh : 1 - 5*y/(4*(1+y)) = (4-y)/(4*(1+y)) := by field_simp; ring
  rw [hh]
  field_simp
  ring

theorem gap_nonneg {y : ℝ} (hy : 0 ≤ y) (h : y < 4) : 0 ≤ gap y := by
  have der : ∀ x ∈ Icc (0:ℝ) y, HasDerivAt gap (x*(2*x-3)^2/(4*(4-x)*(1+x)^2)) x :=
    fun _ hx => gap_deriv hx.1 (hx.2.trans_lt h)
  have mon : MonotoneOn gap (Icc 0 y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
    · exact fun _ hx => (der _ hx).continuousAt.continuousWithinAt
    · exact fun _ hx => (der _ (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have b : x ∈ Icc 0 y := interior_subset hx
      rw [(der _ b).deriv]
      exact div_nonneg (mul_nonneg b.1 (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (by linarith [b.2])) (sq_nonneg _))
  have h0 : gap 0 = 0 := by norm_num [gap,cap]
  exact h0.symm.trans_le (mon (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy)

/-- Constant forcing comparison, with no integral moment input. -/
theorem rational {y z : ℝ} (hy : 0 < y) (hz : z < 1)
    (identity : -z - Real.log (1-z) ≤ y - Real.log (1+y)) : z ≤ cap y := by
  rcases le_or_gt 4 y with h|h
  · exact hz.le.trans ((le_div_iff₀ (by positivity : 0 < 4*(1+y))).mpr (by linarith))
  have v := gap_nonneg hy.le h
  unfold gap at v
  have c := sub_pos.mpr (cap_lt hy.le h)
  have p := sub_pos.mpr hz
  by_contra! bad
  have q := Real.log_le_sub_one_of_pos (div_pos p c)
  rw [Real.log_div p.ne' c.ne'] at q
  have pos : 0 < cap y := by unfold cap; positivity
  have g : (1-z)/(1-cap y) < 1+cap y-z := by
    apply (div_lt_iff₀ c).mpr
    nlinarith [mul_pos pos (sub_pos.mpr bad)]
  linarith

theorem compensation {a θ e r : ℝ} (hθ : θ ≤ r)
    (ha : a = min e ((e+r)/2)) : (e-a)^2 ≤ (a-θ)^2 := by
  rcases le_total e ((e+r)/2) with h | h
  · rw [ha,min_eq_left h,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · rw [ha,min_eq_right h]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _

theorem weighted {y z u : ℝ} (hy : 0 < y) (hz : 0 ≤ z) (hu : u ≤ 1)
    (small : u ≤ (1+1/y)/2) (h : z ≤ cap y) : u*z ≤ 5/8 := by
  rcases le_total y 1 with hi|hi
  · have t : cap y ≤ 5/8 :=
      (div_le_iff₀ (by positivity : 0 < 4*(1+y))).mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hu hz]
  · calc
      u*z ≤ ((1+1/y)/2)*cap y := mul_le_mul small h hz (by positivity)
      _ = 5/8 := by unfold cap; field_simp; ring

/-- Integral-to-curvature implication retaining the boundary square. -/
theorem curvature {s H J X Y Z p u a e θ I N H₁ H₂ T : ℝ}
    (hs : 0 < s) (hl : s*(3*H/8) ≤ X) (hr : Y ≤ s*(2*J)) (test : 16*J ≤ 3*H)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hT : 0 ≤ T)
    (h₁ : H₁ < 0) (h₂ : H₂ < 0) (hlp : -H₁+I+T-N = 0)
    (rel : I = u*(p-θ)) (square : (e-a)^2 ≤ (a-θ)^2)
    (hz : Z ≤ 3*H₂+p*u*I-I^2/2-u*a*N-u^2*((p-a)^2-(e-a)^2)/2-(X-Y)) :
    Z < 0 := by
  have ab : Y ≤ X := hr.trans ((mul_le_mul_of_nonneg_left
    (by linarith : 2*J ≤ 3*H/8) hs.le).trans hl)
  have ne : N = -H₁ + I + T := by linarith
  rw [ne,rel] at hz
  linarith only [hz, h₂, ab, mul_le_mul_of_nonneg_left square (sq_nonneg u),
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu ha) (show H₁-T ≤ 0 by linarith)]

end T4.VariableAbel
#print axioms T4.VariableAbel.gap_deriv
#print axioms T4.VariableAbel.gap_nonneg
#print axioms T4.VariableAbel.rational
#print axioms T4.VariableAbel.compensation
#print axioms T4.VariableAbel.weighted
#print axioms T4.VariableAbel.curvature
