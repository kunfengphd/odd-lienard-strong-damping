import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open MeasureTheory intervalIntegral Set
noncomputable section
namespace T4.Memory

theorem cubic {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (1-a)*(a+z)^2 ≤ 2/3*(1+z) := by
  by_cases h : a ≤ 1
  · have h1 : (1-a)*a^2 ≤ 1/6 := by
      nlinarith [mul_nonneg (sq_nonneg (a-2/3)) (show 0 ≤ a+1/3 by linarith)]
    have h2 : (1-a)*(2*a+1) ≤ 7/6 := by nlinarith [sq_nonneg (a-1/4)]
    have h3 := mul_le_mul_of_nonneg_right h2 hz
    have h4 := mul_nonneg (sub_nonneg.mpr h) (mul_nonneg hz (sub_nonneg.mpr hz'))
    linarith
  · have h1 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge h))
      (sq_nonneg (a+z))
    linarith

theorem support {w f b H : ℝ} (hw : 0 < w) (hf : 0 ≤ f) (hb : 0 < b)
    (hh : 0 ≤ H) (hz : w*f ≤ 1) :
    b*(w^2*H) ≤ w^3*H + (2/3*b^3)*(H*(1+w*f)/(1+b*f)^2) := by
  have h := cubic (div_nonneg hw.le hb.le) (mul_nonneg hw.le hf) hz
  have hd : 0 < 1+b*f := by positivity
  field_simp at h
  field_simp
  linarith [mul_le_mul_of_nonneg_right h hh]

def D (w f H : ℝ → ℝ) (b x : ℝ) := H x*(1+w x*f x)/(1+b*f x)^2

theorem primitive {w f H : ℝ → ℝ} {b x : ℝ} (hb : 0 < b) (hf : 0 ≤ f x)
    (hd : HasDerivAt f (H x*(1+w x*f x)) x) :
    HasDerivAt (fun t => f t / (1+b*f t)) (D w f H b x) x := by
  have hp : 0 < 1 + b*f x := by positivity
  have q := hd.div ((hd.const_mul b).const_add 1) hp.ne'
  unfold D
  convert q using 1 <;> first | rfl | ring

/-- An integral proof of the negative derivative test using a smooth
    rational majorant. Here f=Z/A, w=A/Y, H=1/(A Y). -/
theorem memory {w f H : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hw : ∀ x ∈ Icc 0 d, 0 < w x) (hf : ∀ x ∈ Icc 0 d, 0 ≤ f x)
    (hh : ∀ x ∈ Icc 0 d, 0 ≤ H x) (hz : ∀ x ∈ Icc 0 d, w x*f x ≤ 1)
    (hder : ∀ x ∈ Icc 0 d, HasDerivAt f (H x*(1+w x*f x)) x)
    (hi : IntervalIntegrable (fun x => w x^2*H x) volume 0 d)
    (hj : IntervalIntegrable (fun x => w x^3*H x) volume 0 d)
    (hk : ∀ b, 0 < b → IntervalIntegrable (D w f H b) volume 0 d)
    (hpos : 0 < ∫ x in (0:ℝ)..d, w x^2*H x) :
    2*(∫ x in (0:ℝ)..d, w x^2*H x)^2 - 6*(∫ x in (0:ℝ)..d, w x^3*H x) < 0 := by
  let b := 3/4*(∫ x in (0:ℝ)..d, w x^2*H x)
  have hb : 0 < b := by unfold b; positivity
  have hf0 := hf 0 (left_mem_Icc.mpr hd)
  have hfd := hf d (right_mem_Icc.mpr hd)
  have bound : (∫ x in (0:ℝ)..d, D w f H b x) ≤ 1/b := by
    have p : ∀ x ∈ uIcc (0:ℝ) d, HasDerivAt (fun t => f t/(1+b*f t)) (D w f H b x) x := by
      rw [uIcc_of_le hd]
      exact fun x hx => primitive hb (hf x hx) (hder x hx)
    rw [integral_eq_sub_of_hasDerivAt p (hk b hb)]
    have h1 : f d/(1+b*f d) ≤ 1/b := by
      rw [div_le_div_iff₀ (by positivity) hb]
      linarith
    exact (sub_le_self _ (by positivity)).trans h1
  have hp := integral_mono_on hd (hi.const_mul b) (hj.add ((hk b hb).const_mul (2/3*b^3)))
    (fun x hx => support (hw x hx) (hf x hx) hb (hh x hx) (hz x hx))
  rw [integral_add hj ((hk b hb).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hp
  have h2 := mul_le_mul_of_nonneg_left bound (show (0:ℝ) ≤ 2/3*b^3 by positivity)
  rw [show 2/3*b^3*(1/b) = 2/3*b^2 by field_simp] at h2
  unfold b at hp h2
  linarith [sq_pos_of_pos hpos]

end T4.Memory
#print axioms T4.Memory.cubic
#print axioms T4.Memory.support
#print axioms T4.Memory.primitive
#print axioms T4.Memory.memory
