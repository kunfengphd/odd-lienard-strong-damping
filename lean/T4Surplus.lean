import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Set MeasureTheory intervalIntegral
namespace T4.Surplus

def D (x : ℝ) := 1+x+x^3/3+x^5/27
def G (x : ℝ) := x+x^2/2+x^4/12+x^6/162

theorem pos {x : ℝ} (h : 0 ≤ x) : 0 < D x := by
  unfold D
  linarith [pow_nonneg h 3,pow_nonneg h 5]

theorem deriv (x : ℝ) : HasDerivAt G (D x) x := by
  have k := hasDerivAt_id' x
  unfold G D
  have h := ((k.add ((k.pow 2).div_const 2)).add ((k.pow 4).div_const 12)).add
    ((k.pow 6).div_const 162)
  convert h using 1 <;> first | rfl | (simp; ring)

theorem cont : Continuous D := by
  unfold D
  exact ((continuous_const.add continuous_id).add
    ((continuous_id.pow 3).div_const 3)).add ((continuous_id.pow 5).div_const 27)

def B (a b : ℝ) := ∫ x in a..b, (D x)⁻¹

theorem good {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    IntervalIntegrable (fun x => (D x)⁻¹) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply cont.continuousOn.inv₀
  intro x hx
  rw [uIcc_of_le hb] at hx
  exact (pos (ha.trans hx.1)).ne'

theorem support (a b v : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) :
    2*v*(b-a)-v^2*(G b-G a) ≤ B a b := by
  have hi : IntervalIntegrable (fun x => v^2 * D x) volume a b :=
    (continuous_const.mul cont).intervalIntegrable a b
  have hj : IntervalIntegrable (fun _ : ℝ => 2*v) volume a b := intervalIntegrable_const
  have hp : ∀ x ∈ Icc a b, 2*v-v^2*D x ≤ (D x)⁻¹ := by
    intro x hx
    have hh := pos (ha.trans hx.1)
    rw [← one_div,le_div_iff₀ hh]
    nlinarith [sq_nonneg (v * D x - 1)]
  have h := integral_mono_on hb (hj.sub hi) (good ha hb) hp
  rw [integral_sub hj hi,intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    integral_eq_sub_of_hasDerivAt (f:=G) (f':=D) (fun x _ => deriv x)
      (cont.intervalIntegrable a b),smul_eq_mul] at h
  unfold B
  linarith

theorem join {a b c : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c) :
    B a b + B b c = B a c :=
  integral_add_adjacent_intervals (good ha hb) (good (ha.trans hb) hc)

/-- A certified real integral, used to exclude a nonpositive incoming
    offset on the left of a quadratic contact. -/
theorem surplus : 1 < B 0 4 := by
  have h0 := support 0 (1/2) (4/5) (by norm_num) (by norm_num)
  have h1 := support (1/2) 1 (13/25) (by norm_num) (by norm_num)
  have h2 := support 1 (3/2) (1/3) (by norm_num) (by norm_num)
  have h3 := support (3/2) 2 (19/100) (by norm_num) (by norm_num)
  have h4 := support 2 3 (3/40) (by norm_num) (by norm_num)
  have h5 := support 3 4 (1/40) (by norm_num) (by norm_num)
  norm_num [G] at h0 h1 h2 h3 h4 h5
  rw [← join (a:=0) (b:=3) (by norm_num) (by norm_num) (by norm_num),
      ← join (a:=0) (b:=2) (by norm_num) (by norm_num) (by norm_num),
      ← join (a:=0) (b:=3/2) (by norm_num) (by norm_num) (by norm_num),
      ← join (a:=0) (b:=1) (by norm_num) (by norm_num) (by norm_num),
      ← join (a:=0) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)]
  linarith

end T4.Surplus
#print axioms T4.Surplus.deriv
#print axioms T4.Surplus.support
#print axioms T4.Surplus.surplus
