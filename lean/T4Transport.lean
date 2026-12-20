import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace T4.Transport
open Set

/-- Propagate the scalar loss equation from any positive cut.
    D is the loss on the decreasing-speed arc, J its variation product.
    The proof differentiates the normalized difference. -/
theorem propagate {D J B v : ℝ → ℝ} {s t f U : ℝ}
    (st : s ≤ t) (hf : 0 ≤ f)
    (pos : ∀ x ∈ Icc s t, 0 < J x)
    (bp : ∀ x ∈ Icc s t, 0 < B x)
    (speed : ∀ x ∈ Icc s t, (v x)^2 ≤ U^2)
    (dD : ∀ x ∈ Icc s t, HasDerivAt D ((f*(v x)^2-D x)/B x) x)
    (dJ : ∀ x ∈ Icc s t, HasDerivAt J (-(J x/B x)) x) :
    D t ≤ D s*(J t/J s) + f*U^2*(1-J t/J s) := by
  let G := fun x => (D x - f*U^2)/J x
  have dG : ∀ x ∈ Icc s t, HasDerivAt G (f*((v x)^2-U^2)/(B x*J x)) x := by
    intro x hx
    have hj := (pos x hx).ne'
    have hb := (bp x hx).ne'
    have hh := ((dD x hx).sub_const (f*U^2)).div (dJ x hx) hj
    rw [show f*((v x)^2-U^2)/(B x*J x) =
          (((f*(v x)^2-D x)/B x)*J x - (D x-f*U^2)*(-(J x/B x)))/(J x)^2 by
          field_simp
          ring]
    exact hh
  have hg : AntitoneOn G (Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s t)
    · intro x hx
      exact (dG x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (dG x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have h : x ∈ Icc s t := interior_subset hx
      rw [(dG x h).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hf (sub_nonpos.mpr (speed x h)))
        (mul_pos (bp x h) (pos x h)).le
  have a := hg (left_mem_Icc.mpr st) (right_mem_Icc.mpr st) st
  have hs := pos s (left_mem_Icc.mpr st)
  have ht := pos t (right_mem_Icc.mpr st)
  unfold G at a
  field_simp at a ⊢
  linarith

/-- The rising and decreasing terms cancel before bounding R-P. -/
theorem cancellation {X J s f P R : ℝ} (hs : 0 ≤ s)
    (hf : 0 < f) (big : X ≤ f+s) (jp : 0 ≤ J) (lo : J ≤ X)
    (prob : 1/(f+s) ≤ P) :
    J*(f*R-1)-(s-X+f*X*P) ≤ f*J*(R-P) := by
  have a := (div_le_iff₀ (add_pos_of_pos_of_nonneg hf hs)).mp prob
  have b : 1-f*P ≤ s/(f+s) := by
    apply (le_div_iff₀ (add_pos_of_pos_of_nonneg hf hs)).mpr
    linarith [mul_le_mul_of_nonneg_left a hf.le]
  have c := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr lo)
  have d := mul_le_mul_of_nonneg_right (show X-J ≤ f+s by linarith)
    (div_nonneg hs (add_pos_of_pos_of_nonneg hf hs).le)
  rw [mul_div_cancel₀ _ (add_pos_of_pos_of_nonneg hf hs).ne'] at d
  linarith

end T4.Transport
#print axioms T4.Transport.propagate
#print axioms T4.Transport.cancellation
