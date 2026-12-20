import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace T4.Implicit

def graph (Q p : ℝ → ℝ) (t : ℝ) := Q t * p (Q t * t)

theorem graph_deriv (Q p : ℝ → ℝ) (t : ℝ)
    (hQ : Differentiable ℝ Q) (hp : Differentiable ℝ p) :
    deriv (graph Q p) t =
    deriv Q t * p (Q t * t) + Q t * (deriv p (Q t * t) * (deriv Q t * t + Q t)) := by
  have dq := (hQ t).hasDerivAt
  have h := dq.mul (((hp (Q t*t)).hasDerivAt).comp t (h := fun y => Q y*y) (dq.mul (hasDerivAt_id' t)))
  unfold graph
  rw [mul_one] at h
  exact h.deriv

/-- Ordinary second derivative of the composite at a stationary level.
    No identity for its second derivative is taken as a hypothesis. -/
theorem stationary (Q p : ℝ → ℝ) (t : ℝ)
    (hQ : Differentiable ℝ Q) (hp : Differentiable ℝ p)
    (hQ' : DifferentiableAt ℝ (deriv Q) t)
    (hp' : DifferentiableAt ℝ (deriv p) (Q t*t))
    (s : deriv Q t = 0) :
    deriv (deriv (graph Q p)) t =
    (p (Q t*t) + Q t*t*deriv p (Q t*t))*deriv (deriv Q) t +
       Q t^3*deriv (deriv p) (Q t*t) := by
  have dq := (hQ t).hasDerivAt
  have dx := hasDerivAt_id' t
  have df := dq.mul dx
  have dQ := hQ'.hasDerivAt
  have dP := (hp (Q t*t)).hasDerivAt.comp t (h := fun y => Q y*y) df
  have dP' := hp'.hasDerivAt.comp t (h := fun y => Q y*y) df
  have h := (dQ.mul dP).add (dq.mul (dP'.mul ((dQ.mul dx).add dq)))
  rw [show deriv (graph Q p) = _ from funext (fun y => graph_deriv Q p y hQ hp)]
  refine Eq.trans h.deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, s]
  ring

theorem strict_bend (Q p : ℝ → ℝ) (t : ℝ)
    (hQ : Differentiable ℝ Q) (hp : Differentiable ℝ p)
    (hQ' : DifferentiableAt ℝ (deriv Q) t)
    (hp' : DifferentiableAt ℝ (deriv p) (Q t*t))
    (s : deriv Q t = 0)
    (inc : 0 < p (Q t*t) + Q t*t*deriv p (Q t*t))
    (cmp : deriv (deriv (graph Q p)) t < Q t^3*deriv (deriv p) (Q t*t)) :
    deriv (deriv Q) t < 0 := by
  rw [stationary Q p t hQ hp hQ' hp' s] at cmp
  by_contra! h
  linarith [mul_nonneg inc.le h]

end T4.Implicit
#print axioms T4.Implicit.graph_deriv
#print axioms T4.Implicit.stationary
#print axioms T4.Implicit.strict_bend
