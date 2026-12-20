import Mathlib.Tactic.LinearCombination
import T4Peak
import T4Implicit
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Set
namespace T4.Response
open T4.Implicit

/-! The moving comparison on a positive window.  Q is an extension of
the smooth inverse level, W = Q p(QF) on the window. -/
def residual (Q p : ℝ → ℝ) (q : ℝ) (t : ℝ) :=
  graph Q p t - graph (fun _ => q) p t

structure Test (Q p : ℝ → ℝ) (a b : ℝ) : Prop where
  pos : 0 ≤ a
  Qpos : ∀ t ∈ Ioo a b, 0 < Q t
  dQ : Differentiable ℝ Q
  dp : Differentiable ℝ p
  dQ' : Differentiable ℝ (deriv Q)
  dp' : Differentiable ℝ (deriv p)
  cont : Continuous (deriv (deriv Q))
  inc : ∀ z : ℝ, 0 ≤ z → 0 < p z + z * deriv p z
  cmp : ∀ t ∈ Ioo a b,
    deriv (graph Q p) t = (Q t)^2 * deriv p (Q t*t) →
    deriv (deriv (graph Q p)) t < (Q t)^3 * deriv (deriv p) (Q t*t)

variable {Q p : ℝ → ℝ} {a b q x y z : ℝ}

theorem Test.increasing (h : Test Q p a b) :
    StrictMonoOn (fun w => w * p w) (Ici (0 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_id.mul h.dp.continuous).continuousOn
  intro t ht
  have ht' : 0 ≤ t := interior_subset ht
  rw [((hasDerivAt_id t).mul (h.dp t).hasDerivAt).deriv,one_mul]
  exact h.inc t ht'

theorem Test.level (h : Test Q p a b) (hq : 0 ≤ q) (hx : x ∈ Ioo a b) :
    residual Q p q x = 0 ↔ Q x = q := by
  have hp := h.pos.trans_lt hx.1
  simp only [residual,graph,sub_eq_zero]
  constructor
  · intro he
    apply mul_right_cancel₀ hp.ne'
    apply h.increasing.injOn (show Q x * x ∈ Ici (0:ℝ) from
      mul_nonneg (h.Qpos x hx).le hp.le) (show q*x ∈ Ici (0:ℝ) from mul_nonneg hq hp.le)
    change Q x * x * p (Q x*x) = q * x * p (q*x)
    linear_combination x * he
  · intro he
    rw [he]

theorem Test.factor (h : Test Q p a b) (hx : Q x = q) :
    deriv (residual Q p q) x =
      (p (Q x*x) + Q x*x*deriv p (Q x*x)) * deriv Q x := by
  have d : Differentiable ℝ (graph Q p) := h.dQ.mul (h.dp.comp (h.dQ.mul differentiable_id))
  have dc : Differentiable ℝ (graph (fun _ => q) p) :=
    (differentiable_const q).mul (h.dp.comp ((differentiable_const q).mul differentiable_id))
  unfold residual
  rw [deriv_fun_sub (d x) (dc x),graph_deriv Q p x h.dQ h.dp,
      graph_deriv (fun _ => q) p x (differentiable_const q) h.dp,deriv_const',hx]
  ring

theorem Test.dcrit (h : Test Q p a b) (_hx : x ∈ Ioo a b) (hc : deriv Q x = 0) :
    deriv (graph Q p) x = Q x^2 * deriv p (Q x*x) := by
  rw [graph_deriv Q p x h.dQ h.dp, hc]
  ring

theorem Test.single (h : Test Q p a b) : Peak.Single Q a b := by
  refine ⟨h.dQ.continuous,h.dQ'.continuous,h.cont,?_⟩
  intro t ht e
  exact strict_bend Q p t h.dQ h.dp (h.dQ' t) (h.dp' (Q t*t)) e
    (h.inc _ (mul_nonneg (h.Qpos t ht).le (h.pos.trans ht.1.le))) (h.cmp t ht (h.dcrit ht e))

theorem Test.no_three (h : Test Q p a b) (hq : 0 ≤ q)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hz : z ∈ Ioo a b)
    (xy : x < y) (yz : y < z)
    (ex : residual Q p q x = 0) (ey : residual Q p q y = 0) (ez : residual Q p q z = 0) :
    False := by
  exact h.single.no_three hx hz xy yz
    (((h.level hq hx).mp ex).trans ((h.level hq hy).mp ey).symm)
    (((h.level hq hy).mp ey).trans ((h.level hq hz).mp ez).symm)

theorem Test.pair (h : Test Q p a b) (hq : 0 ≤ q)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (xy : x < y)
    (ex : residual Q p q x = 0) (ey : residual Q p q y = 0) :
    deriv (residual Q p q) x ≠ 0 ∧ deriv (residual Q p q) y ≠ 0 := by
  have fx := (h.level hq hx).mp ex
  have fy := (h.level hq hy).mp ey
  have pair := h.single.pair hx hy xy (fx.trans fy.symm)
  rw [h.factor fx, h.factor fy]
  exact ⟨mul_ne_zero (h.inc _ (mul_nonneg (h.Qpos x hx).le (h.pos.trans hx.1.le))).ne' pair.1,
         mul_ne_zero (h.inc _ (mul_nonneg (h.Qpos y hy).le (h.pos.trans hy.1.le))).ne' pair.2⟩


theorem Test.graph_smooth (h : Test Q p a b) (f : ℝ → ℝ)
    (df : Differentiable ℝ f) (df' : Differentiable ℝ (deriv f)) :
    Differentiable ℝ (deriv (graph f p)) := by
  rw [show deriv (graph f p) = _ from funext (fun t => graph_deriv f p t df h.dp)]
  exact (df'.mul (h.dp.comp (df.mul differentiable_id))).add
    (df.mul ((h.dp'.comp (df.mul differentiable_id)).mul ((df'.mul differentiable_id).add df)))

/-- Any repeated root of the actual difference has negative second derivative. -/
theorem Test.double (h : Test Q p a b) (hq : 0 ≤ q) (hx : x ∈ Ioo a b)
    (ex : residual Q p q x = 0) (e : deriv (residual Q p q) x = 0) :
    deriv (deriv (residual Q p q)) x < 0 := by
  have fx := (h.level hq hx).mp ex
  rw [h.factor fx] at e
  have ec := (mul_eq_zero.mp e).resolve_left
    (h.inc _ (mul_nonneg (h.Qpos x hx).le (h.pos.trans hx.1.le))).ne'
  have d : Differentiable ℝ (graph Q p) := h.dQ.mul (h.dp.comp (h.dQ.mul differentiable_id))
  have dc : Differentiable ℝ (graph (fun _ => q) p) :=
    (differentiable_const q).mul (h.dp.comp ((differentiable_const q).mul differentiable_id))
  have dc' : Differentiable ℝ (deriv (fun _ : ℝ => q)) := by
    rw [deriv_const']
    exact differentiable_const _
  have fun_id : deriv (residual Q p q) =
      fun t => deriv (graph Q p) t - deriv (graph (fun _ => q) p) t :=
    funext fun t => deriv_fun_sub (d t) (dc t)
  have bend := h.cmp x hx (h.dcrit hx ec)
  rw [fx] at bend
  have flat := stationary (fun _ => q) p x (differentiable_const q) h.dp
    (dc' x) (h.dp' (q*x)) (by simp)
  simp only [deriv_const', deriv_const, mul_zero, zero_add] at flat
  rw [fun_id,deriv_fun_sub (h.graph_smooth Q h.dQ h.dQ' x)
    (h.graph_smooth (fun _ => q) (differentiable_const q) dc' x),flat]
  exact sub_neg.mpr bend

end T4.Response
#print axioms T4.Response.Test.graph_smooth
#print axioms T4.Response.Test.double
#print axioms T4.Response.Test.increasing
#print axioms T4.Response.Test.level
#print axioms T4.Response.Test.factor
#print axioms T4.Response.Test.dcrit
#print axioms T4.Response.Test.single
#print axioms T4.Response.Test.no_three
#print axioms T4.Response.Test.pair