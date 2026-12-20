import T4ZPartition
import Mathlib.Analysis.Analytic.Order

noncomputable section
open Filter Topology Set
namespace T4.Multiplicity

variable {f g E u M α : ℝ → ℝ} {x t : ℝ} {n : ℕ}

theorem van_jet (f : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    Van n f x ↔ ∀ i < n, iteratedDeriv i f x = 0 := by
  induction n generalizing f with
  | zero => simp [Van]
  | succ n ih =>
    rw [Van, ih]
    constructor
    · rintro ⟨z,h⟩ (_|i) hi
      · simpa using z
      · rw [iteratedDeriv_succ']
        exact h i (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), ?_⟩
      intro i hi
      simpa only [iteratedDeriv_succ'] using h (i+1) (by omega)

theorem van_order (hf : AnalyticAt ℝ f x) :
    Van n f x ↔ (n : ℕ∞) ≤ analyticOrderAt f x := by
  rw [van_jet, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]

/-- Multiplication by an analytic unit and an analytic regular change
of section preserve the order, including an infinite order. -/
theorem chart_order (h : E =ᶠ[𝓝 t] u * (f ∘ α))
    (hu : AnalyticAt ℝ u t) (h₀ : u t ≠ 0)
    (hf : AnalyticAt ℝ f (α t)) (ha : AnalyticAt ℝ α t) (hd : deriv α t ≠ 0) :
    analyticOrderAt E t = analyticOrderAt f (α t) := by
  rw [analyticOrderAt_congr h, analyticOrderAt_mul hu (hf.comp ha),
    analyticOrderAt_eq_zero.mpr (.inr h₀), zero_add,
    analyticOrderAt_comp_of_deriv_ne_zero ha hd]

/-- At a fixed point of M with positive derivative, the first
nonvanishing coefficient of M²-id is that of M-id times 1+(M')^n.
The result includes the identity germ. -/
theorem square_order (hm : AnalyticAt ℝ M x) (fix : M x = x)
    (pos : 0 < deriv M x) :
    analyticOrderAt (fun y => M (M y) - y) x =
      analyticOrderAt (fun y => M y - y) x := by
  have hm' : AnalyticAt ℝ M (M x) := by rw [fix]; exact hm
  have sq : AnalyticAt ℝ (fun y => M (M y) - y) x :=
    (hm'.comp hm).sub analyticAt_id
  have one : AnalyticAt ℝ (fun y => M y - y) x := hm.sub analyticAt_id
  have cont : Tendsto M (𝓝 x) (𝓝 x) := by
    simpa only [fix] using hm.continuousAt.tendsto
  by_cases inf : analyticOrderAt (fun y => M y - y) x = ⊤
  · rw [inf, analyticOrderAt_eq_top]
    filter_upwards [analyticOrderAt_eq_top.mp inf] with y hy
    change M y - y = 0 at hy
    rw [sub_eq_zero.mp hy]
    exact hy
  have lin : AnalyticAt ℝ (fun y => M y - M x) x := hm.sub analyticAt_const
  have deg : analyticOrderAt (fun y => M y - M x) x = ((1:ℕ):ℕ∞) := by
    simpa using hm.analyticOrderAt_sub_eq_one_of_deriv_ne_zero pos.ne'
  obtain ⟨v,hv,_,hvE⟩ := lin.analyticOrderAt_eq_natCast.mp deg
  simp only [smul_eq_mul, pow_one] at hvE
  have vpos : 0 < v x := by
    have d₁ := (hm.differentiableAt.hasDerivAt.sub_const (M x))
    have d₂ := ((hasDerivAt_id' x).sub_const x).mul hv.differentiableAt.hasDerivAt
    have eq := d₁.unique (d₂.congr_of_eventuallyEq hvE)
    rw [eq] at pos
    simpa using pos
  obtain ⟨g,hg,hg₀,hgE⟩ := one.analyticOrderAt_ne_top.mp inf
  let n := analyticOrderNatAt (fun y => M y - y) x
  rw [← Nat.cast_analyticOrderNatAt inf]
  apply sq.analyticOrderAt_eq_natCast.mpr
  have hg' : AnalyticAt ℝ g (M x) := by rw [fix]; exact hg
  refine ⟨fun y => g y + (v y)^n * g (M y),
    hg.add ((hv.pow n).mul (hg'.comp hm)), ?_, ?_⟩
  · change g x + v x ^ n * g (M x) ≠ 0
    rw [fix, ← one_add_mul]
    exact mul_ne_zero (by positivity) hg₀
  filter_upwards [hgE,cont.eventually hgE,hvE] with y e₁ e₂ e₃
  change M y - y = (y-x)^n * g y at e₁
  change M (M y) - M y = (M y-x)^n * g (M y) at e₂
  change M y - M x = (y-x)*v y at e₃
  rw [fix] at e₃
  change M (M y) - y = (y-x)^n * (g y + v y^n*g (M y))
  rw [e₃, mul_pow] at e₂
  rw [mul_add, ← mul_assoc, ← e₁, ← e₂]
  ring


/-- The energy displacement has the same analytic order as the
full return displacement at a regular fixed shot. -/
theorem return_order (hm : AnalyticAt ℝ M (α t)) (ha : AnalyticAt ℝ α t)
    (fix : M (α t) = α t) (pos : 0 < deriv M (α t))
    (atpos : 0 < α t) (reg : deriv α t ≠ 0)
    (energy : ∀ᶠ y in 𝓝 t, E y = ((α y)^2-(M (α y))^2)/2) :
    AnalyticAt ℝ E t ∧ analyticOrderAt E t =
      analyticOrderAt (fun y => M (M y)-y) (α t) := by
  let w := fun y => (-(1/2:ℝ)) * (α y + M (α y))
  let d := fun y => M y-y
  have wh : AnalyticAt ℝ w t := analyticAt_const.mul (ha.add (hm.comp ha))
  have dh : AnalyticAt ℝ d (α t) := hm.sub analyticAt_id
  have w₀ : w t ≠ 0 := by
    unfold w
    rw [fix]
    linarith
  have h : E =ᶠ[𝓝 t] w * (d ∘ α) := by
    filter_upwards [energy] with y hy
    change E y = (-(1/2:ℝ)) * (α y + M (α y)) * (M (α y) - α y)
    rw [hy]
    ring
  rw [square_order hm fix pos]
  exact ⟨(wh.mul (dh.comp ha)).congr h.symm,chart_order h wh w₀ dh ha reg⟩

/-- A mark on the section has a positive integer weight at most
the analytic order of the displacement of the full return. -/
structure Shot (M α : ℝ → ℝ) (t : ℝ) (k : ℕ) : Prop where
  fixed : M (α t) = α t
  weight : ((k+1:ℕ):ℕ∞) ≤ analyticOrderAt (fun y => M (M y)-y) (α t)

inductive Returns (M α : ℝ → ℝ) (b : ℝ) : ℝ → ℕ → Prop where
  | last {x k} (xb : x ≤ b) (v : Shot M α x k) : Returns M α b x (k+1)
  | next {x y k n} (xy : x < y) (v : Shot M α x k)
        (tail : Returns M α b y n) : Returns M α b x (k+1+n)

variable {a b : ℝ}
structure Regular (E M α : ℝ → ℝ) (a b : ℝ) : Prop where
  hm : ∀ t ∈ Icc a b, AnalyticAt ℝ M (α t)
  ha : ∀ t ∈ Icc a b, AnalyticAt ℝ α t
  pos : ∀ t ∈ Icc a b, 0 < deriv M (α t)
  atpos : ∀ t ∈ Icc a b, 0 < α t
  reg : ∀ t ∈ Icc a b, deriv α t ≠ 0
  energy : ∀ t ∈ Icc a b, ∀ᶠ y in 𝓝 t, E y = ((α y)^2-(M (α y))^2)/2

theorem Regular.mark (h : Regular E M α a b) (xt : x ∈ Icc a b)
    {k : ℕ} (sh : Shot M α x k) : Van (k+1) E x := by
  obtain ⟨an,eq⟩ := return_order (h.hm x xt) (h.ha x xt) sh.fixed
    (h.pos x xt) (h.atpos x xt) (h.reg x xt) (h.energy x xt)
  rw [van_order an,eq]
  exact sh.weight

theorem Returns.chain (r : Returns M α b x n) (h : Regular E M α a b)
    (ax : a ≤ x) : Chain E b x n := by
  induction r with
  | last xb v => exact .last xb (h.mark ⟨ax,xb⟩ v)
  | next xy v _ ih =>
    have w := ih (ax.trans xy.le)
    exact .next xy (h.mark ⟨ax,xy.le.trans w.first.2.2⟩ v) w

theorem return_count {k p d ell n₀ degree : ℕ}
    (part : Partition E a b k p d) (h : Regular E M α a b)
    (components : p ≤ d+1) (places : k+d+1 ≤ ell+2*n₀)
    (cost : ell+2*n₀ ≤ degree) (eligible : n₀+1 ≤ ell)
    (r : Returns M α b x n) (ax : a ≤ x) :
    n ≤ ell+2*n₀ ∧ n ≤ min degree (3*ell-2) := by
  obtain ⟨h₁,h₂⟩ := part.total components places cost eligible
  exact ⟨h₁ ax (r.chain h ax), h₂ ax (r.chain h ax)⟩


end T4.Multiplicity
#print axioms T4.Multiplicity.van_jet
#print axioms T4.Multiplicity.van_order
#print axioms T4.Multiplicity.chart_order
#print axioms T4.Multiplicity.square_order

#print axioms T4.Multiplicity.return_order
#print axioms T4.Multiplicity.Regular.mark
#print axioms T4.Multiplicity.Returns.chain
#print axioms T4.Multiplicity.return_count
