import T4ZZReturn
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Filter Topology Set
namespace T4.Multiplicity

variable {E L w M α : ℝ → ℝ} {a b x : ℝ} {k n : ℕ}

/-- Composition with the simple zero of exp-1 preserves order.
At nonzeros the order on each side is zero. -/
theorem exp_order (h : AnalyticAt ℝ L x) :
    analyticOrderAt (fun y => Real.exp (L y)-1) x = analyticOrderAt L x := by
  by_cases z : L x = 0
  · have d : deriv Real.exp (L x) ≠ 0 := by
      rw [(Real.hasDerivAt_exp (L x)).deriv]
      exact (Real.exp_pos _).ne'
    have h₀ : AnalyticAt ℝ (fun y => Real.exp y - Real.exp (L x)) (L x) :=
      analyticAt_rexp.sub analyticAt_const
    have c := h₀.analyticOrderAt_comp h
    rw [analyticAt_rexp.analyticOrderAt_sub_eq_one_of_deriv_ne_zero d,one_mul] at c
    simpa only [Function.comp_def,z,Real.exp_zero,sub_zero] using c
  have hn : Real.exp (L x) - 1 ≠ 0 := by
    intro q
    have hh : Real.exp (L x) = Real.exp 0 := (sub_eq_zero.mp q).trans Real.exp_zero.symm
    exact z (Real.exp_injective hh)
  exact ((analyticOrderAt_eq_zero (f:=fun y : ℝ => Real.exp (L y)-1) (z₀:=x)).mpr (.inr hn)).trans
    (analyticOrderAt_eq_zero.mpr (.inr z)).symm

/-- Analytic form of E' = w (exp L - 1) on a regular section. -/
structure Slope (E L w : ℝ → ℝ) (a b : ℝ) : Prop where
  logAnalytic : ∀ x ∈ Icc a b, AnalyticAt ℝ L x
  weightAnalytic : ∀ x ∈ Icc a b, AnalyticAt ℝ w x
  nz : ∀ x ∈ Icc a b, w x ≠ 0
  identity : ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝 x, deriv E y = w y * (Real.exp (L y)-1)

theorem Slope.jet (h : Slope E L w a b) (hx : x ∈ Icc a b) :
    Van n (deriv E) x ↔ Van n L x := by
  have hl := h.logAnalytic x hx
  have hw := h.weightAnalytic x hx
  have he : AnalyticAt ℝ (fun y => Real.exp (L y)-1) x :=
    (analyticAt_rexp.comp hl).sub analyticAt_const
  have id : deriv E =ᶠ[𝓝 x] w * (fun y => Real.exp (L y)-1) := h.identity x hx
  rw [van_order ((hw.mul he).congr id.symm),van_order hl,
    analyticOrderAt_congr id,analyticOrderAt_mul hw he,
    analyticOrderAt_eq_zero.mpr (.inr (h.nz x hx)),zero_add,exp_order hl]

theorem Slope.chain (h : Slope E L w a b) (ax : a ≤ x)
    (v : Chain (deriv E) b x n) : Chain L b x n := by
  induction v with
  | last xb r => exact .last xb ((h.jet ⟨ax,xb⟩).mp r)
  | next xy r _ ih =>
    have t := ih (ax.trans xy.le)
    exact .next xy ((h.jet ⟨ax,xy.le.trans t.first.2.2⟩).mp r) t

theorem Slope.cap (h : Slope E L w a b) (bound : Cap L a b k) :
    Cap (deriv E) a b k := by
  intro x n ax r
  exact bound ax (h.chain ax r)

/-- Only the L-bounds need be supplied on surviving intervals.
The discarded intervals are certified zero-free for E. -/
inductive LocalBounds (E L w : ℝ → ℝ) : ℝ → ℝ → ℕ → ℕ → ℕ → Prop where
  | regular {a b : ℝ} {k : ℕ} (ab : a ≤ b) (hc : ContinuousOn E (Icc a b))
      (s : Slope E L w a b) (bound : Cap L a b k) : LocalBounds E L w a b k 1 0
  | gap {a b : ℝ} (ab : a ≤ b) (h : ∀ x ∈ Icc a b, E x ≠ 0) :
      LocalBounds E L w a b 0 0 1
  | glue {a c b : ℝ} {k l p q d e : ℕ} (left : LocalBounds E L w a c k p d)
      (right : LocalBounds E L w c b l q e) :
      LocalBounds E L w a b (k+l) (p+q) (d+e)

theorem LocalBounds.partition {p d : ℕ} (h : LocalBounds E L w a b k p d) :
    Partition E a b k p d := by
  induction h with
  | regular ab hc s v => exact .regular ab hc (s.cap v)
  | gap ab h => exact .gap ab h
  | glue _ _ l r => exact .glue l r

theorem count_from_log {p d ell n₀ degree : ℕ}
    (localBounds : LocalBounds E L w a b k p d) (h : Regular E M α a b)
    (components : p ≤ d+1) (places : k+d+1 ≤ ell+2*n₀)
    (cost : ell+2*n₀ ≤ degree) (eligible : n₀+1 ≤ ell)
    (r : Returns M α b x n) (ax : a ≤ x) :
    n ≤ ell+2*n₀ ∧ n ≤ min degree (3*ell-2) :=
  return_count localBounds.partition h components places cost eligible r ax

end T4.Multiplicity
#print axioms T4.Multiplicity.exp_order
#print axioms T4.Multiplicity.Slope.jet
#print axioms T4.Multiplicity.Slope.chain
#print axioms T4.Multiplicity.Slope.cap
#print axioms T4.Multiplicity.LocalBounds.partition
#print axioms T4.Multiplicity.count_from_log
