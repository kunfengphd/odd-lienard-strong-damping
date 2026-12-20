import T4Sum

noncomputable section
namespace T4.Multiplicity
open Set

/-- A partition of one closed interval. The indices are the sum of
local derivative capacities, the count of surviving intervals and
the count of excluded intervals. Boundary points are allowed. -/
inductive Partition (f : ℝ → ℝ) : ℝ → ℝ → ℕ → ℕ → ℕ → Prop where
  | regular {a b k} (ab : a ≤ b) (hc : ContinuousOn f (Icc a b))
        (h : Cap (deriv f) a b k) : Partition f a b k 1 0
  | gap {a b} (ab : a ≤ b) (h : ∀ x ∈ Icc a b, f x ≠ 0) :
        Partition f a b 0 0 1
  | glue {a c b k l p q d e}
        (left : Partition f a c k p d) (right : Partition f c b l q e) :
        Partition f a b (k+l) (p+q) (d+e)

variable {f : ℝ → ℝ} {a b : ℝ} {k p d ell n₀ degree : ℕ}

/-- The resulting bound holds for every ordered chain, without a
hypothesis assigning the marks of a chain to the partition. -/
theorem Partition.capacity (h : Partition f a b k p d) : Cap f a b (k+p) := by
  induction h with
  | regular _ hc v => exact lift_cap hc v
  | gap _ v => exact empty_cap v
  | @glue a c b k l p q d e _ _ v w =>
    rw [show k+l+(p+q) = k+p+(l+q) by omega]
    exact join_cap v w

theorem Partition.total (part : Partition f a b k p d)
    (components : p ≤ d+1) (places : k+d+1 ≤ ell+2*n₀)
    (cost : ell+2*n₀ ≤ degree) (eligible : n₀+1 ≤ ell) :
    Cap f a b (ell+2*n₀) ∧ Cap f a b (min degree (3*ell-2)) := by
  have h : Cap f a b (ell+2*n₀) := by
    intro x n hx chain
    have := part.capacity hx chain
    omega
  refine ⟨h, ?_⟩
  intro x n hx chain
  have := h hx chain
  exact le_min (by omega) (by omega)

end T4.Multiplicity
#print axioms T4.Multiplicity.Partition.capacity
#print axioms T4.Multiplicity.Partition.total
