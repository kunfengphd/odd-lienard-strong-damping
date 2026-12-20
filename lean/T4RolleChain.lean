import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.Linarith

noncomputable section
namespace T4.Multiplicity

/-- Vanishing of the first k entries of the derivative jet.
For an analytic function this is the lower-bound test for order k. -/
def Van : ℕ → (ℝ → ℝ) → ℝ → Prop
  | 0, _, _ => True
  | k+1, f, x => f x = 0 ∧ Van k (deriv f) x

/-- An increasing finite chain of marked zeros. At each point the count
is the length of a vanishing jet, possibly less than the full order. -/
inductive Chain (f : ℝ → ℝ) (b : ℝ) : ℝ → ℕ → Prop where
 | last {x k} (hx : x ≤ b) (v : Van (k+1) f x) : Chain f b x (k+1)
 | next {x y k n} (lt : x < y) (v : Van (k+1) f x)
    (tail : Chain f b y n) : Chain f b x (k+1+n)

variable {f : ℝ → ℝ} {a b x y : ℝ} {n k : ℕ}

theorem Chain.first (h : Chain f b x n) : f x = 0 ∧ 0 < n ∧ x ≤ b := by
  induction h with
  | last hx v => exact ⟨(show _ ∧ _ from v).1, by omega, hx⟩
  | next lt v _ ih => exact ⟨(show _ ∧ _ from v).1, by omega, lt.le.trans ih.2.2⟩

/-- Rolle's theorem with repetitions, including the loss of exactly one
mark when a chain consists of only one distinct point. -/
theorem Chain.rolle (h : Chain f b x n) (hc : ContinuousOn f (Set.Icc a b))
    (ha : a ≤ x) (hn : 2 ≤ n) :
    ∃ u, x ≤ u ∧ Chain (deriv f) b u (n-1) := by
  induction h with
  | @last x k hx v =>
    cases k with
    | zero => omega
    | succ j =>
      change _ ∧ Van (j+1) (deriv f) x at v
      exact ⟨x, le_rfl, .last hx v.2⟩
  | @next x y k n lt v tail ih =>
    change f x = 0 ∧ Van k (deriv f) x at v
    obtain ⟨fy, np, yb⟩ := tail.first
    obtain ⟨c, cc, dc⟩ := exists_deriv_eq_zero lt
      (hc.mono (Set.Icc_subset_Icc ha yb)) (v.1.trans fy.symm)
    have vc : Van 1 (deriv f) c := ⟨dc, trivial⟩
    have dc' : Chain (deriv f) b c n := by
      by_cases e : n = 1
      · subst n
        exact .last (cc.2.le.trans yb) vc
      obtain ⟨u, yu, du⟩ := ih (ha.trans lt.le) (by omega)
      have r : Chain (deriv f) b c (0+1+(n-1)) :=
        .next (cc.2.trans_le yu) vc du
      rwa [show 0+1+(n-1)=n by omega] at r
    cases k with
    | zero =>
      rw [show 0+1+n-1=n by omega]
      exact ⟨c, cc.1.le, dc'⟩
    | succ j =>
      rw [show j+1+1+n-1=j+1+n by omega]
      exact ⟨x, le_rfl, .next cc.1 v.2 dc'⟩

def Cap (f : ℝ → ℝ) (a b : ℝ) (M : ℕ) :=
  ∀ ⦃x n⦄, a ≤ x → Chain f b x n → n ≤ M

theorem lift_cap (hc : ContinuousOn f (Set.Icc a b))
    (h : Cap (deriv f) a b k) : Cap f a b (k+1) := by
  intro x n hx c
  by_cases hn : 2 ≤ n
  · obtain ⟨u,hu,v⟩ := c.rolle hc hx hn
    have := h (hx.trans hu) v
    omega
  · omega

theorem empty_cap (h : ∀ t ∈ Set.Icc a b, f t ≠ 0) : Cap f a b 0 := by
  intro x n hx c
  exact (h x ⟨hx,c.first.2.2⟩ c.first.1).elim

/-- A single C² window, valid also under a perturbation that preserves
the non-vanishing of the second derivative throughout the window. -/
theorem bend (h : ContinuousOn f (Set.Icc a b))
    (d : ContinuousOn (deriv f) (Set.Icc a b))
    (dd : ∀ t ∈ Set.Icc a b, deriv (deriv f) t ≠ 0) : Cap f a b 2 :=
  lift_cap h (lift_cap d (empty_cap dd))

theorem transfer (h : ContinuousOn f (Set.Icc a b))
    (d : Cap (deriv f) a b 2) : Cap f a b 3 := lift_cap h d

end T4.Multiplicity
#print axioms T4.Multiplicity.Chain.first
#print axioms T4.Multiplicity.Chain.rolle
#print axioms T4.Multiplicity.lift_cap
#print axioms T4.Multiplicity.empty_cap
#print axioms T4.Multiplicity.bend
#print axioms T4.Multiplicity.transfer

