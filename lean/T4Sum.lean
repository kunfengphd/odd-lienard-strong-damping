import T4RolleChain

noncomputable section
namespace T4.Multiplicity
open Set

variable {f : ℝ → ℝ} {a b c x : ℝ} {n k l : ℕ}

/-- Either a whole chain is to the right of c, or marks to its left
can be retained in a single chain. A mark at the cut goes to the left. -/
theorem Chain.split_left (v : Chain f b x n) (xc : x ≤ c) (right : Cap f c b l) :
    ∃ m, Chain f c x m ∧ n ≤ m + l := by
  induction v with
  | last hx r => exact ⟨_, .last xc r, by omega⟩
  | @next x y k n xy h tail ih =>
    by_cases yc : y ≤ c
    · obtain ⟨m,w,mh⟩ := ih yc
      exact ⟨_, .next xy h w, by omega⟩
    · have := right (by exact le_of_not_ge yc) tail
      exact ⟨_, .last xc h, by omega⟩

theorem join_cap (left : Cap f a c k) (right : Cap f c b l) : Cap f a b (k+l) := by
  intro x n ax v
  by_cases xc : x ≤ c
  · obtain ⟨m,w,mh⟩ := v.split_left xc right
    have := left ax w
    omega
  have := right (le_of_not_ge xc) v
  omega

/-- A strict uniform derivative error preserves a simple-root window. -/
theorem linear_window {g : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, |deriv f x - deriv g x| < |deriv g x|) :
    Cap f a b 1 := by
  apply lift_cap (k:=0) hc
  apply empty_cap
  intro y hy he
  have e := h y hy
  rw [he, zero_sub, abs_neg] at e
  exact (lt_irrefl _ e)

/-- A strict uniform second derivative error preserves a double-root window. -/
theorem double_window {g : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ContinuousOn (deriv f) (Icc a b))
    (h : ∀ x ∈ Icc a b,
      |deriv (deriv f) x - deriv (deriv g) x| < |deriv (deriv g) x|) :
    Cap f a b 2 := lift_cap hc (linear_window hd h)

/-- Data for a surviving component. A finite nonempty selection of zeros
can be put in a closed subinterval even when the component is half-open. -/
structure Piece (f : ℝ → ℝ) where
  a : ℝ
  b : ℝ
  budget : ℕ
  marks : ℕ
  cont : ContinuousOn f (Icc a b)
  cap : Cap (deriv f) a b budget
  evidence : marks = 0 ∨ ∃ x, a ≤ x ∧ Chain f b x marks

theorem Piece.bound (i : Piece f) : i.marks ≤ i.budget + 1 := by
  rcases i.evidence with h | ⟨x,hx,v⟩
  · omega
  · exact lift_cap i.cont i.cap hx v

theorem sum_bound (p : List (Piece f)) :
    (p.map Piece.marks).sum ≤ (p.map Piece.budget).sum + p.length := by
  induction p with
  | nil => simp
  | cons i t ih =>
    have := i.bound
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- If d empty neighbourhoods were removed, the component count adds
at most d+1 and the unused derivative budget has already lost d.
The hypotheses about site allocation are external analytic inputs. -/
theorem global_bound (p : List (Piece f)) (ell d n0 degree : ℕ)
    (pieces : p.length ≤ d+1)
    (sites : (p.map Piece.budget).sum + d + 1 ≤ ell + 2*n0)
    (cost : ell + 2*n0 ≤ degree)
    (eligible : n0+1 ≤ ell) :
    (p.map Piece.marks).sum ≤ ell + 2*n0 ∧
    (p.map Piece.marks).sum ≤ min degree (3*ell-2) := by
  have := sum_bound p
  constructor
  · omega
  · exact le_min (by omega) (by omega)

end T4.Multiplicity
#print axioms T4.Multiplicity.Chain.split_left
#print axioms T4.Multiplicity.join_cap
#print axioms T4.Multiplicity.linear_window
#print axioms T4.Multiplicity.double_window
#print axioms T4.Multiplicity.Piece.bound
#print axioms T4.Multiplicity.sum_bound
#print axioms T4.Multiplicity.global_bound

