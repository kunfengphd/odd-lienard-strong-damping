import T4ZZTotal

noncomputable section
open Set Polynomial
namespace T4.Multiplicity

variable {E L w M α : ℝ → ℝ} {D : Set ℝ}
variable {a b s x : ℝ} {n k d : ℕ}

/-- The domain need not be invariant. Only the two points in
the proposed two-cycle must both be on the monotone section. -/
theorem no_two_cycle (mono : StrictMonoOn M D) (u : s ∈ D) (v : M s ∈ D)
    (h : M (M s) = s) : M s = s := by
  rcases lt_trichotomy (M s) s with lt | eq | gt
  · have t := mono v u lt
    rw [h] at t
    exact (lt_asymm lt t).elim
  · exact eq
  · have t := mono u v gt
    rw [h] at t
    exact (lt_asymm gt t).elim

/-- Input on the full return section. Membership of both points is
local to a returning shot; the section need not map into itself. -/
structure FullShot (M α : ℝ → ℝ) (D : Set ℝ) (t : ℝ) (k : ℕ) : Prop where
  first : α t ∈ D
  second : M (α t) ∈ D
  periodic : M (M (α t)) = α t
  weight : ((k+1:ℕ):ℕ∞) ≤ analyticOrderAt (fun y => M (M y)-y) (α t)

inductive FullReturns (M α : ℝ → ℝ) (D : Set ℝ) (b : ℝ) : ℝ → ℕ → Prop where
  | last {x : ℝ} {k : ℕ} (xb : x ≤ b) (v : FullShot M α D x k) :
        FullReturns M α D b x (k+1)
  | next {x y : ℝ} {k n : ℕ} (xy : x < y) (v : FullShot M α D x k)
        (tail : FullReturns M α D b y n) : FullReturns M α D b x (k+1+n)

theorem FullShot.reduce (h : FullShot M α D x k) (mono : StrictMonoOn M D) :
    Shot M α x k :=
  ⟨no_two_cycle mono h.first h.second h.periodic,h.weight⟩

theorem FullReturns.reduce (h : FullReturns M α D b x n) (mono : StrictMonoOn M D) :
    Returns M α b x n := by
  induction h with
  | last xb v => exact .last xb (v.reduce mono)
  | next xy v _ ih => exact .next xy (v.reduce mono) ih

theorem full_count (P : Polynomial ℝ) (S H : Finset ℝ)
    (positive : 0 < S.card) (dis : Disjoint S H)
    (sign : ∀ y ∈ S, 1 ≤ rootMultiplicity y P)
    (even : ∀ y ∈ H, 2 ≤ rootMultiplicity y P)
    (sites : Sites (S.card-1) k d H.card)
    (regions : Regions E L w a b k d)
    (regular : Regular E M α a b) (mono : StrictMonoOn M D)
    (r : FullReturns M α D b x n) (ax : a ≤ x) :
    n ≤ S.card+2*H.card ∧ n ≤ min P.natDegree (3*S.card-2) :=
  count_from_sites P S H positive dis sign even sites regions regular (r.reduce mono) ax

end T4.Multiplicity
#print axioms T4.Multiplicity.no_two_cycle
#print axioms T4.Multiplicity.FullShot.reduce
#print axioms T4.Multiplicity.FullReturns.reduce
#print axioms T4.Multiplicity.full_count
