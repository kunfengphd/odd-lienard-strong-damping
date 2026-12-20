import T4ZZSlope
import Mathlib.Algebra.Polynomial.Roots

noncomputable section
open Set Polynomial
namespace T4.Multiplicity

/-- The available places are the sign intervals following the first two.
A deleted site need use only one place, even if two are available.
The indices count places, budget for L, deletions and exceptional heights. -/
inductive Sites : ℕ → ℕ → ℕ → ℕ → Prop where
  | nil : Sites 0 0 0 0
  | unused {r k d h} : Sites r k d h → Sites (r+1) k d h
  | simple {r k d h} : Sites r k d h → Sites (r+1) (k+1) d h
  | turn {r k d h} : Sites r k d h → Sites (r+2) (k+2) d h
  | exceptional {r k d h} : Sites r k d h → Sites (r+1) (k+3) d (h+1)
  | deleted {r k d h} : Sites r k d h → Sites (r+1) k (d+1) h

theorem Sites.budget {r k d h : ℕ} (s : Sites r k d h) :
    k+d ≤ r+2*h ∧ h ≤ r := by
  induction s <;> omega

/-- The roots used by the order count are concrete, disjoint finite
sets. Other roots, including complex roots, need not be listed. -/
theorem degree_cost (P : Polynomial ℝ) (S H : Finset ℝ) (dis : Disjoint S H)
    (sign : ∀ x ∈ S, 1 ≤ rootMultiplicity x P)
    (even : ∀ x ∈ H, 2 ≤ rootMultiplicity x P) :
    S.card + 2*H.card ≤ P.natDegree := by
  classical
  have sub : S.val + H.val + H.val ≤ P.roots := by
    apply Multiset.le_iff_count.mpr
    intro x
    rw [Multiset.count_add,Multiset.count_add,Polynomial.count_roots]
    have a := Multiset.nodup_iff_count_le_one.mp S.nodup x
    have b := Multiset.nodup_iff_count_le_one.mp H.nodup x
    by_cases xs : x ∈ S
    · have xh : x ∉ H := Finset.disjoint_left.mp dis xs
      have hz : H.val.count x = 0 := Multiset.count_eq_zero.mpr xh
      have := sign x xs
      omega
    have sz : S.val.count x = 0 := Multiset.count_eq_zero.mpr xs
    by_cases xh : x ∈ H
    · have := even x xh
      omega
    have hz : H.val.count x = 0 := Multiset.count_eq_zero.mpr xh
    omega
  have h := (Multiset.card_le_card sub).trans (Polynomial.card_roots' P)
  rw [Multiset.card_add,Multiset.card_add] at h
  change S.card + H.card + H.card ≤ P.natDegree at h
  omega

variable {E L w M α : ℝ → ℝ}

/-- Alternating surviving intervals and deleted closed intervals.
The common endpoints lie in the zero-free part. -/
inductive Regions (E L w : ℝ → ℝ) : ℝ → ℝ → ℕ → ℕ → Prop where
  | first {a b k} (v : LocalBounds E L w a b k 1 0) : Regions E L w a b k 0
  | more {a c e b k j d} (p : Regions E L w a c k d) (ce : c ≤ e)
     (gap : ∀ y ∈ Icc c e, E y ≠ 0) (v : LocalBounds E L w e b j 1 0) :
     Regions E L w a b (k+j) (d+1)

variable {a b x : ℝ} {k d n : ℕ}

theorem Regions.bounds (h : Regions E L w a b k d) :
    LocalBounds E L w a b k (d+1) d := by
  induction h with
  | first v => exact v
  | more _ ce gap v ih =>
    have q := LocalBounds.glue (LocalBounds.glue ih (.gap ce gap)) v
    exact q

/-- Conditional global count. In particular there is no degree inequality,
no total local budget inequality and no component-count hypothesis in
the input. The analytic assignment of local bounds to disjoint sites and
the identification of the roots are still required. -/
theorem count_from_sites (P : Polynomial ℝ) (S H : Finset ℝ)
    (positive : 0 < S.card) (dis : Disjoint S H)
    (sign : ∀ y ∈ S, 1 ≤ rootMultiplicity y P)
    (even : ∀ y ∈ H, 2 ≤ rootMultiplicity y P)
    (sites : Sites (S.card-1) k d H.card)
    (regions : Regions E L w a b k d)
    (regular : Regular E M α a b)
    (r : Returns M α b x n) (ax : a ≤ x) :
    n ≤ S.card+2*H.card ∧ n ≤ min P.natDegree (3*S.card-2) := by
  have h := sites.budget
  exact count_from_log regions.bounds regular (le_refl _) (by omega)
    (degree_cost P S H dis sign even) (by omega) r ax

end T4.Multiplicity
#print axioms T4.Multiplicity.Sites.budget
#print axioms T4.Multiplicity.degree_cost
#print axioms T4.Multiplicity.Regions.bounds
#print axioms T4.Multiplicity.count_from_sites
