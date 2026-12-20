import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace T4

/-- Endpoint consequence of the squared excess estimate. -/
theorem excess {s c X : ℝ} (hx : 0 ≤ X)
    (sq : (s - c)^2 ≤ X^2) : s ≤ c + X := by
  by_contra! h
  nlinarith [mul_pos (show 0 < s - c - X by linarith)
    (show 0 < s - c + X by linarith)]

/-- H is the running maximum of F and N is the running maximum of -F.
    The two squared envelope estimates are hypotheses here. -/
structure ShotBounds (a b H N e X : ℝ) : Prop where
  a_lo : e * H ≤ a
  b_lo : e * N ≤ b
  a_sq : (a - e * H)^2 ≤ X^2
  b_sq : (b - e * N)^2 ≤ X^2
  size : 0 ≤ X

theorem balance {a b H N e X : ℝ} (s : ShotBounds a b H N e X) (hit : a = b) :
    |e * (H-N)| ≤ X := by
  have h₁ := excess s.size s.a_sq
  have h₂ := excess s.size s.b_sq
  apply abs_le.mpr
  constructor <;> linarith [s.a_lo, s.b_lo]

theorem strict_sign {a b H N e X : ℝ} (s : ShotBounds a b H N e X)
    (gap : X < |e * (H-N)|) :
    (0 < e * (H-N) ∧ b < a) ∨ (e * (H-N) < 0 ∧ a < b) := by
  have h₁ := excess s.size s.a_sq
  have h₂ := excess s.size s.b_sq
  rcases lt_abs.mp gap with h | h
  · left
    constructor <;> linarith [s.a_lo, s.size]
  · right
    constructor <;> linarith [s.b_lo, s.size]

theorem no_interior_match {a b H N e X R Δ : ℝ}
    (s : ShotBounds a b H N e X) (he : 0 < e)
    (away : Δ ≤ |H-N|) (inRange : X ≤ R) (strong : R < e * Δ) : a ≠ b := by
  intro hit
  have h := balance s hit
  rw [abs_mul, abs_of_pos he] at h
  linarith [mul_le_mul_of_nonneg_left away he.le]

/-- In a record window the signed logarithmic derivative and the crossing
    derivative have the same orientation, excluding any degenerate zero. -/
theorem oriented {d b c : ℝ} (hb : 0 < b) (hd : d = b * (c - 1))
    (h : 1 < c ∨ c < 1) : d ≠ 0 := by
  rw [hd]
  apply mul_ne_zero hb.ne'
  exact sub_ne_zero.mpr (by rcases h with h|h; exact h.ne'; exact h.ne)

/-- Formal shooting contribution of one sign-change interval is 0 or 1.
    The list includes the sign beyond the last interval. -/
def changes : Bool → List Bool → ℕ
  | _, [] => 0
  | a, b :: l => (if a = b then 0 else 1) + changes b l

theorem changes_le (a : Bool) (l : List Bool) : changes a l ≤ l.length := by
  induction l generalizing a with
  | nil => simp [changes]
  | cons b l ih =>
    have := ih b
    simp only [changes, List.length_cons]
    split <;> omega

theorem sign_parity (a : Bool) (l : List Bool) :
    changes a l % 2 = if a = l.getLast?.getD a then 0 else 1 := by
  induction l generalizing a with
  | nil => simp [changes]
  | cons b l ih =>
    cases l with
    | nil => cases a <;> cases b <;> decide
    | cons c l =>
      have h := ih b
      simp only [List.getLast?_cons_cons] at h ⊢
      rw [changes]
      simp only [List.getLast?_cons] at h ⊢
      generalize l.getLast?.getD c = z at h ⊢
      cases a <;> cases b <;> cases z <;> simp at h ⊢ <;> omega

end T4

#print axioms T4.excess
#print axioms T4.balance
#print axioms T4.strict_sign
#print axioms T4.no_interior_match
#print axioms T4.oriented
#print axioms T4.changes_le
#print axioms T4.sign_parity
