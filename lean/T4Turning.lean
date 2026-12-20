import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace T4.Turning

/-- Visits are stored from last to first. -/
def alternating : List ℝ → ℝ
  | [] => 0
  | a :: t => a - alternating t

def ordered : List ℝ → Prop
  | [] => True
  | a :: t => 0 < a ∧ (∀ b ∈ t, b < a) ∧ ordered t

/-- A finite fibre of regular visits contributes in the direction of
    the final visit. There is no restriction on the number of visits. -/
theorem record (a : ℝ) (t : List ℝ) (ho : ordered (a::t)) :
    0 < alternating (a::t) ∧ alternating (a::t) ≤ a := by
  induction t generalizing a with
  | nil =>
    rw [ordered] at ho
    simp [alternating,ho.1]
  | cons b t ih =>
    rw [ordered] at ho
    have h := ih b ho.2.2
    have hba := ho.2.1 b (by simp)
    rw [alternating]
    constructor <;> linarith [h.1,h.2]

/-- Curvature after multiplying T by the far-root product. The variables
    are z T'/T, z² T''/T, z C'/C, z² C''/C, respectively. -/
theorem curvature {x y c d : ℝ}
    (hx : 3/2 < x) (hy : x/2 ≤ y) (hc : -(1/7) ≤ c) (hd : -(1/49) ≤ d) :
    0 < y + 2*x*c + d := by
  nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ x by linarith)]

/-- Exact factorization underlying the last-gap comparison. -/
theorem cubic_gap (D s t : ℝ) (ht : t^2 = 3) :
    D*s*(D*t/3)^2/2 + (s-D)*(D*t/3)^3/3 - (D*t/3)^4/4 -
      (D*s*D^2/2 + (D-s)*D^3/3 - D^4/4)
    = D^3*t/27 * (s-(1+t)*D) := by
  have h3 : t^3 = 3*t := by rw [pow_succ,ht]
  have h4 : t^4 = 9 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,ht]; norm_num
  simp only [div_pow, mul_pow, ht, h3, h4]
  linarith [congrArg (fun x => D^4*x) ht]

/-- The comparison of excursion bounds, with the positive factor cleared. -/
theorem depth {a u m : ℝ} (ha : 1/16 ≤ a) (hu : u ≤ (103/100)^2)
    (hm : (1/300)*(3*a/8)*3 ≤ m*4*u) (hn : 0 ≤ m) :
    1/20000 < m := by nlinarith [mul_le_mul_of_nonneg_left hu hn]

theorem terminal_depth {m v f : ℝ} (hm : 1/20000 < m)
    (hv : v ≤ (5/2)*(1/200)^3) (hf : m ≤ -f + v) :
    f < -(1/25000) := by linarith

/-- The logarithmic-derivative estimates of the short terminal interval
    have been divided by the positive damping strength. -/
theorem upper_negative {e L x y π : ℝ}
    (he : 0 < e) (hx : x ≤ 1/560000) (hy : y ≤ 1/320000000000)
    (hp : π ≤ 22/7)
    (weak : e ≤ 200000 → L ≤ -(1/30000) + 7*x + 10*e*y)
    (strong : 200000 ≤ e →
      L ≤ π/10 + 25000/e - e/256000 + 7*x + 10*e*y) :
    L < 0 := by
  have ht := mul_le_mul_of_nonneg_left hy he.le
  rcases le_total e 200000 with h|h
  · linarith [weak h]
  · have hv : 25000/e ≤ 1/8 := (div_le_iff₀ he).mpr (by linarith)
    linarith [strong h]

/-- A scalar certificate on the strip where k ≤ -e/80. -/
theorem strip {e A : ℝ} (he : 200000 ≤ e)
    (hA : A ≤ 11/10 + (5/2)*e*(1/200)^3) :
    A < e/3200 := by linarith

end T4.Turning

#print axioms T4.Turning.record
#print axioms T4.Turning.curvature
#print axioms T4.Turning.cubic_gap
#print axioms T4.Turning.depth
#print axioms T4.Turning.terminal_depth
#print axioms T4.Turning.upper_negative
#print axioms T4.Turning.strip
