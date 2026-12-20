import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace T4.Joint

/-- Two free top coefficients along a common kernel line.
The two signs prescribed by the leading terms have already been incorporated. -/
theorem opposite_normal {r s : ℝ}
    (h : ∀ t : ℝ, ¬(t*r < 0 ∧ t*s < 0)) : r*s ≤ 0 := by
  by_contra! hp
  rcases mul_pos_iff.mp hp with ⟨hr,hs⟩|⟨hr,hs⟩
  · exact h (-1) ⟨by linarith,by linarith⟩
  · exact h 1 ⟨by linarith,by linarith⟩

/-- A normal vector to (1,a,b) and (1,c,d) evaluated on a jet row. -/
def normal (a b c d x y z : ℝ) := (a*d-b*c)*x + (b-d)*y + (c-a)*z

theorem kernel_rows (a b c d : ℝ) :
    normal a b c d 1 a b = 0 ∧ normal a b c d 1 c d = 0 := by
  unfold normal
  constructor <;> ring

theorem two_triples (a b c d p q r s A B : ℝ)
    (blocked : ∀ x y z : ℝ, x+a*y+b*z=0 → x+c*y+d*z=0 →
      ¬ (A*(p*y+q*z)<0 ∧ B*(r*y+s*z)<0)) :
    A*B*normal a b c d 0 p q*normal a b c d 0 r s ≤ 0 := by
  have h : ∀ t : ℝ, ¬ (t*(A*normal a b c d 0 p q)<0 ∧
      t*(B*normal a b c d 0 r s)<0) := by
    intro t ht
    apply blocked (t*(a*d-b*c)) (t*(b-d)) (t*(c-a)) (by ring) (by ring)
    unfold normal at ht
    constructor <;> linarith [ht.1,ht.2]
  linarith [opposite_normal h]

/-- The corresponding tangent test when the first target is four
and the second is two. Second derivatives are in Taylor units. -/
theorem fourth_and_double (a b p q r s c d A B : ℝ)
    (blocked : ∀ x y z : ℝ, x+a*y+b*z=0 → p*y+q*z=0 →
      ¬ (A*(r*y+s*z)<0 ∧ B*(x+c*y+d*z)<0)) :
    A*B*(p*s-q*r)*(a*q-b*p-c*q+d*p) ≤ 0 := by
  have h : ∀ t : ℝ, ¬ (t*(A*(p*s-q*r))<0 ∧
      t*(B*(a*q-b*p-c*q+d*p))<0) := by
    intro t ht
    apply blocked (t*(a*q-b*p)) (-t*q) (t*p) (by ring) (by ring)
    constructor <;> linarith [ht.1,ht.2]
  linarith [opposite_normal h]

/-- The exact polynomial numerator for the moving branch comparison.
    ap, bp and lp denote h-derivatives. -/
theorem branch_numerator (a b q Y Z ap bp L lp : ℝ)
    (ha : ap = a^2*(a-q)) (hb : bp = b^2*(b+q))
    (hl : (a-b)*L = a^2-a*b+b^2)
    (hd : (a-b)*lp+(ap-bp)*L = 2*a*ap-ap*b-a*bp+2*b*bp) :
    (a-b)^2*((a^3*Y-b^3*Z)-(a^2*Y+b^2*Z)*L-(Y+Z)*lp) =
    (Y+Z)*(q*(a^4-2*a^3*b-2*a*b^3+b^4) -
      (a-b)^3*(a^2+a*b+b^2)) := by
  rw [ha,hb] at hd
  have mul₁ := congrArg (fun x => (a-b)*(Y+Z)*x) hd
  have mul₂ := congrArg (fun x => ((Y+Z)*(a^2*(a-q)-b^2*(b+q)) -
    (a-b)*(a^2*Y+b^2*Z))*x) hl
  linarith only [mul₁,mul₂]

/-- A numerical margin in the sharper recovery test. -/
theorem recovery :
    let z : ℝ := 29/12
    let u : ℝ := 25/8
    z^2/5-z/3-2/u*(z^3/7-z^2/5)+1/u^2*(z^4/9-z^3/7)
      = 12731/10206000 := by norm_num

theorem small_inner :
    (151:ℝ)*(2/3)*(1/13)^3 < 16/315 - 16*(1/169)/35 := by norm_num

end T4.Joint

#print axioms T4.Joint.opposite_normal
#print axioms T4.Joint.kernel_rows
#print axioms T4.Joint.two_triples
#print axioms T4.Joint.fourth_and_double
#print axioms T4.Joint.branch_numerator
#print axioms T4.Joint.recovery
#print axioms T4.Joint.small_inner
