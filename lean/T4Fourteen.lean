import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Defs

namespace T4.Fourteen

/-! Exact rational tests of the incoming and outgoing truncation margins.
    The analytic inequalities giving these expressions, and the floating
    point integration between the two cuts, are separate obligations. -/

def cR (m : ℕ) : ℚ := 2*((m:ℚ)+1)^3/(3*m+2)
def cJ (m : ℕ) : ℚ := ((m:ℚ)+1)^4/(4*m+3)
def incoming (m : ℕ) : Prop :=
  (m+1 : ℚ)/(m*3^m) < 1/100 ∧
  201*((m:ℚ)+1)^2/(100*(2*m+1)*3^(2*m+1)) < 1/10^9 ∧
  ((m:ℚ)+1)^2/((2*m+1)*3^(2*m+1)) < 4/10^10 ∧
  cR m/3^(3*m+2) < 2/10^14 ∧
  cJ m/3^(4*m+3) < 3/10^19 ∧
  m*cR m/((2*m+2)*3^(2*m+2)) < 5/10^10 ∧
  (m:ℚ)*(3*cR m^2/(2*(5*m+4)*3^(5*m+4)) +
    6*cJ m/((3*m+3)*3^(3*m+3))) < 3/10^14

def outgoing (m : ℕ) (x : ℚ) : Prop :=
  4*m < x^(2*m+1) ∧ 120 < x^(2*m)/4 ∧
  (4:ℚ)/10^16*(2^m + (m:ℚ)*2^(m-1)/(120-((m:ℚ)-1)/2)) < 1/10^9 ∧
  (16:ℚ)*2^(4*m)/10^32/(240-4*(m:ℚ)/2) < 1/10^9 ∧
  (m:ℚ)*2^(m-1)*61/10^16/(120-((m:ℚ)-1)/2) < 1/10^8 ∧
  (m:ℚ)*2^(m-1)*(3*61^2/2+6*501)/10^16/(120-((m:ℚ)-1)/2) < 1/10^7

theorem order14 : incoming 14 ∧ outgoing 14 (5/4) := by norm_num [incoming,outgoing,cR,cJ]
end T4.Fourteen
#print axioms T4.Fourteen.order14
