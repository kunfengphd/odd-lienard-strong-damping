import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace T4
namespace Packing

def mass : List ℝ → ℝ
  | [] => 0
  | x::xs => |x| + mass xs

/-- Coefficient lists in descending order. Missing trailing entries are zero. -/
def addScaled (c : ℝ) : List ℝ → List ℝ → List ℝ
  | [], [] => []
  | xs, [] => xs
  | [], y::ys => c*y :: addScaled c [] ys
  | x::xs, y::ys => (x+c*y) :: addScaled c xs ys

theorem mass_add (c : ℝ) (xs ys : List ℝ) :
    mass (addScaled c xs ys) ≤ mass xs + |c| * mass ys := by
  induction ys generalizing xs with
  | nil => cases xs <;> simp [mass, addScaled]
  | cons y ys ih =>
    cases xs with
    | nil =>
      have h := ih []
      simp only [mass,addScaled,abs_mul] at h ⊢
      linarith
    | cons x xs =>
      have h := ih xs
      simp only [mass,addScaled]
      have hl := abs_add_le x (c*y)
      rw [abs_mul] at hl
      linarith

theorem zero_last (xs : List ℝ) : mass (xs ++ [0]) = mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp [mass, ih]

/-- All coefficients below the leading one of ∏(Z-x). -/
def coeff : List ℝ → List ℝ
  | [] => []
  | x::xs => addScaled (-x) (coeff xs ++ [0]) (1::coeff xs)

def budget : List ℝ → ℝ
  | [] => 1
  | x::xs => (1+|x|) * budget xs

theorem coeff_bound (xs : List ℝ) : 1 + mass (coeff xs) ≤ budget xs := by
  induction xs with
  | nil => simp [budget, mass, coeff]
  | cons x xs ih =>
    have h := mass_add (-x) (coeff xs ++ [0]) (1::coeff xs)
    rw [zero_last, mass, abs_one, abs_neg] at h
    rw [budget,coeff]
    linarith [mul_le_mul_of_nonneg_left ih (abs_nonneg x)]

/-- Multiplication by Z modulo the monic polynomial, with input a::v. -/
def shift (xs : List ℝ) (a : ℝ) (v : List ℝ) : List ℝ :=
  addScaled (-a) (v ++ [0]) (coeff xs)

theorem shift_contraction {xs : List ℝ} (hb : budget xs ≤ 2)
    (a : ℝ) (v : List ℝ) : mass (shift xs a v) ≤ mass (a::v) := by
  have h := mass_add (-a) (v ++ [0]) (coeff xs)
  rw [zero_last, abs_neg] at h
  have h₁ : mass (coeff xs) ≤ 1 := by linarith [coeff_bound xs]
  rw [shift, mass]
  linarith [mul_le_mul_of_nonneg_left h₁ (abs_nonneg a)]

theorem budget_small {xs : List ℝ} (h : ∀ x ∈ xs, |x| ≤ 1/7) :
    budget xs ≤ (8/7 : ℝ)^xs.length := by
  induction xs with
  | nil => simp [budget]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [budget,List.length_cons,pow_succ']
    have hp : 0 ≤ (8/7 : ℝ)^xs.length := pow_nonneg (by norm_num) _
    exact mul_le_mul' ht (by linarith : 1+|x| ≤ 8/7) hp
  where
    mul_le_mul' {z Z y Y : ℝ} (h : z ≤ Z) (hy : 1+|y| ≤ Y) (hp : 0 ≤ Z) :
        (1+|y|)*z ≤ Y*Z :=
      le_trans (mul_le_mul_of_nonneg_left h (by linarith [abs_nonneg y]))
        (mul_le_mul_of_nonneg_right hy hp)

theorem quartic_five {xs : List ℝ} (h : ∀ x ∈ xs, |x| ≤ 1/7)
    (hn : xs.length = 5) (a : ℝ) (v : List ℝ) :
    mass (shift xs a v) ≤ mass (a::v) := by
  apply shift_contraction
  refine (budget_small h).trans ?_
  rw [hn]
  norm_num

theorem quarter_turn {B n π : ℝ} (hn : 0 < n) (hB : 0 < B)
    (hp : π < 22/7) (hb : 10*n*B ≤ 1) :
    7*n*((20/11)*π*B/4) < 1 := by
  linarith [mul_lt_mul_of_pos_right hp (mul_pos hn hB)]

/-- L is the low part, H is the tail and E the total error bound.
    A vanishing remainder would force L ≤ H+E. -/
theorem cannot_cancel {L H E : ℝ} (tail : 10*H < L)
    (error : 11*E ≤ 9*(L+H)) : ¬ L ≤ H+E := by linarith

end Packing
end T4

#print axioms T4.Packing.mass_add
#print axioms T4.Packing.zero_last
#print axioms T4.Packing.coeff_bound
#print axioms T4.Packing.shift_contraction
#print axioms T4.Packing.budget_small
#print axioms T4.Packing.quartic_five
#print axioms T4.Packing.quarter_turn
#print axioms T4.Packing.cannot_cancel
