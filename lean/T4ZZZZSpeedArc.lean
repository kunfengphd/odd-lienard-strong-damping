import T4ZZZStep
import Mathlib.Analysis.Real.Sqrt

noncomputable section
open Set T4.Speed T4.Witness
namespace T4.Rad

def rad (b i : ℕ) : ℝ := Real.sqrt (2*((tick b i : ℝ)/8192))

theorem zero (b : ℕ) : rad b 0 = 0 := by simp [rad,tick]

theorem nonneg (b i : ℕ) : 0 ≤ rad b i := Real.sqrt_nonneg _

theorem rad_sq (b i : ℕ) : rad b i ^ 2 = 2*((tick b i : ℝ)/8192) :=
  Real.sq_sqrt (by positivity)

theorem strict (b i : ℕ) : rad b i < rad b (i+1) := by
  have nt : tick b i < tick b (i+1) := by
    cases i <;> simp only [tick,jump] <;> omega
  have rt : (tick b i : ℝ) < tick b (i+1) := Nat.cast_lt.mpr nt
  have sq : rad b i ^ 2 < rad b (i+1) ^ 2 := by rw [rad_sq,rad_sq]; linarith
  exact lt_of_not_ge fun e => not_le_of_gt sq (pow_le_pow_left₀ (nonneg b (i+1)) e 2)

theorem short {b i : ℕ} (hb : b%512 = 0) (hi : i ≠ 0) :
    rad b (i+1) - rad b i ≤ rad b i := by
  obtain ⟨_,_,_,_,_,mesh⟩ := mesh_sound b hb
  have nt := (mesh i (Nat.pos_of_ne_zero hi)).2
  have n : tick b (i+1) ≤ 2 * tick b i := by omega
  have r : (tick b (i+1) : ℝ) ≤ 2 * tick b i := by exact_mod_cast n
  have q : rad b (i+1)^2 ≤ 2 * rad b i^2 := by rw [rad_sq,rad_sq]; linarith
  by_contra! e
  nlinarith [mul_pos (show 0 < rad b (i+1) - 2*rad b i by linarith)
    (show 0 < rad b (i+1) + 2*rad b i by linarith [nonneg b i])]

/-- One A-h enclosure on an actual grid edge. The first edge uses
only the initial value, even when its time step is a long jump. -/
theorem enclose {b i : ℕ} {a z : ℝ → ℝ} {lo hi d D L H w W : ℝ}
    (hb : b%512 = 0) (init : a 0 = 0)
    (ca : ContinuousOn (fun x => a x-z x) (Icc (rad b i) (rad b (i+1))))
    (da : ∀ x ∈ Ioo (rad b i) (rad b (i+1)),
      HasDerivAt (fun t => a t-z t) (-(a x/(x+a x))) x)
    (pos : ∀ x ∈ Icc (rad b i) (rad b (i+1)), 0 ≤ a x)
    (ratio : MonotoneOn (fun x => a x/(x+a x)) (Icc (rad b i) (rad b (i+1))))
    (p : 0 ≤ lo) (al : lo ≤ a (rad b i)) (au : a (rad b i) ≤ hi)
    (dp : 0 ≤ d) (dl : d ≤ z (rad b (i+1))-z (rad b i))
    (du : z (rad b (i+1))-z (rad b i) ≤ D)
    (lp : 0 < L) (ll : L ≤ rad b (i+1)) (hh : rad b i ≤ H)
    (wp : 0 ≤ w) (wl : w ≤ rad b (i+1)-rad b i) (wu : rad b (i+1)-rad b i ≤ W) :
    max 0 (grow L W (lo+d)) ≤ a (rad b (i+1)) ∧
      a (rad b (i+1)) ≤ if rad b i = 0 then D else D + grow H w hi := by
  obtain ⟨le,ge⟩ := rising (nonneg b i) (strict b i) ca da pos ratio
  refine encloseA p al au dp dl du (nonneg b i) (strict b i) lp ll hh wp wl wu ?_ le ge
  by_cases e : i = 0
  · subst i
    exact Or.inl ⟨zero b,by rw [zero,init]⟩
  exact Or.inr (short hb e)

end T4.Rad
#print axioms T4.Rad.zero
#print axioms T4.Rad.nonneg
#print axioms T4.Rad.rad_sq
#print axioms T4.Rad.strict
#print axioms T4.Rad.short
#print axioms T4.Rad.enclose
