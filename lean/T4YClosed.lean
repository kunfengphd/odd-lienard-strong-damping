import T4Witness
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace T4.Witness

/-- Closed cells cover the real interval, including its upper endpoint.
At an integral internal breakpoint either adjacent cell is allowed. -/
theorem index_exists (N : ℕ) (hN : 0 < N) (x : ℝ) (x0 : 0 ≤ x) (xu : x ≤ (N:ℝ)) :
    ∃ j : ℕ, j < N ∧ (j:ℝ) ≤ x ∧ x ≤ (j:ℝ)+1 := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : (n:ℝ) ≤ x
    · refine ⟨n, by omega, hn, ?_⟩
      simpa only [Nat.cast_succ] using xu
    · have np : 0 < n := by
        by_contra h
        have : n = 0 := by omega
        subst n
        exact hn (by simpa using x0)
      obtain ⟨j,jl,jx,xj⟩ := ih np (le_of_not_ge hn)
      exact ⟨j,by omega,jx,xj⟩

/-- The geometric projection of each recorded leaf uses the scaled coordinate
8192*(d+3/4). Its right endpoint is included. -/
theorem real_coverage (m : ℕ) (lo : 16 ≤ m) (hi : m ≤ 998) (even : m % 2 = 0)
    (d : ℝ) (dl : -(3/4 : ℝ) ≤ d) (du : d ≤ (m:ℝ)+1) :
    ∃ s t tr w, Listed s t tr ∧ s ≤ m ∧ m ≤ t ∧ Stored tr w ∧
      start w ≤ m ∧ (left w:ℝ) ≤ 8192*(d+3/4) ∧
      8192*(d+3/4) ≤ (right w:ℝ) ∧ good w = true := by
  have hd : 8192*(d+3/4) ≤ (endAt m:ℝ) := by
    unfold endAt
    push_cast
    linarith
  obtain ⟨j,hj,h₁,h₂⟩ :=
    index_exists (endAt m) (by unfold endAt; omega) _ (by linarith) hd
  obtain ⟨s,t,tr,w,listed,sm,mt,st,hw⟩ := coverage m j lo hi even hj
  obtain ⟨wm,lj,jr,gw⟩ := hw
  have L : (left w:ℝ) ≤ (j:ℝ) := Nat.cast_le.mpr lj
  have R : ((j+1:ℕ):ℝ) ≤ (right w:ℝ) := Nat.cast_le.mpr jr
  rw [Nat.cast_succ] at R
  exact ⟨s,t,tr,w,listed,sm,mt,st,wm,L.trans h₁,h₂.trans R,gw⟩

end T4.Witness
#print axioms T4.Witness.index_exists
#print axioms T4.Witness.real_coverage

