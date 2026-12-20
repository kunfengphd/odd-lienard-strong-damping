import T4ZZZNodes
import T4ZZZWeight

noncomputable section
namespace T4.Cell
open T4.Witness

/-- Normalized height and running coordinate in the positive branch. -/
def height (m : ℕ) (d t : ℝ) := 1+(t-d)/((m:ℝ)+1)
def power (m : ℕ) (d t : ℝ) := (height m d t)^(m+1)
def factor (m : ℕ) (f : ℝ) := (m:ℝ)/((m:ℝ)+1)^2*f

theorem interior_height {m : ℕ} {d t : ℝ} (du : d ≤ (m:ℝ)+1) (ht : 0 < t) :
    0 < height m d t := by
  have p : 0 < (m:ℝ)+1 := by positivity
  have a := (lt_div_iff₀ p).mpr (show (-1:ℝ)*((m:ℝ)+1) < t-d by linarith)
  unfold height
  linarith

theorem step_geometry {s t tr w ct j} (h : Listed s t tr)
    (e : Stored tr w) (p : Pair tr ct w j) (f : fits w j = true) :
    0 < j ∧ j < nodes (right w) ∧
    tick (right w) (nodes (right w)-1) = right w+43008 ∧
    (∀ i, 0 < i → time w (i+1)-time w i ≤ time w i) ∧
    Pair tr ct w j := by
  have mesh := mesh_sound _ (stored_grid h e)
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at f
  refine ⟨f.1.1,f.1.2,mesh.2.2.1,?_,p⟩
  intro i hi
  have l := (mesh.2.2.2.2.2 i hi).2
  have k : tick (right w) (i+1) ≤ tick (right w) i + tick (right w) i := by omega
  have r : (tick (right w) (i+1) : ℝ) ≤ (tick (right w) i : ℝ) + tick (right w) i := by
    exact_mod_cast k
  unfold time
  linarith

/-- The trace-dependent analytic obligations. The primitive I and
the numerator M are fixed BEFORE a covering entry is selected. -/
structure CheckedCut (M I : ℝ → ℝ) (m : ℕ) (d f total FW target : ℝ) (w j : ℕ) where
  path : Path w M (height m d) (power m d) I
  same : path.stop = j
  cap : ℝ
  tail : total-I (time w j) ≤ cap
  final : factor m f*(path.sum j+cap) ≤ u w
  value : v w ≤ FW
  incoming : v w ≤ target

/-- The stored terminal comparison at the actual recorded cut.
This is conditional on the analytic and rounded step estimates;
the step estimates are not consequences of the two stored words. -/
theorem moving_slope {M I : ℝ → ℝ} {m : ℕ}
    {d F W W' q p p' lam total : ℝ}
    (lo : 16 ≤ m) (hi : m ≤ 998) (even : m % 2 = 0)
    (dl : -(3/4 : ℝ) ≤ d) (du : d ≤ (m:ℝ)+1)
    (fp : 0 < F) (sc : 0 < lam) (large : 1 < F*W) (contact : W = q*p)
    (cost : F*(W-F*W') ≤ factor m (F/lam)*total)
    (enclose : ∀ s t tr w ct j, Listed s t tr → s ≤ m → m ≤ t → Stored tr w →
      start w ≤ m → (left w:ℝ) ≤ 8192*(d+3/4) → 8192*(d+3/4) ≤ (right w:ℝ) →
      Logged tr ct → Pair tr ct w j → fits w j = true →
      (tag w = 0 → F/lam ≤ u w) ∧ (tag w = 1 → F*W ≤ u w) ∧
      (tag w = 2 → Nonempty (CheckedCut M I m d (F/lam) total (F*W)
        ((q*F)*(p-(q*F)*p')) w j))) :
    0 < W' ∧ q^2*p' < W' := by
  apply slope_from_records lo hi even dl du fp sc large contact
  intro s t tr w h a b e x y z
  obtain ⟨ct,j,c,r,g⟩ := with_stop h e
  obtain ⟨a₀,a₁,a₂⟩ := enclose s t tr w ct j h a b e x y z c r g
  refine ⟨a₀,a₁,?_⟩
  intro k
  obtain ⟨v⟩ := a₂ k
  have scale : 0 ≤ factor m (F/lam) := by unfold factor; positivity
  apply v.path.loss (cap:=v.cap) scale cost _ _ v.value v.incoming
  · rw [v.same]
    exact v.tail
  · rw [v.same]
    exact v.final
end T4.Cell
#print axioms T4.Cell.interior_height
#print axioms T4.Cell.step_geometry
#print axioms T4.Cell.moving_slope
