import T4ZZZSpeed
import T4ZZZMesh
import T4ZWitness
import T4Design

noncomputable section
open Set
namespace T4.Cell

/-- An affine barrier from the last time at or below the starting
level. No derivative at either end of the step is used. -/
theorem last_barrier {M dM : ℝ → ℝ} {a b u s : ℝ}
    (ab : a ≤ b) (c : ContinuousOn M (Icc a b))
    (init : M a ≤ u) (sp : 0 ≤ s)
    (der : ∀ x ∈ Ioo a b, HasDerivAt M (dM x) x)
    (rate : ∀ x ∈ Ioo a b, u < M x → dM x ≤ s) :
    M b ≤ u + (b-a)*s := by
  rcases le_or_gt (M b) u with h|h
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ab) sp))
  have closed := c.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a:=u))
  have cmp := isCompact_Icc.of_isClosed_subset closed inter_subset_left
  obtain ⟨t,ht,top⟩ := cmp.exists_isMaxOn ⟨a,left_mem_Icc.mpr ab,init⟩ continuousOn_id
  have t0 := ht.1.1
  have val : M t ≤ u := ht.2
  have tb : t < b := lt_of_le_of_ne ht.1.2 (by intro e; rw [e] at val; exact h.not_ge val)
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope M dM tb
    (c.mono (Icc_subset_Icc t0 le_rfl))
    (fun x v => der x ⟨t0.trans_lt v.1,v.2⟩)
  have ax := t0.trans_lt hx.1
  have ux : u < M x := by
    by_contra! neg
    exact hx.1.not_ge (top (show x ∈ Icc a b ∩ M ⁻¹' Iic u from ⟨⟨ax.le,hx.2.le⟩,neg⟩))
  have v := (div_le_iff₀ (sub_pos.mpr tb)).mp (eq.symm.trans_le (rate x ⟨ax,hx.2⟩ ux))
  nlinarith [mul_le_mul_of_nonneg_right t0 sp]

/-- The exact clipped transport step in positive/directed.cpp, valid on
the whole z-cell, including when the cell is longer than the B bound. -/
theorem transport {M dM B : ℝ → ℝ} {l h x u q b ξ : ℝ}
    (hx : x ∈ Icc l h) (bp : 0 < b) (up : 0 ≤ u) (xp : 0 ≤ ξ)
    (start : M l ≤ u) (c : ContinuousOn M (Icc l h))
    (der : ∀ t ∈ Ioo l h, HasDerivAt M (dM t) t)
    (low : ∀ t ∈ Ioo l h, b ≤ B t)
    (ode : ∀ t ∈ Ioo l h, dM t ≤ (q-M t)/B t+ξ) :
    max 0 (M x) ≤ u + max 0 (q-u)*min 1 ((h-l)/b) + (h-l)*ξ := by
  have sub : Ioo l x ⊆ Ioo l h := Ioo_subset_Ioo le_rfl hx.2
  have ch := c.mono (Icc_subset_Icc le_rfl hx.2)
  have dp : ∀ t ∈ Ioo l x, HasDerivAt M (dM t) t := fun t a => der t (sub a)
  have wid := sub_nonneg.mpr (hx.1.trans hx.2)
  have m : 0 ≤ max 0 (q-u) := le_max_left _ _
  refine max_le (by positivity) ?_
  rcases le_total 1 ((h-l)/b) with big|small
  · rw [min_eq_left big,mul_one]
    have rate : ∀ t ∈ Ioo l x, u+max 0 (q-u) < M t → dM t ≤ ξ := by
      intro t ht g
      have z := sub ht
      have num : q-M t ≤ 0 := by linarith [le_max_right 0 (q-u)]
      exact (ode t z).trans (add_le_of_nonpos_left
        (div_nonpos_of_nonpos_of_nonneg num (bp.le.trans (low t z))))
    have r := last_barrier hx.1 ch (start.trans (le_add_of_nonneg_right m)) xp dp rate
    exact r.trans (add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 l) xp) _)
  · rw [min_eq_right small]
    have rate : ∀ t ∈ Ioo l x, u < M t → dM t ≤ max 0 (q-u)/b+ξ := by
      intro t ht g
      have z := sub ht
      exact (ode t z).trans (add_le_add_left
        (div_le_div₀ m ((sub_le_sub_left g.le q).trans (le_max_right _ _)) bp (low t z)) _)
    have p : 0 ≤ max 0 (q-u)/b+ξ := by positivity
    have r := last_barrier hx.1 ch start p dp rate
    calc
      M x ≤ u + (x-l)*(max 0 (q-u)/b+ξ) := r
      _ ≤ u + (h-l)*(max 0 (q-u)/b+ξ) :=
        add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 l) p) _
      _ = _ := by ring

open T4.Witness

def time (w i : ℕ) : ℝ := (tick (right w) i : ℝ)/8192

theorem strict_time (w i : ℕ) : time w i < time w (i+1) := by
  have h : tick (right w) i < tick (right w) (i+1) := by
    cases i <;> simp only [tick,jump] <;> omega
  unfold time
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by norm_num)

/-- A supplied analytic primitive and rounded upper sums. The guard
uses the upper estimate on each cell, not a bound on the whole integral. -/
structure Prefix (w : ℕ) where
  cut : ℕ
  within : cut < nodes (right w)
  integral : ℝ → ℝ
  rate : ℝ → ℝ
  cell : ℕ → ℝ
  sum : ℕ → ℝ
  init : integral 0 ≤ sum 0
  cont : ∀ i < cut, ContinuousOn integral (Icc (time w i) (time w (i+1)))
  der : ∀ i < cut, ∀ t ∈ Ioo (time w i) (time w (i+1)), HasDerivAt integral (rate t) t
  bound : ∀ i < cut, ∀ t ∈ Ioo (time w i) (time w (i+1)), rate t ≤ cell i
  rounding : ∀ i < cut, sum i+cell i*(time w (i+1)-time w i) ≤ sum (i+1)

theorem Prefix.est {w : ℕ} (p : Prefix w) (i : ℕ) (hi : i ≤ p.cut) :
    p.integral (time w i) ≤ p.sum i := by
  induction i with
  | zero => simpa [time,tick] using p.init
  | succ i ih =>
    have h : i < p.cut := hi
    obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope p.integral p.rate
      (strict_time w i) (p.cont i h) (p.der i h)
    have r := (div_le_iff₀ (sub_pos.mpr (strict_time w i))).mp
      (eq.symm.trans_le (p.bound i h x hx))
    linarith [ih h.le,p.rounding i h]

/-- This interface separates the still required local enclosures and
tail estimate from the proven summation and the stored final check. -/
structure Loss (w : ℕ) (F W W' target : ℝ) where
  arc : Prefix w
  scale : ℝ
  tail : ℝ
  nonneg : 0 ≤ scale
  analytic : F*(W-F*W') ≤ scale*(arc.integral (time w arc.cut)+tail)
  rounded : scale*(arc.sum arc.cut+tail) ≤ u w
  value : v w ≤ F*W
  incoming : v w ≤ target

theorem Loss.strict {w : ℕ} {F W W' target : ℝ} (h : Loss w F W W' target)
    (pos : 0 < v w) (passed : 32*u w < 31*v w) :
    F*(W-F*W') < F*W ∧ F*(W-F*W') < target := by
  have bound₀ := h.arc.est h.arc.cut le_rfl
  have step := mul_le_mul_of_nonneg_left (add_le_add_left bound₀ h.tail) h.nonneg
  have cost := h.analytic.trans (step.trans h.rounded)
  exact T4.Design.losses (by linarith : F*(W-F*W') ≤ 31/32*v w) pos h.value h.incoming

/-- For the nontrivial range FW>1 the two discarded tags cannot
apply. The third tag supplies both strict inequalities at a match. -/
theorem slope_from_records {F W W' q p p' d scaleF : ℝ} {m : ℕ}
    (lo : 16 ≤ m) (hi : m ≤ 998) (even : m % 2 = 0)
    (dl : -(3/4 : ℝ) ≤ d) (du : d ≤ (m:ℝ)+1)
    (fp : 0 < F) (sc : 0 < scaleF) (large : 1 < F*W) (contact : W = q*p)
    (link : ∀ s t tr w, Listed s t tr → s ≤ m → m ≤ t → Stored tr w →
      start w ≤ m → (left w:ℝ) ≤ 8192*(d+3/4) → 8192*(d+3/4) ≤ (right w:ℝ) →
      (tag w = 0 → F / scaleF ≤ u w) ∧ (tag w = 1 → F*W ≤ u w) ∧
      (tag w = 2 → Nonempty (Loss w F W W' ((q*F)*(p-(q*F)*p'))))) :
    0 < W' ∧ q^2*p' < W' := by
  obtain ⟨s,t,tr,w,a,b,c,e,f,g,h,ok⟩ := covered_pass m lo hi even d dl du
  obtain ⟨h₀,h₁,h₂⟩ := link s t tr w a b c e f g h
  rcases ok with ⟨k,r⟩ | ⟨k,r⟩ | ⟨k,j,r⟩
  · exact ((div_pos fp sc).not_ge ((h₀ k).trans r)).elim
  · exact (large.not_ge ((h₁ k).trans r)).elim
  · obtain ⟨loss⟩ := h₂ k
    obtain ⟨a₁,a₂⟩ := loss.strict j r
    exact ⟨T4.Design.rising a₁,T4.Design.slope contact a₂⟩
end T4.Cell
#print axioms T4.Cell.last_barrier
#print axioms T4.Cell.transport
#print axioms T4.Cell.strict_time
#print axioms T4.Cell.Prefix.est
#print axioms T4.Cell.Loss.strict
#print axioms T4.Cell.slope_from_records
