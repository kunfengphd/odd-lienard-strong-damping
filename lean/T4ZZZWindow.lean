import T4ZZZVisit
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The first crossing of the axis has the required orientation. The
only event-time inputs are existence, firstness and the time domain. -/
noncomputable section
open Filter Topology Set T4.Multiplicity Polynomial T4.Multiplicity.Geometry
namespace T4.Phase
set_option maxHeartbeats 600000

variable {x v : Plane → ℝ} {q τ ρ : ℝ → ℝ} {Ω : Set Plane} {J : Set ℝ}
  {t s u a b : ℝ}

theorem First.transverse (c : First Ω J x τ u) (h : Flow Ω q x v)
    (init : Peak Ω J x v) (ht : t ∈ J) : signed v τ t ≠ 0 := by
  obtain ⟨I,io,ic,i₀,it,sub⟩ := c.available t ht
  have p := sub _ it
  have f := h.constancy I io ic i₀ it sub
  intro z
  change v (τ t,t) = 0 at z
  rw [h.initial init ht,wronskian,h.timeX _ p,h.timeV _ p,c.axis t ht,z] at f
  norm_num at f

theorem First.inside (c : First Ω J x τ u) (h : Flow Ω q x v)
    (init : Peak Ω J x v) (ht : t ∈ J) {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) :
    0 < x (r*τ t,t) := by
  obtain ⟨I,_,cv,h₀,h₁,T⟩ := c.available t ht
  let f := fun y => x (y*τ t,t)
  have cont : ContinuousOn f (Icc 0 r) := by
    intro y hy
    have lt : y ≤ 1 := hy.2.trans hr.2.le
    have yt : y*τ t ∈ I := by
      have e := cv h₁ h₀ hy.1 (sub_nonneg.mpr lt) (show y + (1-y) = 1 by ring)
      simpa using e
    have cg : ContinuousAt (fun z => (z*τ t,t)) y :=
      (continuousAt_id.mul continuousAt_const).prodMk continuousAt_const
    exact ((h.ax _ (T _ yt)).continuousAt.comp (f:=fun z => (z*τ t,t)) cg).continuousWithinAt
  by_contra! non
  have hp : 0 ≤ f 0 := by simpa [f] using (init.pos t ht).le
  obtain ⟨z,hz,ez⟩ := intermediate_value_Icc' hr.1 cont (show (0:ℝ) ∈ Icc (f r) (f 0) from ⟨non,hp⟩)
  exact c.early t ht z ⟨hz.1,hz.2.trans_lt hr.2⟩ ez

lemma last_slope {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 1)
    (z : f 1 = 0) (earlier : ∀ r ∈ Ico (0:ℝ) 1, 0 < f r) : d ≤ 0 := by
  apply le_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 0 by norm_num)] with r hr
  rw [z,sub_zero,smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hr.2.le)
    (earlier _ ⟨by linarith [hr.1],by linarith [hr.2]⟩).le

theorem First.orientation (c : First Ω J x τ u) (h : Flow Ω q x v)
    (init : Peak Ω J x v) (ht : t ∈ J) :
    signed v τ t * τ t < 0 := by
  obtain ⟨I,_,_,_,it,sub⟩ := c.available t ht
  have p := sub _ it
  have d := time_slice (h.ax _ p)
  rw [h.timeX _ p] at d
  have g : HasDerivAt (fun r : ℝ => r*τ t) (τ t) 1 := by
    simpa only [one_mul] using (hasDerivAt_id' (1:ℝ)).mul_const (τ t)
  have dx : HasDerivAt (fun r => x (r*τ t,t)) (signed v τ t * τ t) 1 :=
    d.comp_of_eq 1 g (one_mul _).symm
  have e : x ((1:ℝ)*τ t,t) = 0 := by rw [one_mul,c.axis _ ht]
  have le := last_slope dx e (fun _ hr => c.inside h init ht hr)
  exact lt_of_le_of_ne le (mul_ne_zero (c.transverse h init ht)
    (right_ne_zero_of_mul (c.sign t ht).ne'))

theorem Flow.first_ends (h : Flow Ω q x v) (init : Peak Ω J x v)
    (rise : First Ω J x τ (-1)) (fall : First Ω J x ρ 1) :
    Ends J (signed v τ) (outgoing v ρ) := by
  apply h.from_first init rise fall
  · intro t ht
    have ts : τ t < 0 := by linarith [rise.sign t ht]
    by_contra! e
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos e ts.le))
      (rise.orientation h init ht)
  · intro t ht
    have ts : 0 < ρ t := by linarith [fall.sign t ht]
    apply neg_pos.mpr
    by_contra! e
    exact (not_lt_of_ge (mul_nonneg e ts.le)) (fall.orientation h init ht)

theorem count_from_flow {P : Polynomial ℝ} {ε : ℝ} {S H : Finset ℝ}
    {G : ℝ → ℝ} {f : ℝ} {k d n : ℕ}
    (h : Flow Ω (damping P ε) x v) (init : Peak Ω J x v)
    (rise : First Ω J x τ (-1)) (fall : First Ω J x ρ 1)
    (i : Icc a b ⊆ J)
    (shape : Shape S G f a b) (sign : ∀ y ∈ S, 1 ≤ rootMultiplicity y P)
    (plan : Sweep P S G (energy (signed v τ) (outgoing v ρ))
        (logDiff (signed v τ) (outgoing v ρ)) a b k d H)
    (r : FullReturns (half J (signed v τ) (outgoing v ρ))
        (signed v τ) (signed v τ '' J) b u n) (au : a ≤ u) :
    n ≤ S.card+2*H.card ∧ n ≤ min P.natDegree (3*S.card-2) :=
  (h.first_ends init rise fall).geometry i shape sign plan r au

end T4.Phase
#print axioms T4.Phase.First.transverse
#print axioms T4.Phase.First.inside
#print axioms T4.Phase.last_slope
#print axioms T4.Phase.First.orientation
#print axioms T4.Phase.Flow.first_ends
#print axioms T4.Phase.count_from_flow
