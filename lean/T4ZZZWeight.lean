import T4ZZZTail
noncomputable section
open Set T4.Witness
namespace T4.Cell

/-- Local analytic alternatives for a single numerator bound.
The first comes from a cut estimate. The second propagates the
previous bound by the scalar transport equation. -/
inductive Source (M : ℝ → ℝ) (l h before after : ℝ) : Prop where
  | cut (bound : ∀ z ∈ Icc l h, max 0 (M z) ≤ after)
  | via (B dM : ℝ → ℝ) (q b ξ : ℝ)
      (pos : 0 < b) (xi : 0 ≤ ξ)
      (cont : ContinuousOn M (Icc l h))
      (der : ∀ z ∈ Ioo l h, HasDerivAt M (dM z) z)
      (low : ∀ z ∈ Ioo l h, b ≤ B z)
      (ode : ∀ z ∈ Ioo l h, dM z ≤ (q-M z)/B z+ξ)
      (rounding : before + max 0 (q-before)*min 1 ((h-l)/b) + (h-l)*ξ ≤ after)

theorem Source.est {M : ℝ → ℝ} {l h before after z : ℝ}
    (s : Source M l h before after) (start : max 0 (M l) ≤ before)
    (hz : z ∈ Icc l h) : max 0 (M z) ≤ after := by
  cases s with
  | cut bound => exact bound z hz
  | via B dM q b ξ pos xi cont der low ode r =>
    exact (transport hz pos ((le_max_left _ _).trans start) xi
      ((le_max_right _ _).trans start) cont der low ode).trans r

/-- Bounding the density and bounding the carried numerator are
distinct operations. Division by Y_min is never used on a cell
whose lower endpoint might have Y=0. -/
inductive Density (M Y Z : ℝ → ℝ) (a b before fee : ℝ) : Prop where
  | early (bound : ∀ t ∈ Ioo a b, max 0 (M (Z t))/(Y t)^2 ≤ fee)
  | from_num (u y : ℝ) (pos : 0 < y)
      (low : ∀ t ∈ Ioo a b, y ≤ Y t)
      (src : Source M (Z a) (Z b) before u)
      (rounding : u/y^2 ≤ fee)

/-- Including the small initial cell. All functions are fixed once
for the entire record. The cut position is an index of that mesh. -/
structure Path (w : ℕ) (M Y Z I : ℝ → ℝ) where
  stop : ℕ
  count : stop < nodes (right w)
  carried : ℕ → ℝ
  fee : ℕ → ℝ
  sum : ℕ → ℝ
  first : max 0 (M (Z 0)) ≤ carried 0
  initial : I 0 ≤ sum 0
  zmono : Monotone Z
  cont : ∀ i < stop, ContinuousOn I (Icc (time w i) (time w (i+1)))
  rate : ∀ i < stop, ∀ t ∈ Ioo (time w i) (time w (i+1)),
    HasDerivAt I (max 0 (M (Z t))/(Y t)^2) t
  step : ∀ i < stop, Source M (Z (time w i)) (Z (time w (i+1))) (carried i) (carried (i+1))
  area : ∀ i < stop, Density M Y Z (time w i) (time w (i+1)) (carried i) (fee i)
  rounding : ∀ i < stop, sum i+fee i*(time w (i+1)-time w i) ≤ sum (i+1)

variable {w : ℕ} {M Y Z I : ℝ → ℝ}
theorem Path.propagate (c : Path w M Y Z I) (i : ℕ) (hi : i ≤ c.stop) :
    max 0 (M (Z (time w i))) ≤ c.carried i := by
  induction i with
  | zero => simpa [time,tick] using c.first
  | succ i ih =>
    have h : i < c.stop := hi
    exact (c.step i h).est (ih h.le) (right_mem_Icc.mpr (c.zmono (strict_time w i).le))

def Path.prefixData (c : Path w M Y Z I) : Prefix w where
  cut := c.stop
  within := c.count
  integral := I
  rate := fun t => max 0 (M (Z t))/(Y t)^2
  cell := c.fee
  sum := c.sum
  init := c.initial
  cont := c.cont
  der := c.rate
  rounding := c.rounding
  bound := by
    intro i h t hx
    cases c.area i h with
    | early v => exact v t hx
    | from_num u y pos low src r =>
      have m := src.est (c.propagate i h.le) (show Z t ∈ Icc _ _ from
        ⟨c.zmono hx.1.le,c.zmono hx.2.le⟩)
      have q : y^2 ≤ Y t ^2 := pow_le_pow_left₀ pos.le (low t hx) _
      exact (div_le_div₀ ((le_max_left _ _).trans m) m (pow_pos pos 2) q).trans r

/-- A tail majorant plus the analytic total cost and two scalar
comparisons give the R1 stopping interface. -/
theorem Path.loss (c : Path w M Y Z I)
    {F W W' target scale total cap : ℝ}
    (sc : 0 ≤ scale)
    (cost : F*(W-F*W') ≤ scale*total)
    (rest : total - I (time w c.stop) ≤ cap)
    (rounded : scale*(c.sum c.stop + cap) ≤ u w)
    (value : v w ≤ F*W) (incoming : v w ≤ target) :
    Nonempty (Loss w F W W' target) := by
  have e : total ≤ I (time w c.stop) + cap := by linarith
  exact ⟨⟨c.prefixData,scale,cap,sc,cost.trans (mul_le_mul_of_nonneg_left e sc),
    rounded,value,incoming⟩⟩

/-- Derive the transport differential inequality from the two
identities for D and H, without assuming it for their difference. -/
theorem transport_derivative {D H : ℝ → ℝ} {x f v₀ u₀ A B P q ξ : ℝ}
    (fp : 0 ≤ f) (bp : 0 < B) (hp : 0 ≤ H x)
    (weight : 1/A ≤ u₀*P) (vmax : f*v₀^2 ≤ q)
    (err : u₀-1+f*(u₀^2-1)/A ≤ ξ)
    (dd : HasDerivAt D ((f*v₀^2-D x)/B) x)
    (dh : HasDerivAt H (1-u₀+f*u₀*P-f*u₀^2/A) x) :
    ∃ r, HasDerivAt (fun t => D t-H t) r x ∧ r ≤ (q-(D x-H x))/B+ξ := by
  refine ⟨_,dd.sub dh,?_⟩
  have a := div_le_div_of_nonneg_right
    (show f*v₀^2-D x ≤ q-(D x-H x) by linarith) bp.le
  have b := mul_le_mul_of_nonneg_left weight fp
  simp only [div_eq_mul_inv] at a b err ⊢
  linarith

end T4.Cell
#print axioms T4.Cell.Source.est
#print axioms T4.Cell.Path.propagate
#print axioms T4.Cell.Path.prefixData
#print axioms T4.Cell.Path.loss
#print axioms T4.Cell.transport_derivative
