import T4ZZZStep

noncomputable section
open Set Filter
namespace T4.Cell

/-- For the argument in the decreasing phase use R=D+cJ instead of
differentiating max(0,D). This solution starts at max(0,D(a)). -/
theorem positive_majorant {R v B : ℝ → ℝ} {a t f : ℝ}
    (at₀ : a ≤ t) (fp : 0 ≤ f) (init : 0 ≤ R a) (c : ContinuousOn R (Icc a t))
    (d : ∀ x ∈ Ioo a t, HasDerivAt R ((f*(v x)^2-R x)/B x) x)
    (b : ∀ x ∈ Ioo a t, 0 < B x) : 0 ≤ R t := by
  have h := last_barrier (M:=fun x => -R x)
    (dM:=fun x => -((f*(v x)^2-R x)/B x)) (s:=0) (u:=0)
    at₀ c.neg (neg_nonpos.mpr init) le_rfl
    (fun x hx => (d x hx).neg) (by
      intro x hx neg
      have q := mul_nonneg fp (sq_nonneg (v x))
      exact neg_nonpos.mpr (div_nonneg (by linarith) (b x hx).le))
  linarith

/-- Tail estimate on every finite interval, with I an analytic primitive
of the loss density. It suffices that wB is nonincreasing and wv does
not exceed its value at the cut. -/
theorem tail {I w B v D J M g : ℝ → ℝ} {a b f : ℝ}
    (ab : a ≤ b) (fp : 0 ≤ f)
    (cI : ContinuousOn I (Icc a b)) (cD : ContinuousOn D (Icc a b))
    (cJ : ContinuousOn J (Icc a b))
    (cB : ContinuousOn (fun x => w x*B x) (Icc a b))
    (wp : ∀ x ∈ Icc a b, 0 ≤ w x)
    (bp : ∀ x ∈ Icc a b, 0 < B x)
    (jp : ∀ x ∈ Icc a b, 0 < J x)
    (jv : ∀ x ∈ Icc a b, J x = B x*v x)
    (md : ∀ x ∈ Ioo a b, M x ≤ D x)
    (wv : ∀ x ∈ Ioo a b, w x*v x ≤ w a*v a)
    (dI : ∀ x ∈ Ioo a b, HasDerivAt I (w x*max 0 (M x)) x)
    (dD : ∀ x ∈ Ioo a b, HasDerivAt D ((f*(v x)^2-D x)/B x) x)
    (dJ : ∀ x ∈ Ioo a b, HasDerivAt J (-v x) x)
    (dB : ∀ x ∈ Ioo a b, HasDerivAt (fun y => w y*B y) (g x) x)
    (gn : ∀ x ∈ Ioo a b, g x ≤ 0) :
    I b - I a ≤ w a*B a*(f*(v a)^2+max 0 (D a)) := by
  have ha := left_mem_Icc.mpr ab
  have hb := right_mem_Icc.mpr ab
  have vp : ∀ x ∈ Icc a b, 0 < v x := by
    intro x hx
    have j := jp x hx
    rw [jv x hx] at j
    exact pos_of_mul_pos_right j (bp x hx).le
  let c := (max 0 (D a)-D a)/J a
  have cp : 0 ≤ c := div_nonneg (sub_nonneg.mpr (le_max_right _ _)) (jp a ha).le
  let R := fun x => D x + c*J x
  have ra : R a = max 0 (D a) := by
    unfold R c
    rw [div_mul_cancel₀ _ (jp a ha).ne']
    ring
  have cr : ContinuousOn R (Icc a b) := cD.add (continuousOn_const.mul cJ)
  have dr : ∀ x ∈ Ioo a b, HasDerivAt R ((f*(v x)^2-R x)/B x) x := by
    intro x hx
    have z := Ioo_subset_Icc_self hx
    have r := (dD x hx).add ((dJ x hx).const_mul c)
    have hb' := (bp x z).ne'
    have eq : (f*(v x)^2 - R x)/B x = (f*(v x)^2-D x)/B x + c * (-v x) := by
      unfold R
      rw [jv x z]
      field_simp
      ring
    rw [eq]
    exact r
  have rp : ∀ x ∈ Icc a b, 0 ≤ R x := by
    intro x hx
    have sub : Ioo a x ⊆ Ioo a b := Ioo_subset_Ioo le_rfl hx.2
    exact positive_majorant hx.1 fp (ra.symm ▸ le_max_left _ _)
      (cr.mono (Icc_subset_Icc le_rfl hx.2))
      (fun y hy => dr y (sub hy)) (fun y hy => bp y (Ioo_subset_Icc_self (sub hy)))
  let C := f*(w a*v a)
  have cpos : 0 ≤ C := mul_nonneg fp (mul_nonneg (wp a ha) (vp a ha).le)
  let G := fun y => I y + (w y*B y)*R y + C*J y
  have cg : ContinuousOn G (Icc a b) := (cI.add (cB.mul cr)).add (continuousOn_const.mul cJ)
  have anti : AntitoneOn G (Icc a b) := by
    have h : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt G d x ∧ d ≤ 0 := by
      intro x hx
      have z := Ioo_subset_Icc_self hx
      refine ⟨_,((dI x hx).add ((dB x hx).mul (dr x hx))).add
        ((dJ x hx).const_mul C),?_⟩
      have mr : max 0 (M x) ≤ R x := max_le (rp x z)
        ((md x hx).trans (le_add_of_nonneg_right (mul_nonneg cp (jp x z).le)))
      have cancel : (w x*B x)*((f*(v x)^2-R x)/B x) = w x*(f*(v x)^2-R x) := by
        have hn := (bp x z).ne'
        field_simp
      change w x*max 0 (M x) + (g x*R x+(w x*B x)*((f*(v x)^2-R x)/B x)) + C*(-v x) ≤ 0
      rw [cancel]
      unfold C
      linarith [mul_le_mul_of_nonneg_left mr (wp x z),
        mul_nonpos_of_nonpos_of_nonneg (gn x hx) (rp x z),
        mul_le_mul_of_nonneg_left (wv x hx) (mul_nonneg fp (vp x z).le)]
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) cg
    · rw [interior_Icc]
      intro x hx
      obtain ⟨d,hd,_⟩ := h x hx
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨d,hd,q⟩ := h x hx
      exact hd.deriv.trans_le q
  have hg := anti ha hb ab
  unfold G at hg
  have e : C*J a = w a*B a*(f*(v a)^2) := by
    rw [jv a ha]
    unfold C
    ring
  rw [ra,e] at hg
  linarith [mul_nonneg (mul_nonneg (wp b hb) (bp b hb).le) (rp b hb),
    mul_nonneg cpos (jp b hb).le]

theorem tail_limit {I : ℝ → ℝ} {a T L : ℝ}
    (finite : ∀ b ≥ a, I b - I a ≤ T) (lim : Tendsto I atTop (nhds L)) :
    L - I a ≤ T :=
  le_of_tendsto (lim.sub_const (I a)) (eventually_atTop.2 ⟨a,finite⟩)

end T4.Cell
#print axioms T4.Cell.positive_majorant
#print axioms T4.Cell.tail
#print axioms T4.Cell.tail_limit
