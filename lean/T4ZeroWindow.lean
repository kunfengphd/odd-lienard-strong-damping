import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Set MeasureTheory
namespace T4.Oscillation
variable {shift : ℕ}

def density (shift : ℕ) (f : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ := (x^2)^(shift+j)*f x

def Orth (shift : ℕ) (X : ℝ) (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ j < n, (∫ x in (0:ℝ)..X, density shift f j x) = 0

def cut (f : ℝ → ℝ) (c : ℝ) (x : ℝ) := (c^2-x^2)*f x

theorem continuous_cut {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    Continuous (cut f c) :=
  (continuous_const.sub (continuous_id.pow 2)).mul hf

theorem orth_cut {X : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hf : Continuous f) (h : Orth shift X f (n+1)) (c : ℝ) : Orth shift X (cut f c) n := by
  intro j hj
  have hm (i : ℕ) : Continuous (density shift f i) :=
    ((continuous_id.pow 2).pow (shift+i)).mul hf
  have fun_eq : density shift (cut f c) j = fun x => c^2 * density shift f j x - density shift f (j+1) x := by
    funext x
    unfold cut density
    rw [← Nat.add_assoc shift j 1, pow_succ (x^2) (shift+j)]
    ring
  have hh : Continuous (fun x => c^2 * density shift f j x) :=
    continuous_const.mul (hm j)
  rw [fun_eq, intervalIntegral.integral_sub (f:=fun x => c^2 * density shift f j x)
    (g:=density shift f (j+1)) (hh.intervalIntegrable 0 X)
    ((hm (j+1)).intervalIntegrable 0 X), intervalIntegral.integral_const_mul,
    h j (by omega), h (j+1) (by omega)]
  ring

theorem negative_prefix {f : ℝ → ℝ} (hf : Continuous f) (hn : f 0 < 0) :
    ∃ δ > 0, ∀ x : ℝ, 0 ≤ x → x < δ → f x < 0 := by
  obtain ⟨δ, hd, ht⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x:=0))
    (-f 0) (by linarith)
  refine ⟨δ,hd,?_⟩
  intro x hx h
  have hw := ht (x:=x) (by simpa [Real.dist_eq,abs_of_nonneg hx] using h)
  rw [Real.dist_eq,abs_lt] at hw
  linarith

theorem has_positive {X : ℝ} {f : ℝ → ℝ} {n : ℕ} (hX : 0 < X)
    (hf : Continuous f) (hn : f 0 < 0) (ho : Orth shift X f (n+1)) :
    ∃ y ∈ Ioc (0:ℝ) X, 0 < f y := by
  by_contra! h
  obtain ⟨δ,hd,hδ⟩ := negative_prefix hf hn
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hX hd)
  have hc : Continuous (density shift f 0) :=
    ((continuous_id.pow 2).pow (shift+0)).mul hf
  have hh : (∫ x in (0:ℝ)..X, density shift f 0 x) < ∫ _x in (0:ℝ)..X, (0:ℝ) := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hX hc.continuousOn continuousOn_const
    · intro y hy
      simpa [density] using mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg y) shift) (h y hy)
    · refine ⟨x,⟨hx.le, (lt_min_iff.mp hx').1.le⟩,?_⟩
      simpa [density] using mul_neg_of_pos_of_neg (pow_pos (pow_pos hx 2) shift) (hδ x hx.le (lt_min_iff.mp hx').2)
  rw [ho 0 (by omega)] at hh
  simp at hh

def positive (X : ℝ) (f : ℝ → ℝ) := {y : ℝ | y ∈ Ioc 0 X ∧ 0 < f y}

def edge (X : ℝ) (f : ℝ → ℝ) := sInf (positive X f)

structure Window (shift : ℕ) (X : ℝ) (f : ℝ → ℝ) (n : ℕ) : Prop where
  hx : 0 < X
  hf : Continuous f
  hn : f 0 < 0
  ho : Orth shift X f n

variable {X : ℝ} {f : ℝ → ℝ} {n : ℕ}

theorem pos_ne (h : Window shift X f (n+1)) : (positive X f).Nonempty :=
  has_positive h.hx h.hf h.hn h.ho

theorem edge_pos (h : Window shift X f (n+1)) : 0 < edge X f := by
  obtain ⟨δ,hd,hδ⟩ := negative_prefix h.hf h.hn
  apply hd.trans_le
  apply le_csInf (pos_ne h)
  intro y hy
  exact le_of_not_gt (fun hy' => (hδ y hy.1.1.le hy').not_ge hy.2.le)

theorem go (h : Window shift X f (n+1)) : Window shift X (cut f (edge X f)) n := by
  refine ⟨h.hx,continuous_cut h.hf _,?_,orth_cut h.hf h.ho _⟩
  unfold cut
  rw [sq (0:ℝ),mul_zero,sub_zero]
  exact mul_neg_of_pos_of_neg (pow_pos (edge_pos h) 2) h.hn

theorem on_right {y : ℝ} (hy : y ∈ positive X (cut f (edge X f))) :
    edge X f < y := by
  have hb : BddBelow (positive X f) := ⟨0, fun _ h => h.1.1.le⟩
  have hh : 0 < ((edge X f)^2-y^2)*f y := hy.2
  by_contra! he
  have hp : 0 < (edge X f)^2-y^2 := by
    have hm : 0 ≤ (edge X f)^2-y^2 := by nlinarith [hy.1.1]
    exact lt_of_le_of_ne hm (by intro hz; rw [← hz,zero_mul] at hh; exact lt_irrefl _ hh)
  have hf : 0 < f y := pos_of_mul_pos_right hh hp.le
  have hr : edge X f ≤ y := csInf_le hb (show y ∈ positive X f from ⟨hy.1,hf⟩)
  rw [le_antisymm he hr] at hp
  simp at hp

theorem edge_mono (h : Window shift X f (n+2)) :
    edge X f ≤ edge X (cut f (edge X f)) :=
  le_csInf (pos_ne (go h)) (fun _ hy => (on_right hy).le)

theorem prior (h : Window shift X f (n+1)) {y : ℝ}
    (hy : y ∈ positive X (cut f (edge X f))) :
    ∃ x ∈ positive X f, x < y :=
  exists_lt_of_csInf_lt (pos_ne h) (on_right hy)

theorem cut_neg {c x : ℝ} (hc : 0 < c) (h : c < x) (hp : 0 < cut f c x) :
    f x < 0 := by
  have hn : c^2 - x^2 < 0 := by nlinarith
  exact lt_of_not_ge (fun hh => hp.not_ge (mul_nonpos_of_nonpos_of_nonneg hn.le hh))

theorem cut_pos {c x : ℝ} (hc : 0 < c) (h : c < x) (hp : cut f c x < 0) :
    0 < f x := by
  have hn : c^2 - x^2 < 0 := by nlinarith
  exact lt_of_not_ge (fun hh => hp.not_ge (mul_nonneg_of_nonpos_of_nonpos hn.le hh))

/-- The four moment cancellations give five alternating subintervals.
    The terminal positive point need not be the endpoint of the support. -/
theorem five_turns (h : Window shift X f 4)
    (tail : ∀ x ∈ Ioc (0:ℝ) X, f x < 0 → ∃ y ∈ Ioc x X, 0 < f y) :
    ∃ a b c d e : ℝ, 0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<e ∧ e≤X ∧
      f 0 < 0 ∧ 0 < f a ∧ f b < 0 ∧ 0 < f c ∧ f d < 0 ∧ 0 < f e := by
  have h₁ := go h
  have h₂ := go h₁
  have h₃ := go h₂
  obtain ⟨d,hd⟩ := pos_ne h₃
  obtain ⟨c,hc,hcd⟩ := prior h₂ hd
  obtain ⟨b,hb,hbc⟩ := prior h₁ hc
  obtain ⟨a,ha,hab⟩ := prior h hb
  have fb := cut_neg (edge_pos h) (on_right hb) hb.2
  have fc₁ := cut_neg (edge_pos h₁) (on_right hc) hc.2
  have fc := cut_pos (edge_pos h) ((on_right hb).trans hbc) fc₁
  have fd₂ := cut_neg (edge_pos h₂) (on_right hd) hd.2
  have fd₁ := cut_pos (edge_pos h₁) ((on_right hc).trans hcd) fd₂
  have fd := cut_neg (edge_pos h) ((on_right hb).trans (hbc.trans hcd)) fd₁
  obtain ⟨e,he,fe⟩ := tail d hd.1 fd
  exact ⟨a,b,c,d,e,ha.1.1,hab,hbc,hcd,he.1,he.2,h.hn,ha.2,fb,fc,fd,fe⟩

def moment (shift : ℕ) (X : ℝ) (g : ℝ → ℝ) (j : ℕ) := ∫ x in (0:ℝ)..X, density shift g j x

/-- Equal moments of two continuous weights give the required orthogonality.
    Both weights are integrated over their common extended support. -/
theorem orth_diff {n : ℕ} {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (c : ℝ) (heq : ∀ j < n, moment shift X v j = c * moment shift X u j) :
    Orth shift X (fun x => v x - c*u x) n := by
  intro j hj
  have hm : Continuous (density shift v j) := ((continuous_id.pow 2).pow (shift+j)).mul hv
  have hk : Continuous (density shift u j) := ((continuous_id.pow 2).pow (shift+j)).mul hu
  have he : Continuous (fun x => c*density shift u j x) := continuous_const.mul hk
  have eq : density shift (fun x => v x - c*u x) j =
      fun x => density shift v j x - c*density shift u j x := by
    funext x
    unfold density
    ring
  rw [eq, intervalIntegral.integral_sub (f:=density shift v j) (g:=fun x => c*density shift u j x)
    (hm.intervalIntegrable 0 X) (he.intervalIntegrable 0 X),
    intervalIntegral.integral_const_mul]
  exact sub_eq_zero.mpr (heq j hj)

theorem paired_turns {u v : ℝ → ℝ} (hX : 0 < X)
    (hu : Continuous u) (hv : Continuous v) (q : ℝ)
    (heq : ∀ j < 4, moment shift X v j = q * moment shift X u j)
    (init : v 0 < q*u 0)
    (tail : ∀ x ∈ Ioc (0:ℝ) X, v x < q*u x → ∃ y ∈ Ioc x X, q*u y < v y) :
    ∃ a b c d e : ℝ, 0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<e ∧ e≤X ∧
      v 0 < q*u 0 ∧ q*u a < v a ∧ v b < q*u b ∧ q*u c < v c ∧ v d < q*u d ∧ q*u e < v e := by
  have hw : Window shift X (fun x => v x - q*u x) 4 :=
    ⟨hX, hv.sub (continuous_const.mul hu),sub_neg.mpr init,orth_diff hu hv q heq⟩
  have ht : ∀ x ∈ Ioc (0:ℝ) X, v x - q*u x < 0 →
      ∃ y ∈ Ioc x X, 0 < v y - q*u y := by
    simpa only [sub_neg,sub_pos] using tail
  simpa only [sub_neg,sub_pos] using five_turns hw ht

end T4.Oscillation
#print axioms T4.Oscillation.orth_cut
#print axioms T4.Oscillation.has_positive
#print axioms T4.Oscillation.five_turns
#print axioms T4.Oscillation.orth_diff
#print axioms T4.Oscillation.paired_turns
