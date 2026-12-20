import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Set Filter Topology
namespace T4.Speed

/-- The same equation governs r=A/h and r=-B/h.
The two signs use disjoint branches of the decreasing map r ↦ 1/r-r. -/
theorem ratio_mono {r k : ℝ → ℝ} {H : ℝ}
    (c : ContinuousOn r (Icc 0 H))
    (base : ∀ y ∈ Icc 0 H, r 0 ≤ r y)
    (sign : ∀ x ∈ Ioc 0 H, ∀ y ∈ Ioc 0 H, 0 < r x * r y)
    (inc : MonotoneOn k (Icc 0 H))
    (ode : ∀ t ∈ Ioo 0 H,
      HasDerivAt r ((1/r t - r t + k t)/t) t) :
    MonotoneOn r (Icc 0 H) := by
  intro x hx y hy xy
  by_contra! bad
  have sub : Icc 0 y ⊆ Icc (0:ℝ) H := Icc_subset_Icc le_rfl hy.2
  obtain ⟨t,ht,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hy.1) (c.mono sub)
  have big : r y < r t := bad.trans_le (top (show x ∈ Icc 0 y from ⟨hx.1,xy⟩))
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
    intro eq
    rw [← eq] at big
    exact not_lt_of_ge (base y hy) big)
  have ty : t < y := lt_of_le_of_ne ht.2 (by intro eq; exact big.ne (congrArg r eq.symm))
  have localMax : IsLocalMax r t := top.isLocalMax (Icc_mem_nhds ht0 ty)
  have dt := localMax.hasDerivAt_eq_zero (ode t ⟨ht0,ty.trans_le hy.2⟩)
  have z : 1 / r t - r t + k t = 0 := (div_eq_zero_iff.mp dt).resolve_right ht0.ne'
  obtain ⟨u,hu,mv⟩ := exists_hasDerivAt_eq_slope r
    (fun u => (1/r u-r u+k u)/u) ty (c.mono (Icc_subset_Icc ht0.le hy.2))
    (fun u h => ode u ⟨ht0.trans h.1,h.2.trans_le hy.2⟩)
  have up := ht0.trans hu.1
  have uy := (hu.2.trans_le hy.2).le
  have st := sign t ⟨ht0,ht.2.trans hy.2⟩ u ⟨up,uy⟩
  have ru : r u ≤ r t := top (show u ∈ Icc 0 y from ⟨up.le,hu.2.le⟩)
  have ri : 1/r t ≤ 1/r u := by
    have h₁ : r t ≠ 0 := left_ne_zero_of_mul st.ne'
    have h₂ : r u ≠ 0 := right_ne_zero_of_mul st.ne'
    have e : 1/r u - 1/r t = (r t-r u)/(r t*r u) := by field_simp
    exact sub_nonneg.mp (e.symm ▸ (div_nonneg (sub_nonneg.mpr ru) st.le) :
      0 ≤ 1/r u - 1/r t)
  have ki : k t ≤ k u := inc (sub ht) ⟨up.le,uy⟩ hu.1.le
  have h : 0 ≤ (1/r u-r u+k u)/u := div_nonneg (by linarith) up.le
  exact not_lt_of_ge (mv ▸ h) (div_neg_of_neg_of_pos (sub_neg.mpr big) (sub_pos.mpr ty))

def grow (h w a : ℝ) := a*(1-w/(h+a))

theorem safe_grow {x y h H d w : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y)
    (h0 : 0 < h) (hH : h ≤ H) (d0 : 0 ≤ d) (dw : d ≤ w) (wh : w ≤ h) :
    grow h w x ≤ grow H d y := by
  have pos := add_pos_of_pos_of_nonneg h0 x0
  have h₁ := div_le_div₀ (d0.trans dw) dw pos (add_le_add hH xy)
  have q : w/(h+x) ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  exact mul_le_mul xy (sub_le_sub_left h₁ 1) (sub_nonneg.mpr q) (x0.trans xy)

/-- MVT estimate at a cell touching or away from the singular initial point.
The first endpoint need not have a derivative. -/
theorem bounds {F v : ℝ → ℝ} {l h : ℝ}
    (lh : l < h) (cf : ContinuousOn F (Icc l h))
    (df : ∀ x ∈ Ioo l h, HasDerivAt F (v x) x)
    (a b : ℝ) (v₀ : ∀ x ∈ Ioo l h, a ≤ v x)
    (v₁ : ∀ x ∈ Ioo l h, v x ≤ b) :
    a*(h-l) ≤ F h - F l ∧ F h - F l ≤ b*(h-l) := by
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope F v lh cf df
  have hw := sub_pos.mpr lh
  exact ⟨(le_div_iff₀ hw).mp ((v₀ u hu).trans_eq e),
    (div_le_iff₀ hw).mp (e.symm.trans_le (v₁ u hu))⟩

/-- Exact A-h recurrence from the transformed speed law. At the first
point Lean sets 0/0=0, implementing the separate first-step bound. -/
theorem rising {a z : ℝ → ℝ} {l h : ℝ}
    (l0 : 0 ≤ l) (lh : l < h)
    (ca : ContinuousOn (fun x => a x-z x) (Icc l h))
    (da : ∀ x ∈ Ioo l h, HasDerivAt (fun t => a t-z t) (-(a x/(x+a x))) x)
    (pos : ∀ x ∈ Icc l h, 0 ≤ a x)
    (ratio : MonotoneOn (fun x => a x/(x+a x)) (Icc l h)) :
    grow h (h-l) (a l + (z h-z l)) ≤ a h ∧
      a h ≤ (z h-z l) + grow l (h-l) (a l) := by
  have p := pos l (left_mem_Icc.mpr lh.le)
  have q := pos h (right_mem_Icc.mpr lh.le)
  have hh := l0.trans_lt lh
  obtain ⟨b,c⟩ := bounds lh ca da (-(a h/(h+a h))) (-(a l/(l+a l)))
    (fun _ hx => neg_le_neg (ratio (Ioo_subset_Icc_self hx)
      (right_mem_Icc.mpr lh.le) hx.2.le))
    (fun _ hx => neg_le_neg (ratio (left_mem_Icc.mpr lh.le)
      (Ioo_subset_Icc_self hx) hx.1.le))
  have n := mul_nonneg (div_nonneg p (add_nonneg l0 p)) (sub_nonneg.mpr lh.le)
  have inc : a h ≤ a l + (z h-z l) := by linarith
  have f : a h/(h+a h) ≤ (a l + (z h-z l))/(h+(a l+(z h-z l))) := by
    rw [div_le_div_iff₀ (by linarith : 0<h+a h) (by linarith : 0<h+(a l+(z h-z l)))]
    nlinarith [mul_le_mul_of_nonneg_left inc hh.le]
  have t := mul_le_mul_of_nonneg_right f (sub_nonneg.mpr lh.le)
  constructor <;> unfold grow <;> simp only [div_eq_mul_inv] at * <;> linarith


/-- The upper and lower secants on the B branch. -/
theorem falling {B z : ℝ → ℝ} {l h : ℝ}
    (lh : l < h)
    (cb : ContinuousOn (fun x => B x+z x) (Icc l h))
    (db : ∀ x ∈ Ioo l h, HasDerivAt (fun t => B t+z t) (x/B x) x)
    (ratio : MonotoneOn (fun x => x/B x) (Icc l h)) :
    B l + (h-l)*(l/B l) - (z h-z l) ≤ B h ∧
    B h ≤ B l - (z h-z l) + (h-l)*(h/B h) := by
  obtain ⟨a,b⟩ := bounds lh cb db (l/B l) (h/B h)
    (fun _ hx => ratio (left_mem_Icc.mpr lh.le) (Ioo_subset_Icc_self hx) hx.1.le)
    (fun _ hx => ratio (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr lh.le) hx.2.le)
  constructor <;> linarith

/-- A nonnegative trial upper bound for the positive quadratic root.
The linear coefficient may have either sign. -/
theorem upperB {x r u v : ℝ} (xp : 0 < x) (rp : 0 < r) (vp : 0 ≤ v)
    (step : x ≤ u + v/x) (sup : v ≤ r*(r-u)) : x ≤ r := by
  have h₁ := (le_div_iff₀ xp).mp (show x-u ≤ v/x by linarith)
  have h₂ : 0 ≤ r-u := nonneg_of_mul_nonneg_right (vp.trans sup) rp
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < x+(r-u) by positivity)]

/-- The optional lower B update is monotone only above its cutoff. -/
theorem lowerB {x r v : ℝ} (rp : 0 < r) (rx : r ≤ x) (cut : v ≤ r*r) :
    r + v/r ≤ x + v/x := by
  have xp := rp.trans_le rx
  have a : 0 ≤ (x-r)*(x*r-v) :=
    mul_nonneg (sub_nonneg.mpr rx)
      (sub_nonneg.mpr (cut.trans (mul_le_mul_of_nonneg_right rx rp.le)))
  field_simp
  nlinarith

theorem grow_lower {x y h H d w : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y)
    (h0 : 0 < h) (hH : h ≤ H) (d0 : 0 ≤ d) (dw : d ≤ w) (dH : d ≤ H) :
    max 0 (grow h w x) ≤ grow H d y := by
  have pos := add_pos_of_pos_of_nonneg h0 x0
  have h₁ := div_le_div₀ (d0.trans dw) dw pos (add_le_add hH xy)
  have h₂ : d/(H+y) ≤ 1 := (div_le_iff₀ (by linarith : 0 < H+y)).mpr (by linarith)
  unfold grow
  exact max_le (mul_nonneg (x0.trans xy) (sub_nonneg.mpr h₂))
    ((mul_le_mul_of_nonneg_left (sub_le_sub_left h₁ 1) x0).trans
      (mul_le_mul_of_nonneg_right xy (sub_nonneg.mpr h₂)))

/-- Exact-to-enclosed step for both a bounds. The first cell is split
off before dividing by a possible zero left height. -/
theorem encloseA {a₀ a₁ dz l h lo hi b B L H w W : ℝ}
    (p : 0 ≤ lo) (al : lo ≤ a₀) (au : a₀ ≤ hi)
    (bp : 0 ≤ b) (bl : b ≤ dz) (bu : dz ≤ B)
    (l₀ : 0 ≤ l) (lh : l < h) (lp : 0 < L) (ll : L ≤ h) (hh : l ≤ H)
    (wp : 0 ≤ w) (wl : w ≤ h-l) (wu : h-l ≤ W)
    (mesh : l = 0 ∧ a₀ = 0 ∨ h-l ≤ l)
    (le : grow h (h-l) (a₀+dz) ≤ a₁)
    (ge : a₁ ≤ dz + grow l (h-l) a₀) :
    max 0 (grow L W (lo+b)) ≤ a₁ ∧
      a₁ ≤ if l = 0 then B else B + grow H w hi := by
  refine ⟨(grow_lower (add_nonneg p bp) (add_le_add al bl) lp ll
    (sub_nonneg.mpr lh.le) wu (by linarith)).trans le, ?_⟩
  split
  · rename_i z
    have aa : a₀ = 0 := by rcases mesh with h|h; exact h.2; linarith
    simp [aa,grow] at ge
    exact ge.trans bu
  · rename_i nz
    have short := mesh.resolve_left (fun h => nz h.1)
    exact ge.trans (add_le_add bu
      (safe_grow (p.trans al) au (lt_of_le_of_ne l₀ (Ne.symm nz)) hh wp wl short))


end T4.Speed
#print axioms T4.Speed.ratio_mono
#print axioms T4.Speed.safe_grow
#print axioms T4.Speed.bounds
#print axioms T4.Speed.rising

#print axioms T4.Speed.falling
#print axioms T4.Speed.upperB
#print axioms T4.Speed.lowerB
#print axioms T4.Speed.grow_lower
#print axioms T4.Speed.encloseA
