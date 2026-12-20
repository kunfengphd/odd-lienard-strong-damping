import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

noncomputable section
open Set
namespace T4.Contacts

variable {f : ℝ → ℝ} {a b x y : ℝ}

theorem down_left (hf : Continuous f) (hd : Continuous (deriv f))
    (hxy : x < y) (hy : deriv f y < 0) : ∃ z ∈ Ioo x y, f y < f z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt hd (continuous_const (y := (0:ℝ)))) y hy
  obtain ⟨z,hz,hzy⟩ := exists_between (show max x (y-ε) < y by
    exact max_lt hxy (by linarith))
  have h := max_lt_iff.mp hz
  refine ⟨z,⟨h.1,hzy⟩,?_⟩
  have anti : StrictAntiOn f (Icc z y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc z y) hf.continuousOn
    rw [interior_Icc]
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [h.2,ht.1,ht.2]
  exact anti (left_mem_Icc.mpr hzy.le) (right_mem_Icc.mpr hzy.le) hzy

theorem up_right (hf : Continuous f) (hd : Continuous (deriv f))
    (hxy : x < y) (hx : 0 < deriv f x) : ∃ z ∈ Ioo x y, f x < f z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (continuous_const (y := (0:ℝ))) hd) x hx
  obtain ⟨z,hxz,hz⟩ := exists_between (show x < min y (x+ε) by
    exact lt_min hxy (by linarith))
  have h := lt_min_iff.mp hz
  refine ⟨z,⟨hxz,h.1⟩,?_⟩
  have mono : StrictMonoOn f (Icc x z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc x z) hf.continuousOn
    rw [interior_Icc]
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [h.2,ht.1,ht.2]
  exact mono (left_mem_Icc.mpr hxz.le) (right_mem_Icc.mpr hxz.le) hxz

theorem cross (hf : Continuous f) (hd : Continuous (deriv f))
    (hxy : x < y) (hx : f x < 0) (hy : 0 ≤ f y) :
    ∃ z ∈ Ioc x y, f z = 0 ∧ 0 ≤ deriv f z := by
  let S := Icc x y ∩ {t | f t = 0}
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc hxy.le hf.continuousOn
    (show (0:ℝ) ∈ Icc (f x) (f y) from ⟨hx.le,hy⟩)
  obtain ⟨z,hz,hmin⟩ := hc.exists_isLeast ⟨u,hu,hu'⟩
  have hz' : f z = 0 := hz.2
  have hxz : x < z := lt_of_le_of_ne hz.1.1 (by intro e; rw [e,hz'] at hx; exact lt_irrefl _ hx)
  refine ⟨z,⟨hxz,hz.1.2⟩,hz',?_⟩
  by_contra! h
  obtain ⟨v,hv,hv'⟩ := down_left hf hd hxz h
  rw [hz'] at hv'
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hv.1.le hf.continuousOn
    (show (0:ℝ) ∈ Icc (f x) (f v) from ⟨hx.le,hv'.le⟩)
  have hwz : w < z := lt_of_le_of_lt hw.2 hv.2
  exact hwz.not_ge (hmin (show w ∈ S from ⟨⟨hw.1,hwz.le.trans hz.1.2⟩,hw'⟩))

structure Window (f : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : Continuous f
  smooth : Continuous (deriv f)
  left : ∀ x, f x = 0 → x ≤ a → 0 < deriv f x
  right : ∀ x, f x = 0 → b ≤ x → deriv f x < 0
  bend : ∀ x ∈ Ioo a b, deriv (deriv f) x < 0

theorem Window.anti (h : Window f a b) : StrictAntiOn (deriv f) (Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc a b) h.smooth.continuousOn
  rw [interior_Icc]
  exact h.bend

theorem Window.ordered (h : Window f a b) (hx : f x = 0) (hy : f y = 0)
    (hxy : x < y) (hd : deriv f x ≤ 0) : deriv f y < 0 := by
  have ha : a < x := lt_of_not_ge fun hx' => (h.left _ hx hx').not_ge hd
  by_cases hb : b ≤ y
  · exact h.right _ hy hb
  · have hyb := (lt_of_not_ge hb).le
    exact lt_of_lt_of_le (h.anti ⟨ha.le,hxy.le.trans hyb⟩ ⟨ha.le.trans hxy.le,hyb⟩ hxy) hd

theorem Window.pair (h : Window f a b) (hx : f x = 0) (hy : f y = 0)
    (hxy : x < y) : 0 < deriv f x ∧ deriv f y < 0 := by
  have hc := h.cont
  have hn : Continuous (fun t => -f t) := hc.neg
  have hd : Continuous (deriv (fun t => -f t)) := by
    change Continuous (deriv (-f))
    rw [deriv.neg']
    exact h.smooth.neg
  constructor
  · by_contra! he
    have hz : ∃ z ∈ Ioo x y, f z < 0 := by
      rcases he.lt_or_eq with hneg|heq
      · obtain ⟨z,hz,hz'⟩ := up_right hn hd hxy (by simpa only [deriv.fun_neg,neg_pos] using hneg)
        exact ⟨z,hz,by simpa only [hx,neg_zero,neg_pos] using hz'⟩
      · have ha : a < x := lt_of_not_ge fun ha => (h.left _ hx ha).ne heq.symm
        have hb : x < b := lt_of_not_ge fun hb => (h.right _ hx hb).ne heq
        obtain ⟨z,hxz,hz⟩ := exists_between (lt_min hxy hb)
        have hz' := lt_min_iff.mp hz
        have ha' : StrictAntiOn f (Icc x z) := by
          apply strictAntiOn_of_deriv_neg (convex_Icc x z) hc.continuousOn
          rw [interior_Icc]
          intro t ht
          exact (h.anti ⟨ha.le,hb.le⟩ ⟨ha.le.trans ht.1.le,(ht.2.trans hz'.2).le⟩ ht.1).trans_eq heq
        exact ⟨z,⟨hxz,hz'.1⟩,(ha' (left_mem_Icc.mpr hxz.le) (right_mem_Icc.mpr hxz.le) hxz).trans_eq hx⟩
    obtain ⟨z,hz,hz'⟩ := hz
    obtain ⟨v,hv,he',hd'⟩ := cross hc h.smooth hz.2 hz' hy.ge
    exact (h.ordered hx he' (hz.1.trans hv.1) he).not_ge hd'
  · by_contra! he
    have pos : ∀ t < y, f t = 0 → 0 < deriv f t := by
      intro t ht h0
      exact lt_of_not_ge fun hd' => (h.ordered h0 hy ht hd').not_ge he
    obtain ⟨z,hz,hz'⟩ := up_right hc h.smooth hxy (pos x hxy hx)
    rw [hx] at hz'
    have hs : ∃ s ∈ Ioo z y, f s < 0 := by
      rcases he.lt_or_eq with hpos|heq
      · obtain ⟨s,hs,hs'⟩ := down_left hn hd hz.2 (by simpa only [deriv.fun_neg,neg_lt_zero] using hpos)
        exact ⟨s,hs,by simpa only [hy,neg_zero,neg_pos] using hs'⟩
      · have ha : a < y := lt_of_not_ge fun ha => (h.left _ hy ha).ne heq
        have hb : y < b := lt_of_not_ge fun hb => (h.right _ hy hb).ne heq.symm
        obtain ⟨s,hs,hsy⟩ := exists_between (max_lt hz.2 ha)
        have hs' := max_lt_iff.mp hs
        have ha' : StrictMonoOn f (Icc s y) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc s y) hc.continuousOn
          rw [interior_Icc]
          intro t ht
          exact heq.trans_lt (h.anti ⟨(hs'.2.trans ht.1).le,ht.2.le.trans hb.le⟩ ⟨ha.le,hb.le⟩ ht.2)
        exact ⟨s,⟨hs'.1,hsy⟩,(ha' (left_mem_Icc.mpr hsy.le) (right_mem_Icc.mpr hsy.le) hsy).trans_eq hy⟩
    obtain ⟨s,hs,hs'⟩ := hs
    obtain ⟨v,hv,hv',hd'⟩ := cross hn hd hs.1 (neg_lt_zero.mpr hz') (neg_nonneg.mpr hs'.le)
    simp only [deriv.fun_neg,neg_nonneg] at hd'
    exact (pos v (hv.2.trans_lt hs.2) (neg_eq_zero.mp hv')).not_ge hd'

theorem Window.no_three (h : Window f a b) {z : ℝ} (hx : f x = 0) (hy : f y = 0)
    (hz : f z = 0) (hxy : x < y) (hyz : y < z) : False :=
  (h.pair hx hy hxy).2.not_ge (h.pair hy hz hyz).1.le

theorem Window.tangent (h : Window f a b) (hx : f x = 0) (hd : deriv f x = 0) :
    deriv (deriv f) x < 0 ∧ ∀ y, f y = 0 → y = x := by
  have ha : a < x := lt_of_not_ge fun ha => (h.left _ hx ha).ne hd.symm
  have hb : x < b := lt_of_not_ge fun hb => (h.right _ hx hb).ne hd
  refine ⟨h.bend x ⟨ha,hb⟩,?_⟩
  intro t ht
  rcases lt_trichotomy t x with h1|h1|h1
  · exact False.elim ((h.pair ht hx h1).2.ne hd)
  · exact h1
  · exact False.elim ((h.pair hx ht h1).1.ne hd.symm)

end T4.Contacts
#print axioms T4.Contacts.cross
#print axioms T4.Contacts.Window.ordered
#print axioms T4.Contacts.Window.pair
#print axioms T4.Contacts.Window.no_three
#print axioms T4.Contacts.Window.tangent
