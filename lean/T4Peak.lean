import T4Contacts
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.Ring

open Set
noncomputable section
namespace T4.Peak

variable {f : ℝ → ℝ} {a b x y z : ℝ}

/-- A function whose zeros in a window are all downward crossings
    has at most one such zero. Only continuity on the window is needed
    in the application after extending the endpoint jets. -/
theorem descending (hf : Continuous f) (hd : Continuous (deriv f))
    (hs : ∀ t ∈ Ioo a b, f t = 0 → deriv f t < 0)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (fx : f x = 0) (fy : f y = 0) (lt : x < y) : False := by
  have hn : Continuous (fun t => -f t) := hf.neg
  have hd' : Continuous (deriv (fun t => -f t)) := by
    change Continuous (deriv (-f))
    rw [deriv.neg']
    exact hd.neg
  obtain ⟨v,hv,hv'⟩ := Contacts.up_right hn hd' lt
    (by simpa only [deriv.fun_neg,neg_pos] using hs x hx fx)
  have hneg : f v < 0 := by simpa only [fx,neg_zero,neg_pos] using hv'
  obtain ⟨u,hu,hu',hdu⟩ := Contacts.cross hf hd hv.2 hneg fy.ge
  exact (hs u ⟨(hx.1.trans hv.1).trans hu.1,hu.2.trans_lt hy.2⟩ hu').not_ge hdu

structure Single (f : ℝ → ℝ) (a b : ℝ) : Prop where
  hf : Continuous f
  hd : Continuous (deriv f)
  hdd : Continuous (deriv (deriv f))
  sign : ∀ t ∈ Ioo a b, deriv f t = 0 → deriv (deriv f) t < 0

theorem Single.no_three (h : Single f a b) (hx : x ∈ Ioo a b)
    (hz : z ∈ Ioo a b) (hxy : x < y) (hyz : y < z)
    (he : f x = f y) (he' : f y = f z) : False := by
  obtain ⟨u,hu,hu'⟩ := exists_deriv_eq_zero hxy h.hf.continuousOn he
  obtain ⟨v,hv,hv'⟩ := exists_deriv_eq_zero hyz h.hf.continuousOn he'
  exact descending h.hd h.hdd h.sign
    ⟨hx.1.trans hu.1,(hu.2.trans hyz).trans hz.2⟩
    ⟨(hx.1.trans hxy).trans hv.1,hv.2.trans hz.2⟩ hu' hv' (hu.2.trans hv.1)

theorem Single.pair (h : Single f a b) (hx : x ∈ Ioo a b)
    (hy : y ∈ Ioo a b) (hxy : x < y) (he : f x = f y) :
    deriv f x ≠ 0 ∧ deriv f y ≠ 0 := by
  obtain ⟨u,hu,hu'⟩ := exists_deriv_eq_zero hxy h.hf.continuousOn he
  have hmem : u ∈ Ioo a b := ⟨hx.1.trans hu.1,hu.2.trans hy.2⟩
  exact ⟨fun e => descending h.hd h.hdd h.sign hx hmem e hu' hu.1,
         fun e => descending h.hd h.hdd h.sign hmem hy hu' e hu.2⟩

/-- At a critical point of a moving level Q(t), its second derivative
    is determined by the two curvatures. -/
theorem curvature {w₂ p₂ q c v : ℝ} (hc : 0 < c)
    (he : w₂ = c*v+q^3*p₂) (h : w₂ < q^3*p₂) : v < 0 := by
  by_contra! h'
  linarith [mul_nonneg hc.le h']

/-- The derivative comparison can be performed without division. -/
theorem elasticity {F W z p q v d γ : ℝ}
    (hf : 0 < F) (hq : 0 < q) (hw : W = q*p) (hz : z = q*F)
    (hl : F*v < γ*W) (hr : γ*p < z*d) : v-q^2*d < 0 := by
  rw [hw] at hl
  rw [hz] at hr
  have t := mul_lt_mul_of_pos_left hr hq
  by_contra! h'
  linarith [mul_nonneg hf.le h']

end T4.Peak
#print axioms T4.Peak.descending
#print axioms T4.Peak.Single.no_three
#print axioms T4.Peak.Single.pair
#print axioms T4.Peak.curvature
#print axioms T4.Peak.elasticity
