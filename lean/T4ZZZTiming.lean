import T4ZZZPhase
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Analytic axis times by the change of variables (s,t) ↦ (x(s,t),t).
The inverse is local. Its uniqueness transports analyticity to any
continuous selection of the same transverse crossing. -/
noncomputable section
open Set Filter Topology T4.Multiplicity
namespace T4.Phase
set_option maxHeartbeats 600000

theorem inverse_plane {F : Plane → Plane} {p : Plane} (hf : AnalyticAt ℝ F p)
    (bij : Function.Bijective (fderiv ℝ F p)) :
    ∃ G : Plane → Plane, AnalyticAt ℝ G (F p) ∧
      (∀ᶠ z in 𝓝 p, G (F z) = z) ∧ (∀ᶠ z in 𝓝 (F p), F (G z) = z) := by
  let A : Plane →L[ℝ] Plane := fderiv ℝ F p
  let B : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr bij.1) (LinearMap.range_eq_top.mpr bij.2)
  have fd : HasStrictFDerivAt F B.toContinuousLinearMap p := hf.hasStrictFDerivAt
  let R : OpenPartialHomeomorph Plane Plane := fd.toOpenPartialHomeomorph F
  have hp : p ∈ R.source := fd.mem_toOpenPartialHomeomorph_source
  obtain ⟨a,ha⟩ := hf
  have lin : a 1 = (continuousMultilinearCurryFin1 ℝ Plane Plane).symm B := by
    apply (continuousMultilinearCurryFin1 ℝ Plane Plane).injective
    rw [← ha.fderiv_eq,(continuousMultilinearCurryFin1 ℝ Plane Plane).apply_symm_apply]
    rfl
  exact ⟨R.symm,(R.hasFPowerSeriesAt_symm hp ha (i:=B) lin).analyticAt,
    fd.eventually_left_inverse,fd.eventually_right_inverse⟩

variable {x v : Plane → ℝ} {p : Plane} {s t : ℝ} {q τ ρ : ℝ → ℝ} {Ω : Set Plane} {J : Set ℝ}

def chart (x : Plane → ℝ) (p : Plane) : Plane := (x p,p.2)

theorem chart_deriv (hx : AnalyticAt ℝ x p) (a b : ℝ) :
    fderiv ℝ (chart x) p (a,b) = (a * dTime x p + b * dHeight x p, b) := by
  have d : HasFDerivAt (chart x)
      ((fderiv ℝ x p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hx.differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd
  rw [d.fderiv]
  change (fderiv ℝ x p (a,b),b) = _
  have h : (a,b) = a • ((1,0):Plane) + b • ((0,1):Plane) := by ext <;> simp
  rw [h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rfl

theorem chart_bijective (hx : AnalyticAt ℝ x p) (ht : dTime x p ≠ 0) :
    Function.Bijective (fderiv ℝ (chart x) p) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ e
    rw [chart_deriv hx,chart_deriv hx,Prod.mk.injEq] at e
    obtain ⟨h,rfl⟩ := e
    rw [add_left_inj] at h
    rw [mul_right_cancel₀ ht h]
  · rintro ⟨a,b⟩
    refine ⟨((a-b*dHeight x p)/dTime x p,b),?_⟩
    rw [chart_deriv hx,div_mul_cancel₀ _ ht,sub_add_cancel]

theorem axis_inverse (hx : AnalyticAt ℝ x (s,t)) (hz : x (s,t) = 0)
    (ht : dTime x (s,t) ≠ 0) :
    ∃ G : Plane → Plane, AnalyticAt ℝ G (0,t) ∧
      (∀ᶠ z in 𝓝 (s,t), G (chart x z) = z) ∧
      (∀ᶠ z in 𝓝 ((0,t):Plane), chart x (G z) = z) := by
  have h : AnalyticAt ℝ (chart x) (s,t) := hx.prod analyticAt_snd
  have g := inverse_plane h (chart_bijective hx ht)
  have c : chart x (s,t) = (0,t) := by simp [chart,hz]
  rwa [c] at g

theorem local_time (hx : AnalyticAt ℝ x (s,t)) (hz : x (s,t) = 0)
    (ht : dTime x (s,t) ≠ 0) :
    ∃ σ : ℝ → ℝ, σ t = s ∧ AnalyticAt ℝ σ t ∧
      (∀ᶠ y in 𝓝 t, x (σ y,y) = 0) ∧
      ∀ᶠ p in 𝓝 (s,t), x p = 0 → σ p.2 = p.1 := by
  obtain ⟨G,an,l,r⟩ := axis_inverse hx hz ht
  have c : chart x (s,t) = (0,t) := by simp [chart,hz]
  have h := l.self_of_nhds
  rw [c] at h
  have anc : AnalyticAt ℝ (fun y : ℝ => ((0:ℝ),y)) t :=
    analyticAt_const.prod analyticAt_id
  have ac : AnalyticAt ℝ (fun y : ℝ => G (0,y)) t := an.comp anc
  refine ⟨fun y => (G (0,y)).1, congrArg Prod.fst h,
    analyticAt_fst.comp ac, ?_, ?_⟩
  · filter_upwards [anc.continuousAt.tendsto.eventually r] with y hy
    change (x (G (0,y)),(G (0,y)).2) = (0,y) at hy
    rw [Prod.mk.injEq] at hy
    have eq : ((G (0,y)).1,y) = G (0,y) := Prod.ext rfl hy.2.symm
    exact (congrArg x eq).trans hy.1
  · filter_upwards [l] with z e u
    have d : chart x z = (0,z.2) := by simp [chart,u]
    rw [d] at e
    exact congrArg Prod.fst e

theorem analytic_time (hx : AnalyticAt ℝ x (τ t,t)) (ht : dTime x (τ t,t) ≠ 0)
    (c : ContinuousAt τ t) (hz : ∀ᶠ y in 𝓝 t, x (τ y,y) = 0) :
    AnalyticAt ℝ τ t := by
  obtain ⟨σ,_,an,_,e⟩ := local_time hx hz.self_of_nhds ht
  apply an.congr
  have f : ContinuousAt (fun y => (τ y,y)) t := c.prodMk continuousAt_id
  filter_upwards [f.tendsto.eventually e,hz] with y hy ey
  exact hy ey

/-- A real-time crossing continuously selected from an analytic flow.
The whole time segment must belong to the flow domain. -/
structure Visit (Ω : Set Plane) (J : Set ℝ) (x : Plane → ℝ) (τ : ℝ → ℝ) : Prop where
  cont : ContinuousOn τ J
  axis : ∀ t ∈ J, x (τ t,t) = 0
  available : ∀ t ∈ J, ∃ I : Set ℝ, IsOpen I ∧ Convex ℝ I ∧ 0 ∈ I ∧ τ t ∈ I ∧
    ∀ u ∈ I, (u,t) ∈ Ω

theorem Visit.crossing (u : Visit Ω J x τ) (h : Flow Ω q x v)
    (init : Peak Ω J x v) (trans : ∀ t ∈ J, signed v τ t ≠ 0) :
    Crossing Ω J x τ := by
  refine ⟨?_,u.axis,u.available⟩
  intro t ht
  obtain ⟨I,_,_,_,i,c⟩ := u.available t ht
  have p := c _ i
  refine analytic_time (h.ax _ p) ?_ (u.cont.continuousAt (init.op.mem_nhds ht)) ?_
  · rw [h.timeX _ p]
    exact trans t ht
  · filter_upwards [init.op.mem_nhds ht] with y hy
    exact u.axis _ hy

theorem Flow.from_visits (h : Flow Ω q x v) (init : Peak Ω J x v)
    (rise : Visit Ω J x τ) (fall : Visit Ω J x ρ)
    (up : ∀ t ∈ J, 0 < signed v τ t) (down : ∀ t ∈ J, 0 < outgoing v ρ t) :
    Ends J (signed v τ) (outgoing v ρ) :=
  h.ends init (rise.crossing h init (fun t ht => (up t ht).ne'))
    (fall.crossing h init (fun t ht => (neg_pos.mp (down t ht)).ne)) up down

open Polynomial T4.Multiplicity.Geometry

def damping (P : Polynomial ℝ) (ε u : ℝ) := ε * P.eval (u^2)

theorem polynomial_flow (P : Polynomial ℝ) (ε : ℝ)
    (op : IsOpen Ω)
    (ax : ∀ p ∈ Ω, AnalyticAt ℝ x p) (av : ∀ p ∈ Ω, AnalyticAt ℝ v p)
    (dt : ∀ p ∈ Ω, dTime x p = v p)
    (dv : ∀ p ∈ Ω, dTime v p = -x p - ε * P.eval ((x p)^2) * v p) :
    Flow Ω (damping P ε) x v := by
  have hd : Differentiable ℝ (damping P ε) :=
    (P.differentiable.comp (differentiable_id.pow 2)).const_mul ε
  exact ⟨op,hd,ax,av,dt,dv⟩

end T4.Phase
#print axioms T4.Phase.polynomial_flow
#print axioms T4.Phase.inverse_plane
#print axioms T4.Phase.chart_bijective
#print axioms T4.Phase.local_time
#print axioms T4.Phase.analytic_time
#print axioms T4.Phase.Visit.crossing
#print axioms T4.Phase.Flow.from_visits
