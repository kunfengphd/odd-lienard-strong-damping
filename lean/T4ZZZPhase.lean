import T4ZZZCycles
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination
import T4ZZZGeometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Regular sections for the two shots in Section 1. -/
noncomputable section
open Filter Topology Set T4.Multiplicity
namespace T4.Phase
set_option maxHeartbeats 600000

def half (J : Set ℝ) (α β : ℝ → ℝ) (s : ℝ) := β (Function.invFunOn α J s)
def energy (α β : ℝ → ℝ) (t : ℝ) := (α t ^ 2 - β t ^ 2)/2
def weight (α : ℝ → ℝ) (t : ℝ) := α t * deriv α t
def logDiff (α β : ℝ → ℝ) (t : ℝ) := Real.log (weight α t) - Real.log (weight β t)

variable {J : Set ℝ} {α β : ℝ → ℝ} {a b t : ℝ}

structure Ends (J : Set ℝ) (α β : ℝ → ℝ) : Prop where
  op : IsOpen J
  cv : Convex ℝ J
  an₁ : ∀ t ∈ J, AnalyticAt ℝ α t
  an₂ : ∀ t ∈ J, AnalyticAt ℝ β t
  pos₁ : ∀ t ∈ J, 0 < α t
  pos₂ : ∀ t ∈ J, 0 < β t
  d₁ : ∀ t ∈ J, 0 < deriv α t
  d₂ : ∀ t ∈ J, 0 < deriv β t

theorem Ends.inc₁ (h : Ends J α β) : StrictMonoOn α J :=
  strictMonoOn_of_deriv_pos h.cv
    (fun t ht => (h.an₁ t ht).continuousAt.continuousWithinAt)
    (fun t ht => h.d₁ t (interior_subset ht))

theorem Ends.inc₂ (h : Ends J α β) : StrictMonoOn β J :=
  strictMonoOn_of_deriv_pos h.cv
    (fun t ht => (h.an₂ t ht).continuousAt.continuousWithinAt)
    (fun t ht => h.d₂ t (interior_subset ht))

theorem Ends.eval (h : Ends J α β) (ht : t ∈ J) : half J α β (α t) = β t :=
  congrArg β (h.inc₁.injOn.leftInvOn_invFunOn ht)

theorem Ends.germ (h : Ends J α β) (ht : t ∈ J) : half J α β ∘ α =ᶠ[𝓝 t] β := by
  filter_upwards [h.op.mem_nhds ht] with y hy
  exact h.eval hy

theorem Ends.mono (h : Ends J α β) : StrictMonoOn (half J α β) (α '' J) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
  rw [h.eval hx,h.eval hy]
  exact h.inc₂ hx hy ((h.inc₁.lt_iff_lt hx hy).mp hxy)

theorem Ends.an (h : Ends J α β) (ht : t ∈ J) :
    AnalyticAt ℝ (half J α β) (α t) :=
  (analyticAt_comp_iff_of_deriv_ne_zero (h.an₁ t ht) (h.d₁ t ht).ne').mp
    ((h.an₂ t ht).congr (h.germ ht).symm)

theorem Ends.dhalf (h : Ends J α β) (ht : t ∈ J) :
    deriv (half J α β) (α t) = deriv β t / deriv α t := by
  apply (eq_div_iff (h.d₁ t ht).ne').mpr
  rw [← deriv_comp t (h.an ht).differentiableAt (h.an₁ t ht).differentiableAt]
  exact (h.germ ht).deriv_eq

theorem Ends.regular (h : Ends J α β) (i : Icc a b ⊆ J) :
    Regular (energy α β) (half J α β) α a b where
  hm _ z := h.an (i z)
  ha _ z := h.an₁ _ (i z)
  pos _ z := by
    rw [h.dhalf (i z)]
    exact div_pos (h.d₂ _ (i z)) (h.d₁ _ (i z))
  atpos _ z := h.pos₁ _ (i z)
  reg _ z := (h.d₁ _ (i z)).ne'
  energy _ z := by
    filter_upwards [h.op.mem_nhds (i z)] with y hy
    rw [h.eval hy]
    rfl

theorem log_analytic (p : 0 < t) : AnalyticAt ℝ Real.log t := by
  have d : deriv Real.exp (Real.log t) ≠ 0 := by
    rw [(Real.hasDerivAt_exp _).deriv]
    exact (Real.exp_pos _).ne'
  have h : AnalyticAt ℝ (Real.log ∘ Real.exp) (Real.log t) :=
    analyticAt_id.congr (Eventually.of_forall fun s => (Real.log_exp s).symm)
  have := (analyticAt_comp_iff_of_deriv_ne_zero analyticAt_rexp d).mp h
  rwa [Real.exp_log p] at this

theorem Ends.slope_identity (h : Ends J α β) (ht : t ∈ J) :
    deriv (energy α β) t = weight β t * (Real.exp (logDiff α β t) - 1) := by
  have pa : 0 < weight α t := mul_pos (h.pos₁ t ht) (h.d₁ t ht)
  have pb : 0 < weight β t := mul_pos (h.pos₂ t ht) (h.d₂ t ht)
  have eq : deriv (energy α β) t = weight α t - weight β t := by
    have hd := ((((h.an₁ t ht).differentiableAt.hasDerivAt.pow 2).sub
      ((h.an₂ t ht).differentiableAt.hasDerivAt.pow 2)).div_const 2).deriv
    exact hd.trans (by unfold weight; norm_num; ring)
  rw [eq,logDiff,Real.exp_sub,Real.exp_log pa,Real.exp_log pb,mul_sub,mul_one]
  congr 1
  rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ pb.ne']

theorem Ends.slope (h : Ends J α β) (i : Icc a b ⊆ J) :
    Slope (energy α β) (logDiff α β) (weight β) a b where
  logAnalytic t z := by
    have pa : 0 < weight α t := mul_pos (h.pos₁ t (i z)) (h.d₁ t (i z))
    have pb : 0 < weight β t := mul_pos (h.pos₂ t (i z)) (h.d₂ t (i z))
    have ha : AnalyticAt ℝ (weight α) t := (h.an₁ t (i z)).mul (h.an₁ t (i z)).deriv
    have hb : AnalyticAt ℝ (weight β) t := (h.an₂ t (i z)).mul (h.an₂ t (i z)).deriv
    exact ((log_analytic pa).comp ha).sub ((log_analytic pb).comp hb)
  weightAnalytic t z := (h.an₂ t (i z)).mul (h.an₂ t (i z)).deriv
  nz t z := (mul_pos (h.pos₂ t (i z)) (h.d₂ t (i z))).ne'
  identity t z := by
    filter_upwards [h.op.mem_nhds (i z)] with y hy
    exact h.slope_identity hy

theorem Ends.continuous (h : Ends J α β) (i : Icc a b ⊆ J) :
    ContinuousOn (energy α β) (Icc a b) := by
  intro y hy
  have h₁ := (h.an₁ y (i hy)).continuousAt
  have h₂ := (h.an₂ y (i hy)).continuousAt
  exact (((h₁.pow 2).sub (h₂.pow 2)).div_const 2).continuousWithinAt


abbrev Plane := ℝ × ℝ
def dTime (x : Plane → ℝ) (p : Plane) : ℝ := fderiv ℝ x p (1,0)
def dHeight (x : Plane → ℝ) (p : Plane) : ℝ := fderiv ℝ x p (0,1)
def wronskian (x v : Plane → ℝ) (p : Plane) : ℝ :=
  dTime x p * dHeight v p - dTime v p * dHeight x p

variable {x v : Plane → ℝ} {s : ℝ} {Ω : Set Plane} {q : ℝ → ℝ}

/-- q(u) is ε P(u²). Derivatives in the two coordinates are taken
in elapsed time and peak height. No variational equations are assumed. -/
structure Flow (Ω : Set Plane) (q : ℝ → ℝ) (x v : Plane → ℝ) : Prop where
  op : IsOpen Ω
  posQ : Differentiable ℝ q
  ax : ∀ p ∈ Ω, AnalyticAt ℝ x p
  av : ∀ p ∈ Ω, AnalyticAt ℝ v p
  timeX : ∀ p ∈ Ω, dTime x p = v p
  timeV : ∀ p ∈ Ω, dTime v p = -x p - q (x p) * v p

theorem time_line (s t : ℝ) : HasDerivAt (fun y => (y,t)) (1,0) s :=
  HasDerivAt.prodMk (hasDerivAt_id' s) (hasDerivAt_const s t)

theorem peak_line (s t : ℝ) : HasDerivAt (fun y => (s,y)) (0,1) t :=
  HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id' t)

theorem time_slice (h : AnalyticAt ℝ x (s,t)) :
    HasDerivAt (fun y => x (y,t)) (dTime x (s,t)) s :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt s
    (time_line s t)

theorem peak_slice (h : AnalyticAt ℝ x (s,t)) :
    HasDerivAt (fun y => x (s,y)) (dHeight x (s,t)) t :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (peak_line s t)

theorem mixed (h : AnalyticAt ℝ x (s,t)) :
    HasDerivAt (fun y => dHeight x (y,t)) (deriv (fun z => dTime x (s,z)) t) s := by
  have ht := (h.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt s
    (time_line s t)).clm_apply
    (hasDerivAt_const s ((0,1):Plane))
  have hp := (h.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (peak_line s t)).clm_apply
    (hasDerivAt_const t ((1,0):Plane))
  simp only [Function.comp_apply,map_zero,add_zero] at ht hp
  have sym := (h.contDiffAt.isSymmSndFDerivAt le_top) ((0,1):Plane) ((1,0):Plane)
  unfold dHeight dTime
  rw [hp.deriv,sym]
  exact ht

theorem Flow.laws (h : Flow Ω q x v) (p : (s,t) ∈ Ω) :
    HasDerivAt (fun r => dHeight x (r,t)) (dHeight v (s,t)) s ∧
    HasDerivAt (fun r => dHeight v (r,t))
      (-dHeight x (s,t) - (deriv q (x (s,t))*dHeight x (s,t)*v (s,t) +
        q (x (s,t))*dHeight v (s,t))) s := by
  have mem : ∀ᶠ y in 𝓝 t, (s,y) ∈ Ω :=
    (peak_line s t).continuousAt.tendsto.eventually
      (h.op.mem_nhds p)
  have ex : (fun y => dTime x (s,y)) =ᶠ[𝓝 t] (fun y => v (s,y)) :=
    mem.mono fun _ hy => h.timeX _ hy
  have ev : (fun y => dTime v (s,y)) =ᶠ[𝓝 t] (fun y => -x (s,y) - q (x (s,y))*v (s,y)) :=
    mem.mono fun _ hy => h.timeV _ hy
  have xx := peak_slice (h.ax _ p)
  have vv := peak_slice (h.av _ p)
  have dq := ((h.posQ _).hasDerivAt.comp t xx)
  have da := xx.neg.sub (dq.mul vv)
  have u := mixed (h.ax _ p)
  have w := mixed (h.av _ p)
  rw [ex.deriv_eq,vv.deriv] at u
  rw [show deriv (fun y => dTime v (s,y)) t = _ from
    (da.congr_of_eventuallyEq ev).deriv] at w
  exact ⟨u,w⟩

theorem Flow.liouville (h : Flow Ω q x v) (p : (s,t) ∈ Ω) :
    HasDerivAt (fun y => wronskian x v (y,t))
      (-(q (x (s,t))) * wronskian x v (s,t)) s := by
  have mem : ∀ᶠ y in 𝓝 s, (y,t) ∈ Ω :=
    (time_line s t).continuousAt.tendsto.eventually
      (h.op.mem_nhds p)
  have ex : (fun y => dTime x (y,t)) =ᶠ[𝓝 s] (fun y => v (y,t)) :=
    mem.mono fun _ hy => h.timeX _ hy
  have ev : (fun y => dTime v (y,t)) =ᶠ[𝓝 s] (fun y => -x (y,t) - q (x (y,t))*v (y,t)) :=
    mem.mono fun _ hy => h.timeV _ hy
  have dx := time_slice (h.ax _ p)
  have dv := time_slice (h.av _ p)
  have dq := (h.posQ _).hasDerivAt.comp s dx
  have da := (dx.neg.sub (dq.mul dv)).congr_of_eventuallyEq ev
  obtain ⟨xx,vv⟩ := h.laws p
  have law := ((dv.congr_of_eventuallyEq ex).mul vv).sub (da.mul xx)
  convert law using 1 <;> try rfl
  unfold wronskian
  rw [h.timeX _ p]
  simp only [Function.comp_apply]
  ring


/-- Integrating the divergence along a real-time shot. -/
def exposure (q : ℝ → ℝ) (x : Plane → ℝ) (t s : ℝ) :=
  ∫ u in (0:ℝ)..s, q (x (u,t))

theorem Flow.constancy (h : Flow Ω q x v) (I : Set ℝ) (op : IsOpen I)
    (cv : Convex ℝ I) (start : 0 ∈ I) (stop : s ∈ I)
    (tube : ∀ u ∈ I, (u,t) ∈ Ω) :
    Real.exp (exposure q x t s) * wronskian x v (s,t) = wronskian x v (0,t) := by
  have c : ContinuousOn (fun u => q (x (u,t))) I := by
    intro u hu
    exact (h.posQ.continuous.continuousAt.comp
      (time_slice (h.ax _ (tube u hu))).continuousAt).continuousWithinAt
  let F := fun u => Real.exp (exposure q x t u) * wronskian x v (u,t)
  have k : ∀ u ∈ I, HasDerivAt F 0 u := by
    intro u hu
    have a : HasDerivAt (exposure q x t) (q (x (u,t))) u :=
      intervalIntegral.integral_hasDerivAt_right
        ((c.mono (cv.ordConnected.uIcc_subset start hu)).intervalIntegrable)
        (c.stronglyMeasurableAtFilter op u hu) (c.continuousAt (op.mem_nhds hu))
    have b := a.exp.mul (h.liouville (tube u hu))
    convert b using 1 <;> first | rfl | ring
  have eq : F s = F 0 := op.is_const_of_deriv_eq_zero cv.isPreconnected
    (fun y hy => (k y hy).differentiableAt.differentiableWithinAt)
    (fun _ hy => (k _ hy).deriv) stop start
  have val : F 0 = wronskian x v (0,t) := by simp [F,exposure]
  exact eq.trans val

/-- Initial data at the positive turning point. -/
structure Peak (Ω : Set Plane) (J : Set ℝ) (x v : Plane → ℝ) : Prop where
  op : IsOpen J
  cv : Convex ℝ J
  start : ∀ t ∈ J, (0,t) ∈ Ω
  pos : ∀ t ∈ J, 0 < x (0,t)
  turning : ∀ t ∈ J, v (0,t) = 0
  normal : ∀ t ∈ J, (x (0,t))^2/2 = t

theorem Flow.initial (h : Flow Ω q x v) (init : Peak Ω J x v) (ht : t ∈ J) :
    wronskian x v (0,t) = 1 := by
  have p := init.start t ht
  have e : (fun y => (x (0,y))^2/2) =ᶠ[𝓝 t] (fun y => y) := by
    filter_upwards [init.op.mem_nhds ht] with y hy
    exact init.normal y hy
  have d := (((peak_slice (h.ax _ p)).pow 2).div_const 2).congr_of_eventuallyEq e.symm
  have r := d.unique (hasDerivAt_id' t)
  rw [wronskian,h.timeX _ p,h.timeV _ p,init.turning t ht]
  norm_num at r ⊢
  linarith

def signed (v : Plane → ℝ) (τ : ℝ → ℝ) (t : ℝ) := v (τ t,t)
def outgoing (v : Plane → ℝ) (τ : ℝ → ℝ) (t : ℝ) := -signed v τ t

structure Crossing (Ω : Set Plane) (J : Set ℝ) (x : Plane → ℝ) (τ : ℝ → ℝ) : Prop where
  an : ∀ t ∈ J, AnalyticAt ℝ τ t
  axis : ∀ t ∈ J, x (τ t,t) = 0
  available : ∀ t ∈ J, ∃ I : Set ℝ, IsOpen I ∧ Convex ℝ I ∧ 0 ∈ I ∧ τ t ∈ I ∧
    ∀ u ∈ I, (u,t) ∈ Ω

variable {τ ρ : ℝ → ℝ}

theorem curve_deriv (h : AnalyticAt ℝ x (τ t,t)) (ht : AnalyticAt ℝ τ t) :
    HasDerivAt (signed x τ)
      (deriv τ t * dTime x (τ t,t) + dHeight x (τ t,t)) t := by
  have d := h.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun y => (τ y,y)) t
    (HasDerivAt.prodMk ht.differentiableAt.hasDerivAt (hasDerivAt_id' t))
  have eq : (deriv τ t, (1:ℝ)) = (deriv τ t) • ((1,0):Plane) + ((0,1):Plane) := by
    ext <;> simp
  rw [eq,map_add,map_smul,smul_eq_mul] at d
  exact d

/-- Positive half-derivative of the squared speed at the crossing.
No assumed positivity of the endpoint derivative is used. -/
theorem Flow.cross_formula (h : Flow Ω q x v) (init : Peak Ω J x v)
    (c : Crossing Ω J x τ) (ht : t ∈ J) :
    AnalyticAt ℝ (signed v τ) t ∧
      weight (signed v τ) t = Real.exp (-exposure q x t (τ t)) := by
  obtain ⟨I,io,ic,i₀,it,sub⟩ := c.available t ht
  have p := sub _ it
  have f := h.constancy I io ic i₀ it sub
  rw [h.initial init ht] at f
  have e : (fun _ => (0:ℝ)) =ᶠ[𝓝 t] signed x τ := by
    filter_upwards [init.op.mem_nhds ht] with y hy
    exact (c.axis y hy).symm
  have b := (curve_deriv (h.ax _ p) (c.an t ht)).congr_of_eventuallyEq e
  have z := b.unique (hasDerivAt_const t (0:ℝ))
  have r := (curve_deriv (h.av _ p) (c.an t ht)).deriv
  refine ⟨(h.av _ p).comp (f:=fun y => (τ y,y)) ((c.an t ht).prod analyticAt_id), ?_⟩
  have w : weight (signed v τ) t = wronskian x v (τ t,t) := by
    rw [weight,r,wronskian,h.timeX _ p] 
    rw [h.timeX _ p] at z
    unfold signed
    linear_combination (dTime v (τ t,t)) * z
  rw [w,Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans f)

theorem Flow.log_formula (h : Flow Ω q x v) (init : Peak Ω J x v)
    (rise : Crossing Ω J x τ) (fall : Crossing Ω J x ρ) (ht : t ∈ J) :
    logDiff (signed v τ) (outgoing v ρ) t =
      exposure q x t (ρ t) - exposure q x t (τ t) := by
  obtain ⟨an,down⟩ := h.cross_formula init fall ht
  have d : deriv (outgoing v ρ) t = -deriv (signed v ρ) t :=
    an.differentiableAt.hasDerivAt.neg.deriv
  have eq : weight (outgoing v ρ) t = weight (signed v ρ) t := by
    rw [weight,d,outgoing,neg_mul_neg]
    rfl
  rw [logDiff,eq,down,(h.cross_formula init rise ht).2,Real.log_exp,Real.log_exp]
  ring

theorem Flow.ends (h : Flow Ω q x v) (init : Peak Ω J x v)
    (rise : Crossing Ω J x τ) (fall : Crossing Ω J x ρ)
    (up : ∀ t ∈ J, 0 < signed v τ t) (down : ∀ t ∈ J, 0 < outgoing v ρ t) :
    Ends J (signed v τ) (outgoing v ρ) := by
  refine ⟨init.op,init.cv,fun t ht => (h.cross_formula init rise ht).1,
    fun t ht => (h.cross_formula init fall ht).1.neg,up,down,?_,?_⟩
  · intro t ht
    have u := (h.cross_formula init rise ht).2
    have hp : 0 < weight (signed v τ) t := by rw [u]; exact Real.exp_pos _
    exact pos_of_mul_pos_right hp (up t ht).le
  · intro t ht
    have ⟨an,u⟩ := h.cross_formula init fall ht
    have d : deriv (outgoing v ρ) t = -deriv (signed v ρ) t :=
      an.differentiableAt.hasDerivAt.neg.deriv
    have hp : 0 < outgoing v ρ t * deriv (outgoing v ρ) t := by
      rw [d,outgoing,neg_mul_neg,←weight,u]
      exact Real.exp_pos _
    exact pos_of_mul_pos_right hp (down t ht).le

open T4.Multiplicity.Geometry Polynomial
theorem Ends.geometry {P : Polynomial ℝ} {S H : Finset ℝ}
    {G : ℝ → ℝ} {f u : ℝ} {k d n : ℕ}
    (h : Ends J α β) (i : Icc a b ⊆ J)
    (shape : Shape S G f a b) (sign : ∀ y ∈ S, 1 ≤ rootMultiplicity y P)
    (plan : Sweep P S G (energy α β) (logDiff α β) a b k d H)
    (r : FullReturns (half J α β) α (α '' J) b u n) (au : a ≤ u) :
    n ≤ S.card+2*H.card ∧ n ≤ min P.natDegree (3*S.card-2) :=
  Geometry.count shape sign plan (h.continuous i) (h.slope i) (h.regular i) h.mono r au

end T4.Phase
#print axioms T4.Phase.Flow.constancy
#print axioms T4.Phase.Flow.initial
#print axioms T4.Phase.curve_deriv
#print axioms T4.Phase.Flow.cross_formula
#print axioms T4.Phase.Flow.ends
#print axioms T4.Phase.Flow.log_formula
#print axioms T4.Phase.Ends.geometry
#print axioms T4.Phase.Flow.laws
#print axioms T4.Phase.Flow.liouville
#print axioms T4.Phase.Ends.continuous
#print axioms T4.Phase.Ends.mono
#print axioms T4.Phase.Ends.dhalf
#print axioms T4.Phase.Ends.regular
#print axioms T4.Phase.Ends.slope_identity
#print axioms T4.Phase.Ends.slope
