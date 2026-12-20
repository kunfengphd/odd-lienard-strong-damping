import T4ZZZTiming

/-! Persistence of the first-hit label under transverse analytic continuation.
Time is measured from the turning point and may have either sign. -/
noncomputable section
open Filter Topology Set T4.Multiplicity Polynomial T4.Multiplicity.Geometry
namespace T4.Phase
set_option maxHeartbeats 600000

variable {x v : Plane → ℝ} {q τ ρ : ℝ → ℝ} {Ω : Set Plane} {J : Set ℝ}
  {t s u a b : ℝ}

/-- A first visit specifies only the actual zero and the absence of earlier
zeros on its oriented segment. It contains no regularity of the time map. -/
structure First (Ω : Set Plane) (J : Set ℝ) (x : Plane → ℝ) (τ : ℝ → ℝ) (u : ℝ) : Prop where
  sign : ∀ t ∈ J, 0 < u*τ t
  axis : ∀ t ∈ J, x (τ t,t) = 0
  early : ∀ t ∈ J, ∀ r ∈ Ico (0:ℝ) 1, x (r*τ t,t) ≠ 0
  available : ∀ t ∈ J, ∃ I : Set ℝ, IsOpen I ∧ Convex ℝ I ∧ 0 ∈ I ∧ τ t ∈ I ∧
    ∀ r ∈ I, (r,t) ∈ Ω

lemma first_le {f : ℝ → ℝ} (pa : 0 < u*a) (pb : 0 < u*b)
    (za : f a = 0) (early : ∀ r ∈ Ico (0:ℝ) 1, f (r*b) ≠ 0) : u*b ≤ u*a := by
  by_contra! lt
  have hu : u ≠ 0 := left_ne_zero_of_mul pa.ne'
  have hb : b ≠ 0 := right_ne_zero_of_mul pb.ne'
  have val : (u*a)/(u*b)*b = a := by field_simp
  have z := early ((u*a)/(u*b)) ⟨(div_pos pa pb).le,(div_lt_one pb).mpr lt⟩
  exact z (val.symm ▸ za)

theorem First.analytic (c : First Ω J x τ u) (h : Flow Ω q x v)
    (init : Peak Ω J x v) (trans : ∀ t ∈ J, signed v τ t ≠ 0)
    (ht : t ∈ J) : AnalyticAt ℝ τ t := by
  obtain ⟨I,_,cv,h₀,h₁,T⟩ := c.available t ht
  have p := T _ h₁
  have nz : dTime x (τ t,t) ≠ 0 := by rw [h.timeX _ p]; exact trans t ht
  obtain ⟨σ,st,an,hσ,unique⟩ := local_time (h.ax _ p) (c.axis t ht) nz
  have side : ∀ᶠ y in 𝓝 t, 0 < u*σ y :=
    (continuousAt_const.mul an.continuousAt).eventually
      (lt_mem_nhds (show 0 < u*σ t by rw [st]; exact c.sign t ht))
  let P : ℝ → ℝ → Prop := fun y r => x (r*σ y,y) = 0 → r = 1
  have stable : ∀ᶠ y in 𝓝 t, ∀ r ∈ Icc (0:ℝ) 1, P y r := by
    apply IsCompact.eventually_forall_of_forall_eventually isCompact_Icc
    intro r hr
    let g : Plane → Plane := fun z => (z.2*σ z.1,z.1)
    have cg : ContinuousAt g (t,r) :=
      (continuousAt_snd.mul (an.continuousAt.comp continuousAt_fst)).prodMk continuousAt_fst
    by_cases eq : r = 1
    · subst r
      have tg : Tendsto g (𝓝 (t,1)) (𝓝 (τ t,t)) := by
        simpa only [g,one_mul,st] using cg.tendsto
      have fs : Tendsto (fun z : Plane => z.1) (𝓝 (t,1)) (𝓝 t) := continuousAt_fst
      have sf : ∀ᶠ z : Plane in 𝓝 (t,1), 0 < u*σ z.1 := fs.eventually side
      filter_upwards [tg.eventually unique,sf] with z hz hn
      intro e
      have k : σ z.1 = z.2*σ z.1 := hz e
      exact mul_right_cancel₀ (right_ne_zero_of_mul hn.ne') (k.symm.trans (one_mul _).symm)
    · have rt : r*τ t ∈ I := by
        have e := cv h₁ h₀ hr.1 (sub_nonneg.mpr hr.2)
          (show r + (1-r) = 1 by ring)
        simpa using e
      have gr : g (t,r) = (r*τ t,t) := by simp [g,st]
      have hg : g (t,r) ∈ Ω := gr.symm ▸ T _ rt
      have non : x (g (t,r)) ≠ 0 := by
        rw [gr]
        exact c.early t ht r ⟨hr.1,lt_of_le_of_ne hr.2 eq⟩
      have ch : ContinuousAt (x ∘ g) (t,r) := (h.ax _ hg).continuousAt.comp cg
      filter_upwards [ch.eventually_ne non] with z hz
      exact fun e => (hz e).elim
  apply an.congr
  filter_upwards [stable,hσ,side,init.op.mem_nhds ht] with y hy zero py jy
  have pos := c.sign y jy
  have left : u*τ y ≤ u*σ y :=
    first_le (f:=fun z => x (z,y)) py pos zero (c.early y jy)
  have right : u*σ y ≤ u*τ y := by
    apply first_le (f:=fun z => x (z,y)) pos py (c.axis y jy)
    intro r hr e
    exact hr.2.ne (hy r ⟨hr.1,hr.2.le⟩ e)
  exact mul_left_cancel₀ (left_ne_zero_of_mul py.ne') (le_antisymm right left)

theorem First.crossing (c : First Ω J x τ u) (h : Flow Ω q x v)
    (init : Peak Ω J x v) (trans : ∀ t ∈ J, signed v τ t ≠ 0) :
    Crossing Ω J x τ :=
  ⟨fun _ ht => c.analytic h init trans ht,c.axis,c.available⟩

theorem Flow.from_first (h : Flow Ω q x v) (init : Peak Ω J x v)
    (rise : First Ω J x τ (-1)) (fall : First Ω J x ρ 1)
    (up : ∀ t ∈ J, 0 < signed v τ t) (down : ∀ t ∈ J, 0 < outgoing v ρ t) :
    Ends J (signed v τ) (outgoing v ρ) :=
  h.ends init (rise.crossing h init (fun t ht => (up t ht).ne'))
    (fall.crossing h init (fun t ht => (neg_pos.mp (down t ht)).ne)) up down

theorem count_at_first {P : Polynomial ℝ} {ε : ℝ} {S H : Finset ℝ}
    {G : ℝ → ℝ} {f : ℝ} {k d n : ℕ}
    (h : Flow Ω (damping P ε) x v) (init : Peak Ω J x v)
    (rise : First Ω J x τ (-1)) (fall : First Ω J x ρ 1)
    (up : ∀ t ∈ J, 0 < signed v τ t) (down : ∀ t ∈ J, 0 < outgoing v ρ t)
    (i : Icc a b ⊆ J)
    (shape : Shape S G f a b) (sign : ∀ y ∈ S, 1 ≤ rootMultiplicity y P)
    (plan : Sweep P S G (energy (signed v τ) (outgoing v ρ))
        (logDiff (signed v τ) (outgoing v ρ)) a b k d H)
    (r : FullReturns (half J (signed v τ) (outgoing v ρ))
        (signed v τ) (signed v τ '' J) b u n) (au : a ≤ u) :
    n ≤ S.card+2*H.card ∧ n ≤ min P.natDegree (3*S.card-2) :=
  (h.from_first init rise fall up down).geometry i shape sign plan r au

end T4.Phase
#print axioms T4.Phase.first_le
#print axioms T4.Phase.First.analytic
#print axioms T4.Phase.First.crossing
#print axioms T4.Phase.Flow.from_first
#print axioms T4.Phase.count_at_first
