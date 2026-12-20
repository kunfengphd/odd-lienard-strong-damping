import T4ZZZZRadii
import T4ZZZZSpeedArc

noncomputable section
open Set T4.Speed T4.Witness
namespace T4.Rad

def val (x : ℕ) : ℝ := (x:ℝ)/4611686018427387904

theorem val_pos {x : ℕ} (h : 0 < x) : 0 < val x := by unfold val; positivity
theorem val_le {x y : ℕ} (h : x ≤ y) : val x ≤ val y :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)
theorem val_add (x y : ℕ) : val (x+y) = val x + val y := by
  unfold val
  rw [Nat.cast_add,add_div]

theorem sandwich {b i k x y : ℕ} (time : tick b i = k*512)
    (lo : x*x ≤ square k) (hi : square k ≤ y*y) :
    val x ≤ rad b i ∧ rad b i ≤ val y := by
  unfold square at lo hi
  have a : (x:ℝ)*x ≤ k * (2658455991569831745807614120560689152:ℝ) := by exact_mod_cast lo
  have c : (k:ℝ)*2658455991569831745807614120560689152 ≤ (y:ℝ)*y := by exact_mod_cast hi
  have e := rad_sq b i
  rw [time,Nat.cast_mul] at e
  norm_num at e
  have q : 0 ≤ val y := by unfold val; positivity
  have r := nonneg b i
  constructor
  · apply le_of_sq_le_sq _ r
    unfold val
    linarith
  · apply le_of_sq_le_sq _ q
    unfold val
    linarith

def slot (b i : ℕ) := row (tick b (i+1)/512)
def L (b i : ℕ) := val (lane (slot b i) 0)
def U (b i : ℕ) := val (lane (slot b i) 1)
def prevU (b i : ℕ) := if i=0 then (0:ℝ) else val (lane (slot b i) 7)
def deltaL (b i : ℕ) := val (lane (slot b i) (if i=0 then 4 else 2))
def deltaU (b i : ℕ) := val (lane (slot b i) (if i=0 then 5 else 3))

/-- The long first jump and every following increment are different lanes.
No real enclosure is assumed at the preceding node. -/
theorem geometry {b i : ℕ} (hb : b%512=0) (top : b ≤ 8388608)
    (idx : i+1 < nodes b) :
    0 < L b i ∧ L b i ≤ rad b (i+1) ∧ rad b (i+1) ≤ U b i ∧
    rad b i ≤ prevU b i ∧ 0 < deltaL b i ∧
    deltaL b i ≤ rad b (i+1)-rad b i ∧ rad b (i+1)-rad b i ≤ deltaU b i := by
  obtain ⟨lo,hi,time,prior⟩ := entry_index hb top idx
  have test : valid (tick b (i+1)/512) (slot b i) = true := row_ok lo hi
  simp only [valid,decide_eq_true_eq] at test
  obtain ⟨lp,s,t,p,q,dp,dl,du,fp,fl,fu⟩ := test
  obtain ⟨a,c⟩ := sandwich time s t
  refine ⟨val_pos lp,a,c,?_⟩
  unfold prevU deltaL deltaU
  by_cases f : i = 0
  · subst i
    simp only [ite_true,zero,sub_zero]
    exact ⟨le_rfl,val_pos fp,(val_le fl).trans a,c.trans (val_le fu)⟩
  · obtain ⟨l,u⟩ := sandwich (prior.resolve_left f) p q
    simp only [f,ite_false]
    have down := val_le dl
    have up := val_le du
    rw [val_add] at down up
    exact ⟨u,val_pos dp,by linarith only [down,a,u],by linarith only [up,c,l]⟩

def Active (b : ℕ) : Prop :=
  (∃ s t tr w, Listed s t tr ∧ Stored tr w ∧ b = right w) ∨ b ∈ retryEnds

theorem active_grid {b} (h : Active b) : b%512 = 0 ∧ b ≤ 8388608 := by
  rcases h with ⟨s,t,tr,w,ls,st,rfl⟩|r
  · exact ⟨stored_grid ls st,record_top ls st⟩
  · exact ⟨eq_of_beq (List.all_eq_true.mp retries.2.2 b r),
      of_decide_eq_true (List.all_eq_true.mp retry_top b r)⟩

theorem audited_edge {b i} (active : Active b) (idx : i+1 < nodes b) :
    0 < L b i ∧ L b i ≤ rad b (i+1) ∧ rad b (i+1) ≤ U b i ∧
    rad b i ≤ prevU b i ∧ 0 < deltaL b i ∧
    deltaL b i ≤ rad b (i+1)-rad b i ∧ rad b (i+1)-rad b i ≤ deltaU b i :=
  geometry (active_grid active).1 (active_grid active).2 idx

/-- One step using only the table for all h-geometry. The bounds for
the z increments, initial bracket and scalar speed law are separate. -/
theorem audited_A {b i : ℕ} {a z : ℝ → ℝ} {lo hi d D : ℝ}
    (active : Active b) (idx : i+1 < nodes b) (init : a 0 = 0)
    (ca : ContinuousOn (fun x => a x-z x) (Icc (rad b i) (rad b (i+1))))
    (da : ∀ x ∈ Ioo (rad b i) (rad b (i+1)),
      HasDerivAt (fun t => a t-z t) (-(a x/(x+a x))) x)
    (pos : ∀ x ∈ Icc (rad b i) (rad b (i+1)), 0 ≤ a x)
    (ratio : MonotoneOn (fun x => a x/(x+a x)) (Icc (rad b i) (rad b (i+1))))
    (p : 0 ≤ lo) (al : lo ≤ a (rad b i)) (au : a (rad b i) ≤ hi)
    (dp : 0 ≤ d) (dl : d ≤ z (rad b (i+1))-z (rad b i))
    (du : z (rad b (i+1))-z (rad b i) ≤ D) :
    max 0 (grow (L b i) (deltaU b i) (lo+d)) ≤ a (rad b (i+1)) ∧
      a (rad b (i+1)) ≤ if rad b i = 0 then D else D + grow (prevU b i) (deltaL b i) hi := by
  obtain ⟨lp,ll,_,hh,wp,wl,wu⟩ := audited_edge active idx
  exact enclose (active_grid active).1 init ca da pos ratio p al au dp dl du lp ll hh wp.le wl wu


/-- Every edge can now reuse the same 16,468 table rows.  The initial
bracket is exact. The two rounding obligations cover the residual
operations including the addition to the previous endpoint. -/
theorem all_A {b : ℕ} {a z : ℝ → ℝ} {lo hi d D : ℕ → ℝ}
    (active : Active b) (init : a 0 = 0) (startL : lo 0 = 0) (startU : hi 0 = 0)
    (ca : ∀ i, i+1 < nodes b →
      ContinuousOn (fun x => a x-z x) (Icc (rad b i) (rad b (i+1))))
    (da : ∀ i, i+1 < nodes b → ∀ x ∈ Ioo (rad b i) (rad b (i+1)),
      HasDerivAt (fun t => a t-z t) (-(a x/(x+a x))) x)
    (pos : ∀ i, i+1 < nodes b → ∀ x ∈ Icc (rad b i) (rad b (i+1)), 0 ≤ a x)
    (ratio : ∀ i, i+1 < nodes b →
      MonotoneOn (fun x => a x/(x+a x)) (Icc (rad b i) (rad b (i+1))))
    (increments : ∀ i, i+1 < nodes b →
      0 ≤ d i ∧ d i ≤ z (rad b (i+1))-z (rad b i) ∧ z (rad b (i+1))-z (rad b i) ≤ D i)
    (low : ∀ i, i+1 < nodes b →
      0 ≤ lo (i+1) ∧ lo (i+1) ≤ max 0 (grow (L b i) (deltaU b i) (lo i+d i)))
    (high : ∀ i, i+1 < nodes b →
      (if i = 0 then D i else D i + grow (prevU b i) (deltaL b i) (hi i)) ≤ hi (i+1)) :
    ∀ j, j < nodes b → lo j ≤ a (rad b j) ∧ a (rad b j) ≤ hi j := by
  intro j
  induction j with
  | zero => intro _; simp only [zero,startL,startU,init,le_refl,and_self]
  | succ i ih =>
    intro ii
    obtain ⟨l,u⟩ := ih (by omega)
    obtain ⟨dp,dl,du⟩ := increments i ii
    have lp : 0 ≤ lo i := by
      cases i with
      | zero => exact startL.ge
      | succ j => exact (low j (by omega)).1
    obtain ⟨ll,uu⟩ := audited_A active ii init (ca i ii) (da i ii) (pos i ii)
      (ratio i ii) lp l u dp dl du
    have eq : rad b i = 0 ↔ i = 0 := by
      cases i with
      | zero => exact iff_of_true (zero b) rfl
      | succ j =>
        have r := (nonneg b j).trans_lt (strict b j)
        exact iff_of_false r.ne' (Nat.succ_ne_zero _)
    simp only [eq] at uu
    exact ⟨(low i ii).2.trans ll,uu.trans (high i ii)⟩


end T4.Rad
#print axioms T4.Rad.sandwich
#print axioms T4.Rad.geometry
#print axioms T4.Rad.active_grid
#print axioms T4.Rad.audited_edge
#print axioms T4.Rad.audited_A

#print axioms T4.Rad.all_A
