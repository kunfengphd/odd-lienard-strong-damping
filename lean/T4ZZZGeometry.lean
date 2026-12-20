import T4ZZZCycles
import Mathlib.Data.Finset.Max

noncomputable section
open Set Polynomial
namespace T4.Multiplicity.Geometry

/-! A sign-changing root u of P labels the (closed) height interval
from u/2 to the next turn, or the final ray. The shared endpoint
belongs to both adjacent intervals. -/
def arc (S : Finset ℝ) (u : ℝ) : Set ℝ :=
  {t | u ≤ 2*t ∧ ∀ v ∈ S, u < v → 2*t ≤ v}

/-- f is the first root. The exclusion says that every candidate is
strictly past some later root, also excluding the right endpoint of
the second interval. Monotonicity is needed only on the clipped arcs. -/
structure Shape (S : Finset ℝ) (G : ℝ → ℝ) (f a B : ℝ) : Prop where
  first : f ∈ S
  least : ∀ u ∈ S, f ≤ u
  exclusion : ∀ t ∈ Icc a B, G t = 0 → ∃ u ∈ S, f < u ∧ u < 2*t
  monotone : ∀ u ∈ S, f < u →
    StrictMonoOn G (Icc a B ∩ arc S u) ∨ StrictAntiOn G (Icc a B ∩ arc S u)

variable {P : Polynomial ℝ} {S H U : Finset ℝ} {G E L w M α : ℝ → ℝ}
  {a b c t u f B : ℝ} {k d : ℕ}

theorem Shape.preceding (h : Shape S G f a B) (ht : t ∈ Icc a B)
    (gz : G t = 0) :
    ∃ u ∈ S, f < u ∧ u < 2*t ∧ t ∈ arc S u := by
  obtain ⟨v,hv,fv,vt⟩ := h.exclusion t ht gz
  let T := S.filter (fun r => r < 2*t)
  have vm : v ∈ T := Finset.mem_filter.mpr ⟨hv,vt⟩
  have ne : T.Nonempty := ⟨v,vm⟩
  let z := T.max' ne
  have zh := Finset.mem_filter.mp (T.max'_mem ne)
  have vz : v ≤ z := T.le_max' v vm
  refine ⟨z,zh.1,fv.trans_le vz,zh.2,zh.2.le,?_⟩
  intro y hy zy
  by_contra! ylt
  have ym : y ∈ T := Finset.mem_filter.mpr ⟨hy,ylt⟩
  exact (not_lt_of_ge (T.le_max' y ym)) zy

/-- Every charged root has a concrete earlier zero on its own closed arc. -/
def Occupied (S : Finset ℝ) (G : ℝ → ℝ) (f a b : ℝ) (U : Finset ℝ) : Prop :=
  ∀ u ∈ U, u ∈ S ∧ f < u ∧ ∃ y ∈ Icc a b, G y = 0 ∧ y ∈ arc S u

theorem Occupied.fresh (v : Occupied S G f a b U) (h : Shape S G f a B)
    (bt : b < t) (tB : t ≤ B) (gz : G t = 0) (tu : t ∈ arc S u) :
    u ∉ U := by
  intro mem
  obtain ⟨us,fu,y,⟨ay,yb⟩,gy,yu⟩ := v u mem
  have yt := yb.trans_lt bt
  have hy : y ∈ Icc a B ∩ arc S u := ⟨⟨ay,yt.le.trans tB⟩,yu⟩
  have ht : t ∈ Icc a B ∩ arc S u := ⟨⟨ay.trans yt.le,tB⟩,tu⟩
  rcases h.monotone u us fu with inc | dec
  · exact (inc hy ht yt).ne (gy.trans gz.symm)
  · exact (dec hy ht yt).ne (gz.trans gy.symm)

theorem Occupied.extend (v : Occupied S G f a b U) (bc : b ≤ c) :
    Occupied S G f a c U := by
  intro y hy
  obtain ⟨ys,fy,z,⟨az,zb⟩,hz⟩ := v y hy
  exact ⟨ys,fy,z,⟨az,zb.trans bc⟩,hz⟩

theorem Occupied.add (v : Occupied S G f a b U) (us : u ∈ S) (fu : f < u)
    (ht : t ∈ Icc a b) (gz : G t = 0) (tu : t ∈ arc S u) :
    Occupied S G f a b (insert u U) := by
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | old
  · exact ⟨us,fu,t,ht,gz,tu⟩
  · exact v y old

theorem Occupied.slots (v : Occupied S G f a b U) (first : f ∈ S) :
    U.card ≤ S.card - 1 := by
  have sub : U ⊆ S.erase f := by
    intro y hy
    obtain ⟨ys,fy,_⟩ := v y hy
    exact Finset.mem_erase.mpr ⟨fy.ne',ys⟩
  simpa only [Finset.card_erase_of_mem first] using Finset.card_le_card sub

/-- Interior, turning, even matched and deleted windows respectively. -/
inductive Kind where
  | one | turn | high | drop

def cost : Kind → ℕ
  | .one => 1
  | .turn => 2
  | .high => 3
  | .drop => 0

def del : Kind → ℕ
  | .drop => 1
  | _ => 0

def mark (H : Finset ℝ) (t : ℝ) : Kind → Finset ℝ
  | .high => insert (2*t) H
  | _ => H

/-- A drop inserts a gap for E, then a surviving point at the right
endpoint. In particular the right endpoint is free of zeros of L. -/
def test (P : Polynomial ℝ) (S : Finset ℝ) (E L : ℝ → ℝ) (b c t : ℝ) : Kind → Prop
  | .one => Cap L b c 1
  | .turn => 2*t ∈ S ∧ Cap L b c 2
  | .high => 2*t ∉ S ∧ 2 ≤ rootMultiplicity (2*t) P ∧ Cap L b c 3
  | .drop => (∀ x ∈ Icc b c, E x ≠ 0) ∧ L c ≠ 0

/-- An actual sweep of the height interval. G need not vanish at the
cut points. Every paid window has its own strictly interior zero of G.
Arbitrary zero-free bridges for L may be inserted. -/
inductive Sweep (P : Polynomial ℝ) (S : Finset ℝ) (G E L : ℝ → ℝ) (a : ℝ) :
    ℝ → ℕ → ℕ → Finset ℝ → Prop where
  | start {b : ℝ} (ab : a ≤ b) (clear : ∀ y ∈ Icc a b, L y ≠ 0) :
      Sweep P S G E L a b 0 0 ∅
  | bridge {b c : ℝ} {k d : ℕ} {H : Finset ℝ} (v : Sweep P S G E L a b k d H)
      (bc : b ≤ c) (clear : ∀ y ∈ Icc b c, L y ≠ 0) :
      Sweep P S G E L a c k d H
  | window {b c t : ℝ} {k d : ℕ} {H : Finset ℝ} (v : Sweep P S G E L a b k d H)
      (bt : b < t) (tc : t < c) (gz : G t = 0) (i : Kind)
      (localTest : test P S E L b c t i) :
      Sweep P S G E L a c (k+cost i) (d+del i) (mark H t i)

/-- Stores actual roots 2t, not just the number of exceptional heights. -/
def Matched (P : Polynomial ℝ) (S H : Finset ℝ) (b : ℝ) : Prop :=
  ∀ y ∈ H, y ∉ S ∧ 2 ≤ rootMultiplicity y P ∧ y ≤ 2*b

theorem Matched.extend (v : Matched P S H b) (bc : b ≤ c) : Matched P S H c := by
  intro y hy
  obtain ⟨n,m,l⟩ := v y hy
  exact ⟨n,m,l.trans (by linarith)⟩

theorem Sweep.place (v : Sweep P S G E L a b k d H) (shape : Shape S G f a B)
    (bB : b ≤ B) :
    a ≤ b ∧ Matched P S H b ∧
    ∃ U, Occupied S G f a b U ∧ Sites U.card k d H.card := by
  induction v with
  | start ab _ =>
    refine ⟨ab,by simp [Matched],∅,by simp [Occupied],?_⟩
    simpa only [Finset.card_empty] using Sites.nil
  | bridge _ bc _ ih =>
    obtain ⟨ab,hH,U,occ,sites⟩ := ih (bc.trans bB)
    exact ⟨ab.trans bc,hH.extend bc,U,occ.extend bc,sites⟩
  | @window b c t k d H _ bt tc gz i localTest ih =>
    have bc := (bt.trans tc).le
    have tB := tc.le.trans bB
    obtain ⟨ab,hH,U,occ,sites⟩ := ih (bc.trans bB)
    have at' := ab.trans bt.le
    obtain ⟨u,us,fu,ut,tu⟩ := shape.preceding ⟨at',tB⟩ gz
    have fresh := occ.fresh shape bt tB gz tu
    have new := (occ.extend bc).add us fu ⟨at',tc.le⟩ gz tu
    have HC := hH.extend bc
    have q : (insert u U).card = U.card+1 := Finset.card_insert_of_notMem fresh
    refine ⟨ab.trans bc,?_⟩
    cases i with
    | one =>
      refine ⟨HC,insert u U,new,?_⟩
      rw [q]
      exact sites.simple
    | turn =>
      have here : t ∈ arc S (2*t) := ⟨le_rfl,fun _ _ h => h.le⟩
      have rhs := occ.fresh shape bt tB gz here
      have other : 2*t ∉ insert u U := by
        simpa only [Finset.mem_insert,not_or] using And.intro ut.ne' rhs
      have both := new.add localTest.1 (fu.trans ut) ⟨at',tc.le⟩ gz here
      refine ⟨HC,insert (2*t) (insert u U),both,?_⟩
      rw [Finset.card_insert_of_notMem other,q]
      exact sites.turn
    | high =>
      have hx : 2*t ∉ H := by
        intro mem
        have := (hH (2*t) mem).2.2
        linarith
      have hc : Matched P S (insert (2*t) H) c := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | old
        · exact ⟨localTest.1,localTest.2.1,by linarith⟩
        · exact HC y old
      refine ⟨hc,insert u U,new,?_⟩
      rw [q,mark,Finset.card_insert_of_notMem hx]
      exact sites.exceptional
    | drop =>
      refine ⟨HC,insert u U,new,?_⟩
      rw [q]
      exact sites.deleted

theorem pad_sites {m h r : ℕ} (s : Sites m k d h) (mr : m ≤ r) : Sites r k d h := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le mr
  clear mr
  induction n with
  | zero => exact s
  | succ _ ih => exact ih.unused

/-- Adjacent local bounds must be merged before Rolle is used. A new
component is opened only at a gap free of E-zeros. -/
inductive Blocks (E L : ℝ → ℝ) : ℝ → ℝ → ℕ → ℕ → Prop where
  | first {a b : ℝ} {k : ℕ} (ab : a ≤ b) (cap : Cap L a b k) :
      Blocks E L a b k 0
  | more {a c e b : ℝ} {k j d : ℕ} (p : Blocks E L a c k d)
      (ce : c ≤ e) (gap : ∀ y ∈ Icc c e, E y ≠ 0)
      (eb : e ≤ b) (cap : Cap L e b j) :
      Blocks E L a b (k+j) (d+1)

theorem Blocks.ordered (v : Blocks E L a b k d) : a ≤ b := by
  induction v with
  | first ab _ => exact ab
  | more _ ce _ eb _ ih => exact ih.trans (ce.trans eb)

theorem Blocks.append {j : ℕ} (v : Blocks E L a b k d) (bc : b ≤ c)
    (bound : Cap L b c j) : Blocks E L a c (k+j) d := by
  cases v with
  | first ab cap => exact .first (ab.trans bc) (join_cap cap bound)
  | more p ce gap eb cap =>
    rw [Nat.add_assoc]
    exact .more p ce gap (eb.trans bc) (join_cap cap bound)

theorem Sweep.blocks (v : Sweep P S G E L a b k d H) :
    Blocks E L a b k d := by
  induction v with
  | start ab clear => exact .first ab (empty_cap clear)
  | bridge _ bc clear ih => exact ih.append bc (empty_cap clear)
  | window _ bt tc _ i localTest ih =>
    have bc := (bt.trans tc).le
    cases i with
    | one => exact ih.append bc localTest
    | turn => exact ih.append bc localTest.2
    | high => exact ih.append bc localTest.2.2
    | drop =>
      refine .more ih bc localTest.1 le_rfl (empty_cap ?_)
      intro y hy
      rw [le_antisymm hy.2 hy.1]
      exact localTest.2

theorem restrict_slope {p q : ℝ} (h : Slope E L w a b) (sub : Icc p q ⊆ Icc a b) :
    Slope E L w p q :=
  ⟨fun x hx => h.logAnalytic x (sub hx),fun x hx => h.weightAnalytic x (sub hx),
    fun x hx => h.nz x (sub hx),fun x hx => h.identity x (sub hx)⟩

theorem Blocks.regions (v : Blocks E L a b k d)
    (hc : ContinuousOn E (Icc a b)) (sl : Slope E L w a b) :
    Regions E L w a b k d := by
  induction v with
  | first ab cap => exact .first (.regular ab hc sl cap)
  | @more c e b k j d p ce gap eb cap ih =>
    have left : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl (ce.trans eb)
    have right : Icc e b ⊆ Icc a b := Icc_subset_Icc (p.ordered.trans ce) le_rfl
    exact .more (ih (hc.mono left) (restrict_slope sl left)) ce gap
      (.regular eb (hc.mono right) (restrict_slope sl right) cap)

/-- A geometric version of the global bound. The input has no Sites,
Regions, auxiliary degree inequality or cardinality bound. H is created by
inserting the actual roots 2t of the high windows into the empty set. -/
theorem count {D : Set ℝ} {n : ℕ} {x : ℝ}
    (shape : Shape S G f a b) (sign : ∀ y ∈ S, 1 ≤ rootMultiplicity y P)
    (plan : Sweep P S G E L a b k d H)
    (hc : ContinuousOn E (Icc a b)) (sl : Slope E L w a b)
    (regular : Regular E M α a b) (mono : StrictMonoOn M D)
    (r : FullReturns M α D b x n) (ax : a ≤ x) :
    n ≤ S.card+2*H.card ∧ n ≤ min P.natDegree (3*S.card-2) := by
  obtain ⟨_,hH,U,occ,sites⟩ := plan.place shape le_rfl
  have pos := Finset.card_pos.mpr (show S.Nonempty from ⟨f,shape.first⟩)
  have dis : Disjoint S H := Finset.disjoint_left.mpr fun _ ys yh => (hH _ yh).1 ys
  exact full_count P S H pos dis sign (fun _ yh => (hH _ yh).2.1)
    (pad_sites sites (occ.slots shape.first)) (plan.blocks.regions hc sl)
    regular mono r ax

end T4.Multiplicity.Geometry

#print axioms T4.Multiplicity.Geometry.Shape.preceding
#print axioms T4.Multiplicity.Geometry.Occupied.fresh
#print axioms T4.Multiplicity.Geometry.Occupied.slots
#print axioms T4.Multiplicity.Geometry.Sweep.place
#print axioms T4.Multiplicity.Geometry.Sweep.blocks
#print axioms T4.Multiplicity.Geometry.Blocks.regions
#print axioms T4.Multiplicity.Geometry.count

