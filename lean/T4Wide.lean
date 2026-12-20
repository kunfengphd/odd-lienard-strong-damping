import T4ZeroWindow

noncomputable section
open Set MeasureTheory
namespace T4.Oscillation
variable {shift : ℕ}

/-- A list of n strictly ordered witnesses, starting with a positive value.
Each successive witness reverses the preceding sign. -/
def Alternates (X : ℝ) : ℕ → ℝ → (ℝ → ℝ) → Prop
  | 0, _, _ => True
  | n+1, a, f => ∃ x ∈ Ioc a X, 0 < f x ∧ Alternates X n x (-f)

variable {X a : ℝ} {f g : ℝ → ℝ} {n : ℕ}

theorem signs_transfer (h : Alternates X n a f)
    (agree : ∀ x ∈ Ioc a X, (0 < f x → 0 < g x) ∧ (f x < 0 → g x < 0)) :
    Alternates X n a g := by
  induction n generalizing a f g with
  | zero => trivial
  | succ n ih =>
    rw [Alternates] at h ⊢
    obtain ⟨x,hx,hp,ht⟩ := h
    refine ⟨x,hx,(agree x hx).1 hp,ih ht ?_⟩
    intro y hy
    obtain ⟨p,q⟩ := agree y ⟨hx.1.trans hy.1,hy.2⟩
    simp only [Pi.neg_apply, neg_pos, neg_neg_iff_pos]
    exact ⟨q,p⟩

theorem any_turns (h : Window shift X f n) : Alternates X n 0 f := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    rw [Alternates]
    cases n with
    | zero =>
      obtain ⟨x,hx,hp⟩ := pos_ne h
      exact ⟨x,hx,hp,by trivial⟩
    | succ n =>
      have hg := ih (go h)
      rw [Alternates] at hg
      obtain ⟨y,hy,hp,ht⟩ := hg
      have mem : y ∈ positive X (cut f (edge X f)) := ⟨hy,hp⟩
      obtain ⟨x,hx,hxy⟩ := prior h mem
      have he := on_right mem
      refine ⟨x,hx.1,hx.2,?_⟩
      rw [Alternates,neg_neg]
      refine ⟨y,⟨hxy,hy.2⟩,neg_pos.mpr (cut_neg (edge_pos h) he hp),?_⟩
      apply signs_transfer ht
      intro z hz
      simp only [Pi.neg_apply, neg_pos, neg_neg_iff_pos]
      exact ⟨cut_pos (edge_pos h) (he.trans hz.1),cut_neg (edge_pos h) (he.trans hz.1)⟩

def EndsPositive (X : ℝ) (f : ℝ → ℝ) :=
  ∀ x ∈ Ioc (0:ℝ) X, f x < 0 → ∃ y ∈ Ioc x X, 0 < f y

theorem even_extra (h : Alternates X (2*n) a f) (ha : 0 ≤ a)
    (hn : f a < 0) (hX : a ≤ X) (tail : EndsPositive X f)
    (start : ∃ y ∈ Ioc (0:ℝ) X, 0 < f y) :
    Alternates X (2*n+1) a f := by
  induction n generalizing a with
  | zero =>
    rw [Nat.mul_zero, Alternates]
    have hp : ∃ y ∈ Ioc a X, 0 < f y := by
      rcases ha.eq_or_lt with he | hl
      · exact he ▸ start
      · exact tail a ⟨hl,hX⟩ hn
    obtain ⟨x,hx,hs⟩ := hp
    exact ⟨x,hx,hs,by trivial⟩
  | succ n ih =>
    rw [Nat.mul_succ, Alternates] at h
    obtain ⟨x,hx,hp,ht⟩ := h
    rw [Alternates] at ht
    obtain ⟨y,hy,hm,hs⟩ := ht
    rw [neg_neg] at hs
    rw [Nat.mul_succ,Alternates]
    refine ⟨x,hx,hp,?_⟩
    rw [Alternates,neg_neg]
    exact ⟨y,hy,hm,ih hs ((ha.trans hx.1.le).trans hy.1.le)
      (neg_pos.mp hm) hy.2⟩

theorem even_window {m : ℕ} (h : Window shift X f (2*(m+1))) (tail : EndsPositive X f) :
    Alternates X (2*(m+1)+1) 0 f := by
  refine even_extra (any_turns h) le_rfl h.hn h.hx.le tail ?_
  rw [Nat.mul_succ] at h
  exact pos_ne h

end T4.Oscillation
#print axioms T4.Oscillation.signs_transfer
#print axioms T4.Oscillation.any_turns
#print axioms T4.Oscillation.even_extra
#print axioms T4.Oscillation.even_window
