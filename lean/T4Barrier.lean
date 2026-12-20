import T4Envelope

namespace T4

/-- Either sign orientation is allowed. The chosen positive crest is H,
    the opposite absolute depth N. -/
theorem large_depth {a b H N e X R c : ℝ} (s : ShotBounds a b H N e X)
    (hit : a = b) (he : 0 < e) (hX : X ≤ R) (hc : c ≤ H)
    (large : 2 * R ≤ e * c) : c / 2 ≤ N := by
  have h := (abs_le.mp (balance s hit)).2
  by_contra! hlt
  nlinarith [mul_pos he (show 0 < H-N-c/2 by linarith)]

/-- The two contributions are bounds on the integral on a fixed positive
    strip and on its complement, after clearing a positive denominator. -/
theorem strip_depth {N c C a I J : ℝ}
    (hC : 0 < C) (strip : c*a ≤ 2*C*I)
    (rest : -(2*C*N) ≤ J) (hit : I+J = 0) :
    c*a ≤ 4*C^2*N := by
  nlinarith [mul_le_mul_of_nonneg_left rest hC.le]

/-- A quantitative barrier with a common target depth in both regimes. -/
theorem uniform_depth {u v H N e X R c C a δ : ℝ}
    (s : ShotBounds u v H N e X) (hit : u = v) (he : 0 < e)
    (hX : X ≤ R) (hc : c ≤ H) (hC : 0 < C)
    (hs : e*c < 2*R → ∃ I J : ℝ, c*a ≤ 2*C*I ∧ -(2*C*N) ≤ J ∧ I+J=0)
    (d₁ : δ < c/2) (d₂ : 4*C^2*δ < c*a) : δ < N := by
  rcases le_or_gt (2*R) (e*c) with hh|hh
  · exact d₁.trans_le (large_depth s hit he hX hc hh)
  obtain ⟨I,J,hI,hJ,h⟩ := hs hh
  have ht := d₂.trans_le (strip_depth hC hI hJ h)
  exact lt_of_mul_lt_mul_left ht (by nlinarith [sq_nonneg C])

/-- The last count uses the disjoint inner/outer split. -/
theorem split_budget {n m inner outer : ℕ}
    (hi : inner ≤ m) (ho : outer + m ≤ n) : inner + outer ≤ n := by omega

/-- The exact integrated comparison polynomial for the first valley. -/
theorem valley_identity (a b : ℝ) :
    a*b - (a+b)*b/3 + b^2/5 = 2*b*(5*a-b)/15 := by ring

theorem valley_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ 5*a) :
    0 ≤ a*b - (a+b)*b/3 + b^2/5 := by
  rw [valley_identity]
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)

/-- The endpoint comparison after bounding the two lobes of the Abel integral. -/
theorem abel_bound {g D A B a b : ℝ} (hg : 4 * D * A * B ≤ g)
    (hD : 0 ≤ D) (ha : 0 < a) (haA : a ≤ A) (hb : 0 ≤ b) (hbB : b ≤ B) :
    0 ≤ g/a - 4*D*b := by
  apply sub_nonneg.mpr
  apply (le_div_iff₀ ha).2
  calc
    4*D*b*a = (4*D)*(a*b) := by ring
    _ ≤ (4*D)*(A*B) := mul_le_mul_of_nonneg_left
        (mul_le_mul haA hbB hb (ha.le.trans haA)) (by linarith)
    _ = 4*D*A*B := by ring
    _ ≤ g := hg

/-- A bound of five and even total order imply at most four. -/
theorem parity_drop {left right : ℕ} (hl : left ≤ 3) (hr : right ≤ 2)
    (pe : (left+right)%2 = 0) : left+right ≤ 4 := by omega

end T4

#print axioms T4.large_depth
#print axioms T4.strip_depth
#print axioms T4.uniform_depth
#print axioms T4.split_budget
#print axioms T4.valley_identity
#print axioms T4.valley_nonneg
#print axioms T4.abel_bound
#print axioms T4.parity_drop
