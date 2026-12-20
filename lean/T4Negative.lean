import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace T4.Negative

/-! Algebra of the negative-branch contact test. The numerical hypotheses
come from the separate analytic estimates on the three arcs. We work
with scaled moments so that the inequalities remain polynomial. -/

/-- Ratios A = t N_t / N, B = t² N_tt / N, L = t V_t / V
and K = t² V_tt / V control both derivatives of Q = VN with
respect to F, where differentiation is by V times d/dt. -/
theorem jetBounds {m A B L K : ℝ} (hm : 1000 ≤ m)
    (ha : 999/1000*m ≤ A) (hb : A ≤ 1001/1000*m)
    (hc : 996/1000*m^2 ≤ B)
    (hl : -(11/10) ≤ L) (hu : L ≤ 11/10) (hk : -m ≤ K) :
    997/1000*m ≤ A+L ∧ A+L ≤ 1003/1000*m ∧
    99/100*m^2 ≤ B + 3*L*A + L^2 + K := by
  have pm : 0 < m := by linarith only [hm]
  have pa : 0 ≤ A := by linarith only [hm,ha]
  have s := mul_le_mul_of_nonneg_right hl pa
  have t := mul_le_mul_of_nonneg_right hm pm.le
  refine ⟨by linarith only [hm,ha,hl], by linarith only [hm,hb,hu], ?_⟩
  linarith only [pm,hb,hc,hk,s,t,sq_nonneg L]

/-- Transfer normalised derivative bounds to Q_F and Q_FF. -/
theorem jetTransfer {m t N V R S D E : ℝ}
    (hm : 1000 ≤ m) (ht : 0 < t) (hu : t ≤ 103/100)
    (hn : 0 < N) (hv : 1348/1000 ≤ V)
    (hr : 997/1000*m ≤ R) (hr' : R ≤ 1003/1000*m)
    (hs : 99/100*m^2 ≤ S)
    (hd : t*D = V^2*N*R) (he : t^2*E = V^3*N*S) :
    175/100*m*N ≤ D ∧ 128/100*m*D ≤ E := by
  have pm : 0 < m := by linarith only [hm]
  have pv : 0 < V := by linarith only [hv]
  have v2 : (1348/1000:ℝ)^2 ≤ V^2 := by
    have h := mul_le_mul_of_nonneg_right hv pv.le
    linarith only [h,hv]
  have p := mul_pos (sq_pos_of_pos pv) hn
  constructor
  · have a := mul_le_mul_of_nonneg_left hr p.le
    have b := mul_le_mul_of_nonneg_right v2 (mul_pos pm hn).le
    have c := mul_le_mul_of_nonneg_right hu (mul_pos pm hn).le
    apply le_of_mul_le_mul_left _ ht
    linarith only [a,b,c,hd,mul_pos pm hn]
  · have s := sq_pos_of_pos pm
    have a := mul_le_mul_of_nonneg_left hs pv.le
    have b := mul_le_mul_of_nonneg_right hv s.le
    have c := mul_le_mul_of_nonneg_left hr' (mul_pos ht pm).le
    have d := mul_le_mul_of_nonneg_right hu s.le
    have k : 128/100*m*t*R ≤ V*S := by linarith only [a,b,c,d,s]
    have v := mul_le_mul_of_nonneg_left k p.le
    have w := congrArg (fun z : ℝ => m*t*z) hd
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    linarith only [v,w,he]

/-- The value identities have been used to write the outgoing terms as
W - (P - Q) and W - d. Here I is I_a - q² I_i, and X and Y are the
positive terms X'² |h'(X)| and Y₀'² |h'(Y₀)|. -/
theorem contact {P Q d W I X Y D : ℝ}
    (slope : (P^2 - d^2)/2 - 3*I - D + (P-Q)*(W-(P-Q)) - Y =
        d*(W-d) - X) :
    D - P*Q + Q^2/2 = (W - ((P-Q)+d)/2)*(P-d-Q) - 3*I + X - Y := by
  linarith only [slope]

/-- The last scalar estimate, with G = F². -/
theorem scalar {G X H : ℝ}
    (hg : 0 < G) (hu : G ≤ 413/100)
    (hx : 70/100*G ≤ X*(G+42/10))
    (hh : 36/10 - 105/100*G + X*G ≤ H*G) : 15/100 < H := by
  by_contra! bad
  have e := hh.trans (mul_le_mul_of_nonneg_right bad hg.le)
  have u := mul_le_mul_of_nonneg_right e (show 0 ≤ G+42/10 by linarith only [hg])
  have v := mul_le_mul_of_nonneg_right hx hg.le
  have w := mul_le_mul_of_nonneg_right hu hg.le
  linarith only [u,v,w,hu]

/-- A moving tangency forces a large sum of the first derivative and
the rescaled correction. B stands for W - ((P - Q) + d) / 2. -/
theorem moving {m F δ P Q d B I X Y D : ℝ}
    (hm : 1000 ≤ m) (hδ : 999/1000 ≤ m*δ)
    (hf : 141/100 ≤ F) (hu : F ≤ 203/100)
    (hq : 0 ≤ Q) (hp : Q ≤ P) (hd : d ≤ P)
    (bl : 984/1000*m*F ≤ B) (bu : B ≤ 1005/1000*m*F)
    (gap : 382/100*δ ≤ F^3*(P-d)) (hi : 3*I*F^2 ≤ 465/10000)
    (hx : 70/100*F^2 ≤ X*(F^2+42/10)) (hy : Y ≤ 105/100)
    (he : D - P*Q + Q^2/2 = B*(P-d-Q) - 3*I + X - Y) :
    15/100 < D + 1005/1000*m*F*Q := by
  have pm : 0 < m := by linarith only [hm]
  have pf : 0 < F := by linarith only [hf]
  have ps : 0 < F^2 := pow_pos pf _
  apply scalar ps _ hx
  · have a := mul_le_mul_of_nonneg_left gap pm.le
    have b := mul_le_mul_of_nonneg_right bl
      (mul_nonneg ps.le (sub_nonneg.mpr hd))
    have c := mul_le_mul_of_nonneg_right bu (mul_nonneg ps.le hq)
    have e := mul_le_mul_of_nonneg_right hp (mul_nonneg ps.le hq)
    have f := mul_le_mul_of_nonneg_right hy ps.le
    have g := congrArg (fun t : ℝ => t*F^2) he
    have j := mul_nonneg ps.le (sq_nonneg Q)
    linarith only [a,b,c,e,f,g,j,hδ,hi]
  · have a := mul_le_mul_of_nonneg_right hu pf.le
    linarith only [a,hu]

/-- Constant levels use only the terminal arc and the initial correction. -/
theorem fixedLevel {m F P Q I D : ℝ}
    (hm : 1000 ≤ m) (hf : 141/100 ≤ F)
    (hq : 0 ≤ Q) (hp : 1 ≤ F*P) (hi : I ≤ 1)
    (he : -3*I + 985/1000*m*F*(P-Q) - 105/100 ≤ D) :
    15/100 < D + 1005/1000*m*F*Q := by
  have pm : 0 < m := by linarith only [hm]
  have pf : 0 < F := by linarith only [hf]
  have a := mul_le_mul_of_nonneg_left hp pm.le
  have b := mul_nonneg (mul_pos pm pf).le hq
  linarith only [he,hi,a,b,hm]

/-- In either case the differential growth estimates amplify the lower
bound on the sum into a bound on the second derivative. -/
theorem amplify {m F Q D E : ℝ}
    (hm : 1000 ≤ m) (hu : F ≤ 203/100) (hq : 0 ≤ Q)
    (h : 15/100 < D + 1005/1000*m*F*Q)
    (h1 : 8/10*m*Q ≤ D) (h2 : 128/100*m*D ≤ E) :
    4/100 < D ∧ 50 < E := by
  have pm : 0 < m := by linarith only [hm]
  have a := mul_le_mul_of_nonneg_right hu (mul_nonneg pm.le hq)
  have d : 4/100 < D := by linarith only [a,h,h1]
  have b := mul_lt_mul_of_pos_left d pm
  exact ⟨d,by linarith only [b,h2,hm]⟩

/-- Z is the second derivative of the difference. U and V collect
the two nonnegative outgoing errors, and R is P_a'' - q³ P_i''. -/
theorem strictBend {F E R U V Z : ℝ}
    (hf : 141/100 ≤ F) (he : 50 < E)
    (hr : R*F^3 ≤ 91/10) (hu : U ≤ 7) (hv : V ≤ 4)
    (hz : Z ≤ R - E + U + V) : Z < 0 := by
  have f : 1 ≤ F := by linarith only [hf]
  have g : 1 ≤ F^3 := one_le_pow₀ f
  by_contra! bad
  have p : 0 ≤ R := by linarith only [hu,hv,he,hz,bad]
  have d := mul_le_mul_of_nonneg_left g p
  linarith only [hu,hv,he,hz,bad,d,hr]

end T4.Negative

#print axioms T4.Negative.jetBounds
#print axioms T4.Negative.jetTransfer
#print axioms T4.Negative.contact
#print axioms T4.Negative.scalar
#print axioms T4.Negative.moving
#print axioms T4.Negative.fixedLevel
#print axioms T4.Negative.amplify
#print axioms T4.Negative.strictBend
