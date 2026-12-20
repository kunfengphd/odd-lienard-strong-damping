import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace T4.Scales

/-- Normalized integral comparison, with both denominators cleared. -/
theorem moment {N T I : ℝ} (hN : 0 ≤ N) (h : N < 1) (ht : 0 ≤ T)
    (area : 4*I ≤ N*T^2) (length : T*(1-N) ≤ 2) :
    (1-N)^2 * I ≤ N := by
  have hs : (T*(1-N))^2 ≤ 4 := by
    nlinarith [mul_nonneg ht (sub_nonneg.mpr h.le),
      mul_nonneg (sub_nonneg.mpr length)
        (show 0 ≤ 2+T*(1-N) by linarith [mul_nonneg ht (sub_nonneg.mpr h.le)])]
  linarith [mul_le_mul_of_nonneg_left hs hN,
    mul_le_mul_of_nonneg_left area (sq_nonneg (1-N))]

theorem ninth_balance {N T I : ℝ} (hN : 0 ≤ N) (ht : 0 ≤ T)
    (area : 4*I ≤ N*T^2) (length : T*(1-N) ≤ 2)
    (window : (97/100)*(57/100)/81 ≤ I) : 1/150 ≤ N := by
  by_contra! h
  have hi := moment hN (show N < 1 by linarith) ht area length
  have hs : (149/150 : ℝ)^2 ≤ (1-N)^2 := by nlinarith [sq_nonneg N]
  linarith [mul_le_mul hs window (by norm_num : (0:ℝ) ≤ (97/100)*(57/100)/81)
    (sq_nonneg (1-N))]

theorem all_balance {N T I d : ℝ} (hN : 0 ≤ N) (ht : 0 ≤ T)
    (area : 4*I ≤ N*T^2) (length : T*(1-N) ≤ 2)
    (hd : 9 ≤ d) (window : 9/20 ≤ d*I) : 2/5 ≤ d*N := by
  by_contra! h
  have hsmall : N < 2/45 := by nlinarith
  have hi := moment hN (show N < 1 by linarith) ht area length
  have hs : (43/45 : ℝ)^2 ≤ (1-N)^2 := by nlinarith [sq_nonneg N]
  linarith [mul_le_mul hs window (by norm_num : (0:ℝ) ≤ 9/20) (sq_nonneg (1-N)),
    mul_le_mul_of_nonneg_left hi (show 0 ≤ d by linarith)]

/-- M is the largest absolute primitive value, N its depth in the opposite
    direction. A large excursion J after a prefix bounded by H forces N>H. -/
theorem barrier {M N J H k : ℝ} (hm : J-H ≤ M) (hn : k*M ≤ N)
    (hk : 0 < k) (small : (1+k)*H < k*J) : H < N := by
  linarith [mul_le_mul_of_nonneg_left hm hk.le]

theorem quartic_barrier {M N J H : ℝ} (hm : J-H ≤ M) (hn : M ≤ 150*N)
    (small : 151*H < J) : H < N := by linarith

noncomputable def a : ℝ := 1/256
theorem gap_one :
    151*(a*(1/16)*(1+a)^3) < 16/315 - 16*a/35 := by norm_num [a]

theorem gap_two :
    151*(4*a^2*(1/16)*(1+a)^2) < (1/9-a)^2*(3/4)^2/6 := by norm_num [a]

theorem gap_three :
    151*(8*a^3*(1/16)*(1+a)) < (1/9-a)^3*(1-16/81)/9 := by norm_num [a]

/-- If all three gaps fail, the product cannot be tiny. -/
theorem product_gap {r s t u : ℝ}
    (hi : 1/4 ≤ u) (h : r*s*t*u ≤ (1/2:ℝ)^56) :
    256*r ≤ s ∨ 256*s ≤ t ∨ 256*t ≤ u := by
  by_contra! d
  obtain ⟨hr,hs,ht⟩ := d
  have ht' : (1:ℝ)/1024 < t := by linarith
  have hs' : (1:ℝ)/262144 < s := by linarith
  have hr' : (1:ℝ)/67108864 < r := by linarith
  have hrs : (1:ℝ)/67108864*(1/262144) < r*s :=
    (mul_lt_mul_of_pos_right hr' (by norm_num : (0:ℝ)<1/262144)).trans
      (mul_lt_mul_of_pos_left hs' (by linarith))
  have hrst := (mul_lt_mul_of_pos_right hrs (by norm_num : (0:ℝ)<1/1024)).trans
      (mul_lt_mul_of_pos_left ht' (by linarith))
  have hu := (mul_lt_mul_of_pos_right hrst (by norm_num : (0:ℝ)<1/4)).trans_le
      (mul_le_mul_of_nonneg_left hi (by linarith))
  linarith

theorem dense_surplus :
    (1:ℝ)/48+1/192 < 3521367189/134351945728 := by norm_num

end T4.Scales

#print axioms T4.Scales.moment
#print axioms T4.Scales.ninth_balance
#print axioms T4.Scales.all_balance
#print axioms T4.Scales.barrier
#print axioms T4.Scales.quartic_barrier
#print axioms T4.Scales.gap_one
#print axioms T4.Scales.gap_two
#print axioms T4.Scales.gap_three
#print axioms T4.Scales.product_gap
#print axioms T4.Scales.dense_surplus
