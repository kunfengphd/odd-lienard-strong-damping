import T4YClosed

noncomputable section
namespace T4.Witness

def u (w : ℕ) : ℝ :=
  ((upper w : ℝ) - 73786976294838206464) / 18446744073709551616
def v (w : ℕ) : ℝ := (lower w : ℝ) / 18446744073709551616

def Pass (w : ℕ) : Prop :=
  (tag w = 0 ∧ u w ≤ 0) ∨ (tag w = 1 ∧ u w ≤ 1) ∨
  (tag w = 2 ∧ 0 < v w ∧ 32 * u w < 31 * v w)

theorem decode {w : ℕ} (h : good w = true) : Pass w := by
  unfold good at h
  split at h
  · rename_i h0
    have b : upper w ≤ 73786976294838206464 := of_decide_eq_true h
    have c : (upper w : ℝ) ≤ 73786976294838206464 := by exact_mod_cast b
    refine Or.inl ⟨eq_of_beq h0, ?_⟩
    unfold u
    linarith
  split at h
  · rename_i h1
    have b : upper w ≤ 92233720368547758080 := of_decide_eq_true h
    have c : (upper w : ℝ) ≤ 92233720368547758080 := by exact_mod_cast b
    refine Or.inr (Or.inl ⟨eq_of_beq h1, ?_⟩)
    unfold u
    linarith
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨tag2,pos⟩,lt⟩ := h
  have c : 0 < (lower w : ℝ) := by exact_mod_cast pos
  have b : 32 * (upper w : ℝ) < 2361183241434822606848 + 31 * (lower w : ℝ) := by
    exact_mod_cast lt
  refine Or.inr (Or.inr ⟨tag2, ?_, ?_⟩)
  · unfold v
    linarith
  · unfold u v
    linarith

theorem covered_pass (m : ℕ) (lo : 16 ≤ m) (hi : m ≤ 998) (even : m % 2 = 0)
    (d : ℝ) (dl : -(3/4 : ℝ) ≤ d) (du : d ≤ (m:ℝ)+1) :
    ∃ s t tr w, Listed s t tr ∧ s ≤ m ∧ m ≤ t ∧ Stored tr w ∧
      start w ≤ m ∧ (left w:ℝ) ≤ 8192*(d+3/4) ∧
      8192*(d+3/4) ≤ (right w:ℝ) ∧ Pass w := by
  obtain ⟨s,t,tr,w,h,a,b,c,e,l,r,p⟩ := real_coverage m lo hi even d dl du
  exact ⟨s,t,tr,w,h,a,b,c,e,l,r,decode p⟩

end T4.Witness
#print axioms T4.Witness.decode
#print axioms T4.Witness.covered_pass
