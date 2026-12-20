import T4Witness
namespace T4.Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 0
/-- Time is measured in units of 2^(-13), b=8192*(sup d+3/4).
All trials of this specific run have mesh 16. -/
def jump (b : Nat) := max 512 (b-202752)
def tick (b : Nat) : Nat → Nat
 | 0 => 0
 | j+1 => jump b + 512*j
def nodes (b : Nat) := min 482 (85 + b/512)

theorem mesh_sound (b : Nat) (hb : b%512 = 0) :
    85 ≤ nodes b ∧ nodes b ≤ 482 ∧
    tick b (nodes b - 1) = b+43008 ∧
    (∀ i, i+1 < nodes b → tick b i < b+43008) ∧
    (∀ i, tick b (i+1) = max (tick b i+512) (b-202752)) ∧
    (∀ i, 0 < i → tick b (i+1) - tick b i = 512 ∧
                    tick b (i+1) - tick b i ≤ tick b i) := by
  have h : 85 ≤ nodes b := by unfold nodes; omega
  refine ⟨h,by unfold nodes; omega,?_,?_,?_,?_⟩
  · rw [show nodes b - 1 = nodes b - 2 + 1 by omega,tick]
    unfold jump nodes
    omega
  · intro i hi
    cases i with
    | zero => simp [tick]
    | succ i =>
      rw [tick]
      unfold jump
      unfold nodes at hi
      omega
  · intro i
    cases i <;> simp only [tick,jump] <;> omega
  · rintro (_|i) hi
    · omega
    simp only [tick,jump]
    omega

def acc : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,p => nodes (right p) + acc n (p >>> 193)
def work : Tree → Nat
 | .leaf n p => acc n p
 | .join _ l r => work l + work r

def runGrid : Nat → Nat → Bool
 | 0,_ => true
 | n+1,p => (right p % 512 == 0) && runGrid n (p >>> 193)
def onGrid : Tree → Bool
 | .leaf n p => runGrid n p
 | .join _ l r => onGrid l && onGrid r

theorem runGrid_ok {n p : Nat} (h : runGrid n p = true) (i : Nat) (hi : i < n) :
    right (p >>> (193*i)) % 512 = 0 := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
    simp only [runGrid,Bool.and_eq_true,beq_iff_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have q := ih h.2 i (by omega)
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add] at q
      rwa [show 193*(i+1)=193+193*i by omega, Nat.shiftRight_eq_div_pow]

theorem onGrid_ok {tr w} (hw : Stored tr w) (h : onGrid tr = true) :
    right w % 512 = 0 := by
  induction hw with
  | here hi => exact runGrid_ok h _ hi
  | first _ ih =>
    simp only [onGrid,Bool.and_eq_true] at h
    exact ih h.1
  | last _ ih =>
    simp only [onGrid,Bool.and_eq_true] at h
    exact ih h.2

-- generated data
theorem grid0 : work data0 = 21236 ∧ onGrid data0 = true := by decide +kernel
theorem grid1 : work data1 = 22905 ∧ onGrid data1 = true := by decide +kernel
theorem grid2 : work data2 = 25336 ∧ onGrid data2 = true := by decide +kernel
theorem grid3 : work data3 = 27795 ∧ onGrid data3 = true := by decide +kernel
theorem grid4 : work data4 = 30246 ∧ onGrid data4 = true := by decide +kernel
theorem grid5 : work data5 = 41814 ∧ onGrid data5 = true := by decide +kernel
theorem grid6 : work data6 = 53382 ∧ onGrid data6 = true := by decide +kernel
theorem grid7 : work data7 = 64950 ∧ onGrid data7 = true := by decide +kernel
theorem grid8 : work data8 = 76518 ∧ onGrid data8 = true := by decide +kernel
theorem grid9 : work data9 = 88086 ∧ onGrid data9 = true := by decide +kernel
theorem grid10 : work data10 = 99654 ∧ onGrid data10 = true := by decide +kernel
theorem grid11 : work data11 = 111222 ∧ onGrid data11 = true := by decide +kernel
theorem grid12 : work data12 = 130502 ∧ onGrid data12 = true := by decide +kernel
theorem grid13 : work data13 = 149782 ∧ onGrid data13 = true := by decide +kernel
theorem grid14 : work data14 = 172918 ∧ onGrid data14 = true := by decide +kernel
theorem grid15 : work data15 = 199910 ∧ onGrid data15 = true := by decide +kernel
theorem grid16 : work data16 = 230758 ∧ onGrid data16 = true := by decide +kernel
theorem grid17 : work data17 = 265462 ∧ onGrid data17 = true := by decide +kernel
theorem grid18 : work data18 = 304022 ∧ onGrid data18 = true := by decide +kernel
theorem grid19 : work data19 = 346438 ∧ onGrid data19 = true := by decide +kernel
theorem grid20 : work data20 = 392710 ∧ onGrid data20 = true := by decide +kernel
theorem grid21 : work data21 = 446694 ∧ onGrid data21 = true := by decide +kernel
theorem grid22 : work data22 = 508390 ∧ onGrid data22 = true := by decide +kernel
theorem grid23 : work data23 = 577798 ∧ onGrid data23 = true := by decide +kernel
theorem grid24 : work data24 = 654918 ∧ onGrid data24 = true := by decide +kernel
theorem grid25 : work data25 = 739750 ∧ onGrid data25 = true := by decide +kernel
theorem grid26 : work data26 = 836150 ∧ onGrid data26 = true := by decide +kernel
theorem grid27 : work data27 = 944118 ∧ onGrid data27 = true := by decide +kernel
theorem grid28 : work data28 = 1067510 ∧ onGrid data28 = true := by decide +kernel
theorem grid29 : work data29 = 1206326 ∧ onGrid data29 = true := by decide +kernel
theorem grid30 : work data30 = 1360566 ∧ onGrid data30 = true := by decide +kernel
theorem grid31 : work data31 = 1534086 ∧ onGrid data31 = true := by decide +kernel
theorem grid32 : work data32 = 1730742 ∧ onGrid data32 = true := by decide +kernel
theorem grid33 : work data33 = 1908118 ∧ onGrid data33 = true := by decide +kernel

def retryEnds : List Nat := [10240,122880,124928,126976,129024,131072,133120,135168,137216,139264,141312,143360,145408,144384,145408,10240,145408,147456,149504,151552,153600,155648,157696,159744,161792,10240,167936,169984,172032,174080,176128,178176,10240,190464,192512,194560,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240]

theorem retries : retryEnds.length = 66 ∧ (retryEnds.map nodes).sum = 15856 ∧
    retryEnds.all (fun b => b%512 == 0) = true := by decide +kernel

theorem accepted : work data0 + work data1 + work data2 + work data3 + work data4 + work data5 + work data6 + work data7 + work data8 + work data9 + work data10 + work data11 + work data12 + work data13 + work data14 + work data15 + work data16 + work data17 + work data18 + work data19 + work data20 + work data21 + work data22 + work data23 + work data24 + work data25 + work data26 + work data27 + work data28 + work data29 + work data30 + work data31 + work data32 + work data33 = 16370812 := by
  rw [grid0.1, grid1.1, grid2.1, grid3.1, grid4.1, grid5.1, grid6.1, grid7.1, grid8.1, grid9.1, grid10.1, grid11.1, grid12.1, grid13.1, grid14.1, grid15.1, grid16.1, grid17.1, grid18.1, grid19.1, grid20.1, grid21.1, grid22.1, grid23.1, grid24.1, grid25.1, grid26.1, grid27.1, grid28.1, grid29.1, grid30.1, grid31.1, grid32.1, grid33.1]

theorem all_nodes : (work data0 + work data1 + work data2 + work data3 + work data4 + work data5 + work data6 + work data7 + work data8 + work data9 + work data10 + work data11 + work data12 + work data13 + work data14 + work data15 + work data16 + work data17 + work data18 + work data19 + work data20 + work data21 + work data22 + work data23 + work data24 + work data25 + work data26 + work data27 + work data28 + work data29 + work data30 + work data31 + work data32 + work data33) + (retryEnds.map nodes).sum = 16386668 := by
  rw [accepted,retries.2.1]

theorem aligned {s t : Nat} {tr : Tree} (h : Listed s t tr) : onGrid tr = true := by
  unfold Listed at h
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  · exact grid0.2
  · exact grid1.2
  · exact grid2.2
  · exact grid3.2
  · exact grid4.2
  · exact grid5.2
  · exact grid6.2
  · exact grid7.2
  · exact grid8.2
  · exact grid9.2
  · exact grid10.2
  · exact grid11.2
  · exact grid12.2
  · exact grid13.2
  · exact grid14.2
  · exact grid15.2
  · exact grid16.2
  · exact grid17.2
  · exact grid18.2
  · exact grid19.2
  · exact grid20.2
  · exact grid21.2
  · exact grid22.2
  · exact grid23.2
  · exact grid24.2
  · exact grid25.2
  · exact grid26.2
  · exact grid27.2
  · exact grid28.2
  · exact grid29.2
  · exact grid30.2
  · exact grid31.2
  · exact grid32.2
  · exact grid33.2

theorem stored_grid {s t tr w} (h : Listed s t tr) (hw : Stored tr w) :
    right w % 512 = 0 := onGrid_ok hw (aligned h)

end T4.Witness
#print axioms T4.Witness.mesh_sound
#print axioms T4.Witness.runGrid_ok
#print axioms T4.Witness.onGrid_ok
#print axioms T4.Witness.accepted
#print axioms T4.Witness.retries
#print axioms T4.Witness.all_nodes
#print axioms T4.Witness.aligned
#print axioms T4.Witness.stored_grid
