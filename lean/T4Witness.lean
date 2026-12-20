import T4W01
import T4W02
import T4W03
import T4W04
import T4W05
import T4W06
import T4W07
import T4W08
import T4W09
import T4W10
import T4W11
import T4W12
import T4W13
import T4W14
import T4W15
import T4W16
import T4W17
import T4W18
import T4W19
import T4W20
import T4W21
import T4W22
import T4W23
import T4W24
import T4W25
import T4W26
import T4W27
import T4W28
import T4W29
import T4W30
import T4W31
import T4W32
import T4W33
import T4W34
set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace T4.Witness
def Listed (s t : Nat) (tr : Tree) : Prop :=
 (s=16 ∧ t=16 ∧ tr=data0) ∨
 (s=18 ∧ t=18 ∧ tr=data1) ∨
 (s=20 ∧ t=20 ∧ tr=data2) ∨
 (s=22 ∧ t=22 ∧ tr=data3) ∨
 (s=24 ∧ t=24 ∧ tr=data4) ∨
 (s=26 ∧ t=30 ∧ tr=data5) ∨
 (s=32 ∧ t=36 ∧ tr=data6) ∨
 (s=38 ∧ t=42 ∧ tr=data7) ∨
 (s=44 ∧ t=48 ∧ tr=data8) ∨
 (s=50 ∧ t=54 ∧ tr=data9) ∨
 (s=56 ∧ t=60 ∧ tr=data10) ∨
 (s=62 ∧ t=66 ∧ tr=data11) ∨
 (s=68 ∧ t=76 ∧ tr=data12) ∨
 (s=78 ∧ t=86 ∧ tr=data13) ∨
 (s=88 ∧ t=98 ∧ tr=data14) ∨
 (s=100 ∧ t=112 ∧ tr=data15) ∨
 (s=114 ∧ t=128 ∧ tr=data16) ∨
 (s=130 ∧ t=146 ∧ tr=data17) ∨
 (s=148 ∧ t=166 ∧ tr=data18) ∨
 (s=168 ∧ t=188 ∧ tr=data19) ∨
 (s=190 ∧ t=212 ∧ tr=data20) ∨
 (s=214 ∧ t=240 ∧ tr=data21) ∨
 (s=242 ∧ t=272 ∧ tr=data22) ∨
 (s=274 ∧ t=308 ∧ tr=data23) ∨
 (s=310 ∧ t=348 ∧ tr=data24) ∨
 (s=350 ∧ t=392 ∧ tr=data25) ∨
 (s=394 ∧ t=442 ∧ tr=data26) ∨
 (s=444 ∧ t=498 ∧ tr=data27) ∨
 (s=500 ∧ t=562 ∧ tr=data28) ∨
 (s=564 ∧ t=634 ∧ tr=data29) ∨
 (s=636 ∧ t=714 ∧ tr=data30) ∨
 (s=716 ∧ t=804 ∧ tr=data31) ∨
 (s=806 ∧ t=906 ∧ tr=data32) ∨
 (s=908 ∧ t=998 ∧ tr=data33)

theorem coverage (m j : Nat) (lo : 16 ≤ m) (hi : m ≤ 998)
    (even : m % 2 = 0) (dom : j < endAt m) :
    ∃ s t tr w, Listed s t tr ∧ s ≤ m ∧ m ≤ t ∧ Stored tr w ∧ Hit m j w := by
  by_cases h0 : m ≤ 16
  · have low : 16 ≤ m := by omega
    have up : m ≤ 16 := by omega
    have h : j < endAt 16 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested0.1 low even (Nat.zero_le j) h dom
    refine ⟨16,16,data0,w,?_,low,up,w1,w2⟩
    exact (Or.inl ⟨rfl,rfl,rfl⟩)
  by_cases h1 : m ≤ 18
  · have low : 18 ≤ m := by omega
    have up : m ≤ 18 := by omega
    have h : j < endAt 18 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested1.1 low even (Nat.zero_le j) h dom
    refine ⟨18,18,data1,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
  by_cases h2 : m ≤ 20
  · have low : 20 ≤ m := by omega
    have up : m ≤ 20 := by omega
    have h : j < endAt 20 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested2.1 low even (Nat.zero_le j) h dom
    refine ⟨20,20,data2,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))
  by_cases h3 : m ≤ 22
  · have low : 22 ≤ m := by omega
    have up : m ≤ 22 := by omega
    have h : j < endAt 22 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested3.1 low even (Nat.zero_le j) h dom
    refine ⟨22,22,data3,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))
  by_cases h4 : m ≤ 24
  · have low : 24 ≤ m := by omega
    have up : m ≤ 24 := by omega
    have h : j < endAt 24 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested4.1 low even (Nat.zero_le j) h dom
    refine ⟨24,24,data4,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))
  by_cases h5 : m ≤ 30
  · have low : 26 ≤ m := by omega
    have up : m ≤ 30 := by omega
    have h : j < endAt 30 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested5.1 low even (Nat.zero_le j) h dom
    refine ⟨26,30,data5,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))))
  by_cases h6 : m ≤ 36
  · have low : 32 ≤ m := by omega
    have up : m ≤ 36 := by omega
    have h : j < endAt 36 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested6.1 low even (Nat.zero_le j) h dom
    refine ⟨32,36,data6,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))))
  by_cases h7 : m ≤ 42
  · have low : 38 ≤ m := by omega
    have up : m ≤ 42 := by omega
    have h : j < endAt 42 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested7.1 low even (Nat.zero_le j) h dom
    refine ⟨38,42,data7,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))))))
  by_cases h8 : m ≤ 48
  · have low : 44 ≤ m := by omega
    have up : m ≤ 48 := by omega
    have h : j < endAt 48 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested8.1 low even (Nat.zero_le j) h dom
    refine ⟨44,48,data8,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))))))
  by_cases h9 : m ≤ 54
  · have low : 50 ≤ m := by omega
    have up : m ≤ 54 := by omega
    have h : j < endAt 54 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested9.1 low even (Nat.zero_le j) h dom
    refine ⟨50,54,data9,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))))))))
  by_cases h10 : m ≤ 60
  · have low : 56 ≤ m := by omega
    have up : m ≤ 60 := by omega
    have h : j < endAt 60 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested10.1 low even (Nat.zero_le j) h dom
    refine ⟨56,60,data10,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))))))))
  by_cases h11 : m ≤ 66
  · have low : 62 ≤ m := by omega
    have up : m ≤ 66 := by omega
    have h : j < endAt 66 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested11.1 low even (Nat.zero_le j) h dom
    refine ⟨62,66,data11,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))))))))))
  by_cases h12 : m ≤ 76
  · have low : 68 ≤ m := by omega
    have up : m ≤ 76 := by omega
    have h : j < endAt 76 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested12.1 low even (Nat.zero_le j) h dom
    refine ⟨68,76,data12,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))))))))))
  by_cases h13 : m ≤ 86
  · have low : 78 ≤ m := by omega
    have up : m ≤ 86 := by omega
    have h : j < endAt 86 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested13.1 low even (Nat.zero_le j) h dom
    refine ⟨78,86,data13,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))))))))))))
  by_cases h14 : m ≤ 98
  · have low : 88 ≤ m := by omega
    have up : m ≤ 98 := by omega
    have h : j < endAt 98 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested14.1 low even (Nat.zero_le j) h dom
    refine ⟨88,98,data14,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))))))))))))
  by_cases h15 : m ≤ 112
  · have low : 100 ≤ m := by omega
    have up : m ≤ 112 := by omega
    have h : j < endAt 112 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested15.1 low even (Nat.zero_le j) h dom
    refine ⟨100,112,data15,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))))))))))))))
  by_cases h16 : m ≤ 128
  · have low : 114 ≤ m := by omega
    have up : m ≤ 128 := by omega
    have h : j < endAt 128 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested16.1 low even (Nat.zero_le j) h dom
    refine ⟨114,128,data16,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))))))))))))))
  by_cases h17 : m ≤ 146
  · have low : 130 ≤ m := by omega
    have up : m ≤ 146 := by omega
    have h : j < endAt 146 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested17.1 low even (Nat.zero_le j) h dom
    refine ⟨130,146,data17,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))))))))))))))))
  by_cases h18 : m ≤ 166
  · have low : 148 ≤ m := by omega
    have up : m ≤ 166 := by omega
    have h : j < endAt 166 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested18.1 low even (Nat.zero_le j) h dom
    refine ⟨148,166,data18,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))))))))))))))))
  by_cases h19 : m ≤ 188
  · have low : 168 ≤ m := by omega
    have up : m ≤ 188 := by omega
    have h : j < endAt 188 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested19.1 low even (Nat.zero_le j) h dom
    refine ⟨168,188,data19,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))))))))))))))))))
  by_cases h20 : m ≤ 212
  · have low : 190 ≤ m := by omega
    have up : m ≤ 212 := by omega
    have h : j < endAt 212 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested20.1 low even (Nat.zero_le j) h dom
    refine ⟨190,212,data20,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))))))))))))))))))
  by_cases h21 : m ≤ 240
  · have low : 214 ≤ m := by omega
    have up : m ≤ 240 := by omega
    have h : j < endAt 240 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested21.1 low even (Nat.zero_le j) h dom
    refine ⟨214,240,data21,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))))))))))))))))))))
  by_cases h22 : m ≤ 272
  · have low : 242 ≤ m := by omega
    have up : m ≤ 272 := by omega
    have h : j < endAt 272 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested22.1 low even (Nat.zero_le j) h dom
    refine ⟨242,272,data22,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))))))))))))))))))))
  by_cases h23 : m ≤ 308
  · have low : 274 ≤ m := by omega
    have up : m ≤ 308 := by omega
    have h : j < endAt 308 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested23.1 low even (Nat.zero_le j) h dom
    refine ⟨274,308,data23,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))))))))))))))))))))))
  by_cases h24 : m ≤ 348
  · have low : 310 ≤ m := by omega
    have up : m ≤ 348 := by omega
    have h : j < endAt 348 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested24.1 low even (Nat.zero_le j) h dom
    refine ⟨310,348,data24,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))))))))))))))))))))))
  by_cases h25 : m ≤ 392
  · have low : 350 ≤ m := by omega
    have up : m ≤ 392 := by omega
    have h : j < endAt 392 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested25.1 low even (Nat.zero_le j) h dom
    refine ⟨350,392,data25,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))))))))))))))))))))))))
  by_cases h26 : m ≤ 442
  · have low : 394 ≤ m := by omega
    have up : m ≤ 442 := by omega
    have h : j < endAt 442 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested26.1 low even (Nat.zero_le j) h dom
    refine ⟨394,442,data26,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))))))))))))))))))))))))
  by_cases h27 : m ≤ 498
  · have low : 444 ≤ m := by omega
    have up : m ≤ 498 := by omega
    have h : j < endAt 498 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested27.1 low even (Nat.zero_le j) h dom
    refine ⟨444,498,data27,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))))))))))))))))))))))))))
  by_cases h28 : m ≤ 562
  · have low : 500 ≤ m := by omega
    have up : m ≤ 562 := by omega
    have h : j < endAt 562 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested28.1 low even (Nat.zero_le j) h dom
    refine ⟨500,562,data28,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))))))))))))))))))))))))))
  by_cases h29 : m ≤ 634
  · have low : 564 ≤ m := by omega
    have up : m ≤ 634 := by omega
    have h : j < endAt 634 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested29.1 low even (Nat.zero_le j) h dom
    refine ⟨564,634,data29,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))))))))))))))))))))))))))))
  by_cases h30 : m ≤ 714
  · have low : 636 ≤ m := by omega
    have up : m ≤ 714 := by omega
    have h : j < endAt 714 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested30.1 low even (Nat.zero_le j) h dom
    refine ⟨636,714,data30,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))))))))))))))))))))))))))))
  by_cases h31 : m ≤ 804
  · have low : 716 ≤ m := by omega
    have up : m ≤ 804 := by omega
    have h : j < endAt 804 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested31.1 low even (Nat.zero_le j) h dom
    refine ⟨716,804,data31,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))))))))))))))))))))))))))))))
  by_cases h32 : m ≤ 906
  · have low : 806 ≤ m := by omega
    have up : m ≤ 906 := by omega
    have h : j < endAt 906 := by unfold endAt at *; omega
    obtain ⟨w,w1,w2⟩ := sound tested32.1 low even (Nat.zero_le j) h dom
    refine ⟨806,906,data32,w,?_,low,up,w1,w2⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))))))))))))))))))))))))))))))
  have low : 908 ≤ m := by omega
  have up : m ≤ 998 := by omega
  have h : j < endAt 998 := by unfold endAt at *; omega
  obtain ⟨w,w1,w2⟩ := sound tested33.1 low even (Nat.zero_le j) h dom
  refine ⟨908,998,data33,w,?_,low,up,w1,w2⟩
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)))))))))))))))))))))))))))))))))


theorem count : size data0 + size data1 + size data2 + size data3 + size data4 + size data5 + size data6 + size data7 + size data8 + size data9 + size data10 + size data11 + size data12 + size data13 + size data14 + size data15 + size data16 + size data17 + size data18 + size data19 + size data20 + size data21 + size data22 + size data23 + size data24 + size data25 + size data26 + size data27 + size data28 + size data29 + size data30 + size data31 + size data32 + size data33 = 35368 := by
  rw [tested0.2, tested1.2, tested2.2, tested3.2, tested4.2, tested5.2, tested6.2, tested7.2, tested8.2, tested9.2, tested10.2, tested11.2, tested12.2, tested13.2, tested14.2, tested15.2, tested16.2, tested17.2, tested18.2, tested19.2, tested20.2, tested21.2, tested22.2, tested23.2, tested24.2, tested25.2, tested26.2, tested27.2, tested28.2, tested29.2, tested30.2, tested31.2, tested32.2, tested33.2]
end T4.Witness
#print axioms T4.Witness.coverage
#print axioms T4.Witness.count
