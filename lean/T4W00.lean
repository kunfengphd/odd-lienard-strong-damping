import Init
set_option maxRecDepth 4096
set_option maxHeartbeats 0
namespace T4.Witness

/-- All values are exact integers. Each real upper bound is stored as
 2^64 times the value plus 2^66. The lower bound has no offset. -/
def endAt (m : Nat) := 8192 * (m+1) + 6144
def left (w : Nat) := w % 16777216
def right (w : Nat) := (w >>> 24) % 16777216
def start (w : Nat) := (w >>> 48) % 1024
def tag (w : Nat) := (w >>> 58) % 4
def upper (w : Nat) := (w >>> 60) % 147573952589676412928
def lower (w : Nat) := (w >>> 127) % 73786976294838206464

def good (w : Nat) : Bool :=
 if tag w == 0 then upper w ≤ 73786976294838206464
 else if tag w == 1 then upper w ≤ 92233720368547758080
 else (tag w == 2 && decide (0 < lower w) &&
       decide (32 * upper w < 2361183241434822606848 + 31 * lower w))

def valid (s t a w : Nat) : Bool :=
 (left w == a) && decide (a < right w) &&
 (start w % 2 == 0) && decide (s ≤ start w) && decide (start w ≤ t) &&
 (start w == s || decide (endAt (start w - 2) < a)) && good w

def run : Nat → Nat → Nat → Nat → Nat → Nat → Bool
 | 0, _, _, a, b, p => (a == b && p == 0)
 | n+1, s, t, a, b, p => valid s t a p && run n s t (right p) b (p >>> 193)

inductive Tree where
 | leaf (n p : Nat)
 | join (c : Nat) (l r : Tree)
def check (s t a b : Nat) : Tree → Bool
 | .leaf n p => run n s t a b p
 | .join c l r => check s t a c l && check s t c b r
def size : Tree → Nat
 | .leaf n _ => n
 | .join _ l r => size l + size r

/-- An index in the actual payload, not merely a record satisfying a test. -/
inductive Stored : Tree → Nat → Prop where
 | here {i n p} (h : i < n) : Stored (.leaf n p) (p >>> (193*i))
 | first {c l r w} (h : Stored l w) : Stored (.join c l r) w
 | last {c l r w} (h : Stored r w) : Stored (.join c l r) w

def Hit (m j w : Nat) : Prop :=
 start w ≤ m ∧ left w ≤ j ∧ j < right w ∧ good w = true

theorem run_sound {n s t a b p m j : Nat} (ok : run n s t a b p = true)
    (sm : s ≤ m) (em : m % 2 = 0) (aj : a ≤ j) (jb : j < b)
    (jm : j < endAt m) :
    ∃ i, i < n ∧ Hit m j (p >>> (193*i)) := by
  induction n generalizing a p with
  | zero =>
    simp [run] at ok
    omega
  | succ n ih =>
    simp only [run, Bool.and_eq_true] at ok
    obtain ⟨v, tail⟩ := ok
    by_cases k : j < right p
    · have parity : start p % 2 = 0 := by
        simp [valid] at v
        omega
      simp [valid] at v
      refine ⟨0, by omega, ?_⟩
      simp only [Nat.mul_zero, Nat.shiftRight_zero]
      have h : start p ≤ m := by
        unfold endAt at *
        omega
      exact ⟨h, by omega, k, v.2⟩
    · obtain ⟨i, hi, hh⟩ := ih tail (by omega)
      refine ⟨i+1, by omega, ?_⟩
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add] at hh
      rwa [show 193*(i+1)=193+193*i by omega, Nat.shiftRight_eq_div_pow]

theorem sound {tr : Tree} {s t a b m j : Nat} (ok : check s t a b tr = true)
    (sm : s ≤ m) (em : m % 2 = 0) (aj : a ≤ j) (jb : j < b)
    (jm : j < endAt m) : ∃ w, Stored tr w ∧ Hit m j w := by
  induction tr generalizing a b with
  | leaf n p =>
    obtain ⟨i,hi,h⟩ := run_sound (n:=n) (p:=p) ok sm em aj jb jm
    exact ⟨_,.here hi,h⟩
  | join c l r il ir =>
    simp only [check, Bool.and_eq_true] at ok
    by_cases h : j < c
    · obtain ⟨w,u,v⟩ := il ok.1 aj h
      exact ⟨_, .first u, v⟩
    · obtain ⟨w,u,v⟩ := ir ok.2 (by omega) jb
      exact ⟨_, .last u, v⟩
end T4.Witness
#print axioms T4.Witness.run_sound
#print axioms T4.Witness.sound
