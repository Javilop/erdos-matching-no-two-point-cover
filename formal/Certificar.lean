import Ramas

open Finset Erdos1020Proof
namespace Three

variable {n r m : ℕ} {F : Family n} {a b : State} {R : ℕ}

structure Row where
  h : ℕ
  i : ℕ
  conditions : Chain

def Plain (h i : ℕ) (u : Leaf) : Row := ⟨h,i,.last u⟩

def Row.run (n : ℕ) (a : State) (row : Row) : Option State :=
  row.conditions.run n (a.t.get row.i) row.h ⟨a.t.put row.i row.h 0, a.y⟩

structure Bounded (F : Family n) (r m R : ℕ) (a : State) : Prop where
  valid : a.t.valid n r m = true
  upper : net F a + (R:ℤ)*2^n ≤ 0

lemma advance (hn : n ≤ 31) (hr : r ≤ 10) (G : Game F r)
    (va : Bounded F r m R a) (u : Row) (ck : u.run n a = some b) :
    Bounded F r m R b := by
  obtain ⟨v,h⟩ := chain_sound (a:=⟨a.t.put u.i u.h 0,a.y⟩) (h:=u.h) hn hr G
    (by simpa only [Sheet.valid_put] using va.valid) (Sheet.get_valid va.valid u.i)
    u.conditions ck
  have H := va.upper
  refine ⟨v,?_⟩
  simp only [net,Sheet.value_put,Nat.cast_zero] at h H ⊢
  linarith only [h,H]

def runRows (n : ℕ) : List Row → State → Option State
  | [],a => some a
  | h::t,a => match h.run n a with
    | none => none
    | some u => runRows n t u

theorem runRows_sound (hn : n ≤ 31) (hr : r ≤ 10) (G : Game F r)
    (ha : Bounded F r m R a) (rows : List Row)
    (eq : runRows n rows a = some b) : Bounded F r m R b := by
  induction rows generalizing a with
  | nil => simp only [runRows,Option.some.injEq] at eq; exact eq ▸ ha
  | cons h t ih =>
    rw [runRows] at eq
    split at eq
    · contradiction
    · next q e => exact ih (advance hn hr G ha h e) eq

def ready (n r m : ℕ) (S : Sheet) : Bool := S.clean && S.valid n r m

def seed (S : Sheet) (i R j C : ℕ) : State :=
  ⟨(S.put i 0 R).put j C 0,0⟩

theorem beginProof {s : Sheet} {i j C : ℕ} (h : ready n r m s = true)
    (full : score F (s.get i) = 2^n)
    (empty : C = 0 ∨ score F (s.get j) = 0) :
    Bounded F r m R (seed s i R j C) := by
  simp only [ready,Bool.and_eq_true] at h
  constructor
  · simp only [seed,Sheet.valid_put,h.2]
  · simp only [seed,net,Sheet.value_put,Sheet.get_put,Sheet.clean_zero F h.1,full,
      Nat.cast_zero,Nat.cast_pow,Nat.cast_ofNat]
    rcases empty with v|v <;> simp only [v,Nat.cast_zero] <;> linarith

def accepted (n r m R D cap : ℕ) (a : State) : Bool :=
  a.t.sorted n m && Nat.beq (a.t.size n) (n.choose r) &&
    Nat.blt (a.y + a.t.allowance n D) (R + D * cap)

theorem finalBound {D cap : ℕ} (G : Game F r) (hb : Bounded F r m R b)
    (h : accepted n r m R D cap b = true) : F.card < cap := by
  simp only [accepted,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at h
  have Pay := Sheet.pay G hb.valid D
  rw [Sheet.total G hb.valid h.1.1 h.1.2,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at Pay
  have eq : ((b.y:ℤ)+b.t.allowance n D)*2^n < ((R:ℤ)+(D:ℤ)*cap)*2^n := by
    exact_mod_cast (Nat.mul_lt_mul_of_pos_right h.2 (by positivity : 0 < 2^n))
  have ub := hb.upper
  unfold net at ub
  by_contra! hle
  have lower : (D:ℤ)*2^n*cap ≤ (D:ℤ)*2^n*F.card := by
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity)
  linarith only [Pay,ub,lower,eq]

end Three
