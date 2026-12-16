import Pesos

open Finset Erdos1020Proof
namespace Three
open Packed

variable {n r m R D cap y : ℕ} {S A B : Sheet}

def initial (n r m : ℕ) : Sheet → Bool
  | .one p x y => Nat.beq x 0 && Nat.beq y 0 && compact n r m p
  | .fork a b => initial n r m a && initial n r m b

lemma initial_sound (hm : maskOK n m = true) (check : initial n r m S = true) :
    ready n r m S = true := by
  induction S with
  | one p x y =>
    simp only [initial,Bool.and_eq_true] at check
    simp only [ready,Sheet.clean,Sheet.valid,Bool.and_eq_true]
    exact ⟨check.1,compact_ok hm check.2⟩
  | fork a b u v =>
    simp only [initial,Bool.and_eq_true] at check
    exact readyPair (u check.1) (v check.2)

def report (n m D : ℕ) : Sheet → Summary
  | .one p x y =>
    let t := p.lo &&& m
    let w := fastWeight n p
    let h := D*w+y-x
    ⟨true,t,t,w,if Nat.beq h 0 then 0 else if fastZero n p then 0 else h⟩
  | .fork a b => blend (report n m D a) (report n m D b)

theorem combine {u v : Summary}
    (h : report n m D A = u) (l : report n m D B = v) :
    report n m D (.fork A B) = blend u v := by
  subst u; subst v; rfl

theorem report_sound (hn : n ≤ 31) (hr : r ≤ 10) (hm : maskOK n m = true)
    (H : S.valid n r m = true) (D : ℕ) :
    let a := report n m D S
    a.ok = S.sorted n m ∧ a.start = S.leftTag n m ∧ a.stop = S.rightTag n m ∧
    a.total = S.size n ∧ S.allowance n D ≤ a.charge := by
  induction S with
  | one p x y =>
    have vp : p.Valid n r m := H
    simp only [report,Sheet.sorted,Sheet.leftTag,Sheet.rightTag,Sheet.size,Sheet.allowance,
      tag_fast hm,wt_fast hn vp,true_and]
    split
    · exact le_rfl
    by_cases hz : fastZero n p = true
    · rw [if_pos (zero_ok hn hr vp hz),if_pos hz]
    · rw [if_neg hz];split <;> omega
  | fork a b u v =>
    simp only [Sheet.valid,Bool.and_eq_true] at H
    obtain ⟨A,B,C,E,G⟩ := u H.1
    obtain ⟨I,J,K,L,M⟩ := v H.2
    simp only [report,blend,Sheet.sorted,Sheet.leftTag,Sheet.rightTag,
      Sheet.size,Sheet.allowance,A,B,C,E,I,J,K,L,true_and]
    exact Nat.add_le_add G M

theorem closeReport {a : Summary} {F : Family n}
    (G : Game F r) (ha : Bounded F r m R ⟨S,y⟩) (hn : n ≤ 31) (hr : r ≤ 10)
    (hm : maskOK n m = true) (h : report n m D S = a)
    (test : (a.ok && Nat.beq a.total (n.choose r) && Nat.blt (y+a.charge) (R+D*cap)) = true) :
    F.card < cap := by
  subst a
  obtain ⟨o,_,_,t,c⟩ := report_sound (S:=S) hn hr hm ha.valid D
  apply finalBound (D:=D) G ha
  simp only [accepted,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,o,t] at test ⊢
  exact ⟨test.1,lt_of_le_of_lt (Nat.add_le_add_left c y) test.2⟩

end Three
