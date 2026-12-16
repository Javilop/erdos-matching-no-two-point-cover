import Certificar

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}

/-- Small pieces of the tree are encoded by two natural numbers.
These definitions have no trusted decoding assumptions. All tests are made
on the decoded structure by the previous modules. -/
def entry (p z : ℕ) : Sheet :=
  .one ⟨p%(2^192),p/(2^192)%(2^192)⟩ (z%(2^56)) (z/(2^56)%(2^56))

def unpack : ℕ → ℕ → ℕ → ℕ → Sheet
  | 0,_,p,z => entry p z
  | t+1,N,p,z =>
    if Nat.ble N 1 then entry p z
    else
      let i := N/2
      .fork (unpack t i p z)
        (unpack t (N-i) (p/(2^(384*i))) (z/(2^(112*i))))

def address (N p z : ℕ) : Sheet := unpack 6 N p z

structure Summary where
  ok : Bool
  start : ℕ
  stop : ℕ
  total : ℕ
  charge : ℕ

def describe (n m D : ℕ) (s : Sheet) : Summary :=
  ⟨s.sorted n m, s.leftTag n m, s.rightTag n m, s.size n, s.allowance n D⟩

def blend (l q : Summary) : Summary :=
  ⟨l.ok && q.ok && Nat.blt l.stop q.start,l.start,q.stop,l.total+q.total,l.charge+q.charge⟩

theorem attach {m D : ℕ} {a b : Sheet} {i j : Summary}
    (h : describe n m D a = i) (k : describe n m D b = j) :
    describe n m D (.fork a b) = blend i j := by
  subst i; subst j; rfl

theorem readyPair {m : ℕ} {a b : Sheet}
    (h : ready n r m a = true) (k : ready n r m b = true) :
    ready n r m (.fork a b) = true := by
  simp only [ready,Sheet.clean,Sheet.valid,Bool.and_eq_true] at h k ⊢
  exact ⟨⟨h.1,k.1⟩,h.2,k.2⟩

theorem endReport {m R D y cap : ℕ} {s : Sheet} {i : Summary}
    (h : describe n m D s = i)
    (test : (i.ok && Nat.beq i.total (n.choose r) && Nat.blt (y+i.charge) (R+D*cap)) = true) :
    accepted n r m R D cap ⟨s,y⟩ = true := by
  subst i; exact test

end Three
