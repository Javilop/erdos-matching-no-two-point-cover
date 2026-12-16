import Doblar

open Finset Erdos1020Proof
namespace Three
open Packed

variable {n r m : ℕ} {p q : Cell} {F : Family n}

structure State where
  t : Sheet
  y : ℕ

def net (F : Family n) (a : State) : ℤ := a.t.value F - (a.y:ℤ)*2^n

/-- A leaf charges a fixed marginal and checks the corresponding local rule.
The marginal's own charge is accounted for only once at the root. -/
inductive Leaf where
  | ord (i : ℕ)
  | two (t i : ℕ)
  | three (i j : ℕ)
  | zero

def negFlag (n : ℕ) := 64^n - 1
def inv (n : ℕ) (p : Cell) : Draw := ⟨p,negFlag n⟩
def natDraw (p : Cell) : Draw := ⟨p,0⟩
def pairFit (n t : ℕ) (p q : Cell) :=
  if Nat.beq t 1 then turbo n (natDraw p) (inv n q) (inv n q)
  else turbo n (natDraw p) (natDraw p) (inv n q)

def tripleFit (n : ℕ) (p q w : Cell) :=
  turbo n (natDraw p) (inv n q) ⟨w,p.hi-p.lo⟩

def Leaf.check (n : ℕ) (p : Cell) (S : Sheet) : Leaf → Bool
  | .ord i => turboOrder n p (S.get i)
  | .two t i => pairFit n t p (S.get i)
  | .three i j => tripleFit n p (S.get i) (S.get j)
  | .zero => isZero n p

def Leaf.spend (h : ℕ) (a : State) : Leaf → State
  | .ord i => ⟨a.t.put i 0 h, a.y⟩
  | .two _ i => ⟨a.t.put i h 0, a.y+h⟩
  | .three i j => ⟨(a.t.put i h 0).put j h 0, a.y+2*h⟩
  | .zero => a

variable {a b : State} {h : ℕ}

lemma pairFit_sound (hn : n ≤ 31) (hr : r ≤ 10)
    (vp : p.Valid n r m) (vq : q.Valid n r m) {t : ℕ}
    (e : pairFit n t p q = true) :
    test2 n t (orient (natDraw p)) (orient (inv n q)) = true := by
  unfold pairFit at e
  unfold test2
  split at e
  · next ht =>
    rw [if_pos ht]
    exact turboSound hn hr vp vq vq e
  · next ht =>
    rw [if_neg ht]
    exact turboSound hn hr vp vp vq e

theorem leaf_sound (hn : n ≤ 31) (hr : r ≤ 10) (G : Game F r)
    (va : a.t.valid n r m = true) (vp : p.Valid n r m) (u : Leaf) (h : ℕ)
    (ck : u.check n p a.t = true) :
    (u.spend h a).t.valid n r m = true ∧
    net F (u.spend h a) + (h:ℤ) * score F p ≤ net F a := by
  have v := Sheet.get_valid va
  constructor
  · cases u <;> simp only [Leaf.spend,Sheet.valid_put,va]
  cases u with
  | ord i =>
    have e := G.by_order vp (v i) (orderSound hr vp (v i) ck)
    have H : (h:ℤ)*score F p ≤ (h:ℤ)*score F (a.t.get i) := by
      exact_mod_cast Nat.mul_le_mul_left h e
    simp only [net,Leaf.spend,Sheet.value_put,Nat.cast_zero]
    linarith only [H]
  | two t i =>
    have e := G.two (t:=t) (a:=orient (natDraw p)) (b:=orient (inv n (a.t.get i)))
       vp (v i) (pairFit_sound hn hr vp (v i) ck)
    have H : (h:ℤ)*((score F p:ℤ)+score F (a.t.get i)) ≤ (h:ℤ)*2^n := by
      exact_mod_cast Nat.mul_le_mul_left h e
    simp only [net,Leaf.spend,Sheet.value_put,Nat.cast_zero,Nat.cast_add]
    linarith only [H]
  | three i j =>
    have e := G.three (a:=orient (natDraw p)) (b:=orient (inv n (a.t.get i)))
        (c:=orient ⟨a.t.get j,p.hi-p.lo⟩) vp (v i) (v j)
        (turboSound hn hr vp (v i) (v j) ck)
    have H : (h:ℤ)*((score F p:ℤ)+score F (a.t.get i)+score F (a.t.get j)) ≤
        (h:ℤ)*(2*2^n) := by exact_mod_cast Nat.mul_le_mul_left h e
    simp only [net,Leaf.spend,Sheet.value_put,Sheet.get_put,Nat.cast_zero,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat]
    linarith only [H]
  | zero => simp [Leaf.spend,G.zero vp ck]

inductive Chain where
  | last (u : Leaf)
  | cut (j : ℕ) (u : Leaf) (w : Chain)

def Chain.run (n : ℕ) : Chain → Cell → ℕ → State → Option State
  | .last u,p,h,a =>
    if u.check n p a.t then some (u.spend h a) else none
  | .cut j u w,p,h,a =>
    if Cell.splits n p j && Nat.beq (h%2) 0 && u.check n (p.upper j) a.t
    then w.run n (p.lower j) (h/2) (u.spend (h/2) a)
    else none

theorem chain_sound (hn : n ≤ 31) (hr : r ≤ 10) (G : Game F r)
    (va : a.t.valid n r m = true) (vp : p.Valid n r m) (u : Chain)
    (ck : u.run n p h a = some b) :
    b.t.valid n r m = true ∧ net F b + (h:ℤ) * score F p ≤ net F a := by
  induction u generalizing p h a with
  | last u =>
    rw [Chain.run] at ck
    split at ck
    · next hu =>
      obtain rfl := Option.some.inj ck
      exact leaf_sound hn hr G va vp u h hu
    · contradiction
  | cut j u w ih =>
    rw [Chain.run] at ck
    split at ck
    · next hs =>
      simp only [Bool.and_eq_true,Nat.beq_eq] at hs
      obtain ⟨_,lu,ll,_,_⟩ := Cell.halves vp hr hs.1.1
      obtain ⟨vv,hv⟩ := leaf_sound hn hr G va lu u (h/2) hs.2
      obtain ⟨vb,hw⟩ := ih vv ll ck
      have hh : (h:ℤ) = 2*((h/2:ℕ):ℤ) := by omega
      have sc : (score F (p.upper j):ℤ)+score F (p.lower j) = 2*score F p := by
        exact_mod_cast half_scores F vp hr hs.1.1
      refine ⟨vb,?_⟩
      rw [hh]
      linarith only [hv,hw,congrArg (fun z : ℤ => ((h/2:ℕ):ℤ)*z) sc]
    · contradiction

end Three
