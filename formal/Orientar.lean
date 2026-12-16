import Turnos
import Orbitas

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}

structure Game (F : Family n) (r : ℕ) : Prop where
  pos : 0 < r
  sh : IsLeftShifted F
  uniform : ∀ a ∈ F, a.card = r
  free : ¬ HasMatching F 3

variable {F : Family n} {m : ℕ}

lemma Game.no3 (G : Game F r) {A B C : Edge n} (ha : A ∈ F) (hb : B ∈ F)
    (hc : C ∈ F)
    (fit : ∀ t ≤ n, occ A t + occ B t + occ C t ≤ t) : False := by
  let T (i : Fin 3) := if i=0 then A else if i=1 then B else C
  apply G.free
  apply schedule G.sh G.pos G.uniform T
  · intro i
    unfold T
    split <;> first | assumption | split <;> assumption
  intro t ht
  have iv : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [iv, sum_insert (by decide),sum_insert (by decide),sum_singleton]
  change occ A t + (occ B t + occ C t) ≤ t
  simpa only [Nat.add_assoc] using fit t ht

def compareBox : ℕ → Cell → Cell → Bool
  | 0,_,_ => true
  | i+1,p,q => Nat.ble p.base q.base && Nat.ble p.top q.top &&
      compareBox i p.tail q.tail

lemma compare_imp {p q : Cell} (e : compareBox n p q = true) :
    ∀ i < n, dig p.lo i ≤ dig q.lo i ∧ dig p.hi i ≤ dig q.hi i := by
  induction n generalizing p q with
  | zero => simp
  | succ n ih =>
    simp only [compareBox,Bool.and_eq_true,Nat.ble_eq] at e
    intro i hi
    cases i with
    | zero => exact e.1
    | succ i => exact ih e.2 i (Nat.lt_of_succ_lt_succ hi)

lemma Game.by_order (G : Game F r) {p q : Cell} (hp : p.Valid n r m)
    (hq : q.Valid n r m) (e : compareBox n p q = true) : score F p ≤ score F q := by
  unfold score
  refine sum_le_sum fun u _ => ?_
  unfold bit
  by_cases a : p.points n u ∈ F
  · have b : q.points n u ∈ F := by
      apply move_earlier G.sh _ _ a ((hp.size _).trans (hq.size _).symm)
      intro t ht
      rw [hp.occ_eq u t ht,hq.occ_eq u t ht]
      cases t with
      | zero => exact le_rfl
      | succ t =>
        have h := compare_imp e t ht
        simp only [Cell.val]
        split <;> simp [h]
    simp [a,b]
  · simp [a]

/-- Orient one marginal independently at each prefix. -/
structure Draw where
  p : Cell
  flags : ℕ

namespace Draw
def tail (x : Draw) : Draw := ⟨x.p.tail,x.flags/64⟩
def first (x : Draw) := if Nat.beq (x.flags%64) 0 then x.p.base else x.p.top
def second (x : Draw) := if Nat.beq (x.flags%64) 0 then x.p.top else x.p.base

def mark (n : ℕ) (x : Draw) := (range n).filter fun i => dig x.flags i ≠ 0
def take (n : ℕ) (x : Draw) (u : Bits) := x.p.points n (symmDiff u (x.mark n))
def count (F : Family n) (x : Draw) (u : Bits) := bit F (x.take n u)
def left (x : Draw) (i : ℕ) :=
  if dig x.flags i = 0 then dig x.p.lo i else dig x.p.hi i
def right (x : Draw) (i : ℕ) :=
  if dig x.flags i = 0 then dig x.p.hi i else dig x.p.lo i

lemma scale (x : Draw) : (∑ u ∈ allBits n, x.count F u) = score F x.p :=
  swap_sum (range n) (x.mark n) (filter_subset _ _) (fun u => bit F (x.p.points n u))

lemma at_step {x : Draw} (h : x.p.Valid n r m) (u : Bits) {i : ℕ} (hi : i < n) :
    occ (x.take n u) (i+1) = if i ∈ u then x.right i else x.left i := by
  rw [take,h.occ_eq _ (i+1) hi]
  by_cases b : i ∈ u <;> by_cases q : dig x.flags i = 0 <;>
    simp [Cell.val,mem_symmDiff,b,right,left,mark,hi,q]

end Draw

def fit : ℕ → ℕ → Draw → Draw → Draw → Bool
  | 0,_,_,_,_ => true
  | n+1,t,a,b,c =>
    Nat.ble (a.first+b.first+c.first) t &&
    Nat.ble (a.second+b.second+c.second) t &&
    fit n (t+1) a.tail b.tail c.tail

lemma fit_imp {a b c : Draw} {t : ℕ} (e : fit n t a b c = true) :
    ∀ i < n, a.left i + b.left i + c.left i ≤ t+i ∧
              a.right i + b.right i + c.right i ≤ t+i := by
  induction n generalizing t a b c with
  | zero => simp
  | succ n ih =>
    simp only [fit,Bool.and_eq_true,Nat.ble_eq] at e
    intro i hi
    cases i with
    | zero =>
      simp only [Draw.left,Draw.right,Draw.first,Draw.second,Cell.base,Cell.top,
        dig,Nat.beq_eq,Nat.add_zero] at e ⊢
      exact e.1
    | succ i =>
      have s := ih e.2 i (Nat.lt_of_succ_lt_succ hi)
      rw [show t+i.succ = t+1+i by omega]
      exact s

theorem Game.excludes (G : Game F r) {a b c : Draw}
    (ha : a.p.Valid n r m) (hb : b.p.Valid n r m) (hc : c.p.Valid n r m)
    (e : fit n 1 a b c = true) (u : Bits)
    (ia : a.take n u ∈ F) (ib : b.take n u ∈ F) (ic : c.take n u ∈ F) :
    False := by
  apply G.no3 ia ib ic
  intro t ht
  cases t with
  | zero => simp [occ,cut]
  | succ i =>
    have H := fit_imp e i ht
    rw [Draw.at_step ha u ht, Draw.at_step hb u ht, Draw.at_step hc u ht]
    rw [show 1+i = i+1 by omega] at H
    split
    · exact H.2
    · exact H.1

end Three
