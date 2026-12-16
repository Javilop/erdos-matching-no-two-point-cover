import Prefijos4

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}

/-- The two packed integers are lower and upper cumulative counts.
The least significant base-64 place is the prefix of length one. -/
structure Cell where
  lo : ℕ
  hi : ℕ

abbrev Bits := Finset ℕ
def allBits (n : ℕ) := (Finset.range n).powerset
@[simp] lemma all_mem (u : Bits) : u ∈ allBits n ↔ u ⊆ Finset.range n := mem_powerset
@[simp] lemma all_card (n : ℕ) : (allBits n).card = 2^n := by simp [allBits]

def dig (x : ℕ) : ℕ → ℕ
  | 0 => x%64
  | i+1 => dig (x/64) i

def Cell.tail (p : Cell) : Cell := ⟨p.lo/64,p.hi/64⟩
def Cell.base (p : Cell) := dig p.lo 0
def Cell.top (p : Cell) := dig p.hi 0
def Cell.low (p : Cell) (t : ℕ) : ℕ :=
  match t with | 0 => 0 | j+1 => dig p.lo j
def Cell.high (p : Cell) (t : ℕ) : ℕ :=
  match t with | 0 => 0 | j+1 => dig p.hi j
def Cell.val (p : Cell) (u : Bits) : ℕ → ℕ
  | 0 => 0
  | j+1 => if j ∈ u then dig p.hi j else dig p.lo j

def Cell.points (n : ℕ) (p : Cell) (u : Bits) : Edge n :=
  univ.filter (fun i => p.val u i.val < p.val u (i.val+1))

def checkStep (l h mask : ℕ) (p : Cell) : Bool :=
  Nat.ble h p.base && Nat.ble p.base p.top && Nat.ble p.top (l+1)
    && (Nat.beq (mask%64) 0 || Nat.beq p.base p.top)

def checkBox (r : ℕ) : ℕ → ℕ → ℕ → ℕ → Cell → Bool
  | 0,l,h,_,_ => Nat.beq l r && Nat.beq h r
  | t+1,l,h,m,p => checkStep l h m p && checkBox r t p.base p.top (m/64) p.tail

def Cell.Valid (n r m : ℕ) (p : Cell) := checkBox r n 0 0 m p = true

theorem checkBox_imp {p : Cell} {l h m : ℕ} (H : checkBox r n l h m p = true) :
    (∀ i < n, (if i=0 then h else dig p.hi (i-1)) ≤ dig p.lo i ∧
      dig p.lo i ≤ dig p.hi i ∧ dig p.hi i ≤ (if i=0 then l else dig p.lo (i-1)) + 1 ∧
      (dig m i ≠ 0 → dig p.lo i = dig p.hi i)) ∧
    (if n=0 then l else dig p.lo (n-1)) = r ∧ (if n=0 then h else dig p.hi (n-1)) = r := by
  induction n generalizing p l h m with
  | zero =>
    simp [checkBox,Nat.beq_eq] at H
    simpa
  | succ n ih =>
    rw [checkBox,Bool.and_eq_true] at H
    obtain ⟨st,hlo,hhi⟩ := ih H.2
    have fst := H.1
    simp only [checkStep,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq,
      Cell.base,Cell.top,dig] at fst
    constructor
    · intro i hi
      cases i with
      | zero =>
        simp only [if_true,dig]
        exact ⟨fst.1.1.1,fst.1.1.2,fst.1.2,fun b => fst.2.resolve_left b⟩
      | succ i =>
        have step := st i (Nat.lt_of_succ_lt_succ hi)
        cases i <;> simpa [dig,Cell.tail,Cell.top,Cell.base] using step
    · cases n <;> simpa [Cell.base,Cell.top,dig,Cell.tail] using And.intro hlo hhi

variable {p q : Cell} {m : ℕ}

lemma Cell.Valid.step (h : p.Valid n r m) (t : ℕ) (ht : t < n) :
    p.high t ≤ p.low (t+1) ∧ p.low (t+1) ≤ p.high (t+1) ∧
    p.high (t+1) ≤ p.low t + 1 ∧ (dig m t ≠ 0 → dig p.lo t = dig p.hi t) := by
  have H := (checkBox_imp h).1 t ht
  cases t <;> simpa [Cell.high,Cell.low] using H

lemma Cell.Valid.finish (h : p.Valid n r m) :
    p.low n = r ∧ p.high n = r := by
  have H := (checkBox_imp h).2
  cases n <;> simpa [Cell.high,Cell.low] using H

lemma Cell.Valid.bounds (h : p.Valid n r m) (u : Bits) (t : ℕ) (ht : t ≤ n) :
    p.low t ≤ p.val u t ∧ p.val u t ≤ p.high t := by
  cases t with
  | zero => simp [Cell.low,Cell.high,Cell.val]
  | succ i =>
    have v := (h.step i ht).2.1
    by_cases b : i ∈ u <;> simp [Cell.val,b,Cell.low,Cell.high] at v ⊢ <;> exact v

lemma Cell.Valid.occ_eq (h : p.Valid n r m) (u : Bits) (t : ℕ) (ht : t ≤ n) :
    occ (p.points n u) t = p.val u t := by
  induction t with
  | zero => simp [occ,cut,Cell.val]
  | succ t ih =>
    have b := h.bounds u t (by omega)
    have c := h.bounds u (t+1) ht
    have v := h.step t ht
    rw [jumped ht,ih (by omega)]
    have test : (⟨t,ht⟩ : Fin n) ∈ p.points n u ↔ p.val u t < p.val u (t+1) := by simp [Cell.points]
    rw [if_congr test rfl rfl]
    split <;> omega

lemma Cell.Valid.size (h : p.Valid n r m) (u : Bits) :
    (p.points n u).card = r := by
  have sz := h.occ_eq u n le_rfl
  have b := h.bounds u n le_rfl
  rw [occ_last] at sz
  have f := h.finish
  omega

end Three
