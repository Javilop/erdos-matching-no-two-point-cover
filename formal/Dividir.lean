import Acelera

open Finset Erdos1020Proof
namespace Three
variable {n r m : ℕ}

namespace Cell

/-- Sufficient local conditions for the packed checker. -/
theorem fill {p : Cell} {l h : ℕ}
    (bounds : ∀ i < n, (if i=0 then h else dig p.hi (i-1)) ≤ dig p.lo i ∧
      dig p.lo i ≤ dig p.hi i ∧ dig p.hi i ≤ (if i=0 then l else dig p.lo (i-1)) + 1 ∧
      (dig m i ≠ 0 → dig p.lo i = dig p.hi i))
    (endL : (if n=0 then l else dig p.lo (n-1)) = r)
    (endH : (if n=0 then h else dig p.hi (n-1)) = r) :
    checkBox r n l h m p = true := by
  induction n generalizing p l h m with
  | zero => simpa [checkBox,Nat.beq_eq] using And.intro endL endH
  | succ n ih =>
    rw [checkBox,Bool.and_eq_true]
    constructor
    · have h := bounds 0 (Nat.zero_lt_succ n)
      simp only [checkStep,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,
        Nat.ble_eq,Cell.base,Cell.top,dig]
      simp only [if_true,dig] at h
      exact ⟨⟨⟨h.1,h.2.1⟩,h.2.2.1⟩,or_iff_not_imp_left.mpr h.2.2.2⟩
    · refine ih ?_ ?_ ?_
      · intro i hi
        have h := bounds (i+1) (by omega)
        cases i <;> simpa [dig,Cell.tail,Cell.top,Cell.base] using h
      · cases n <;> simpa [Cell.base,Cell.top,dig,Cell.tail] using endL
      · cases n <;> simpa [Cell.base,Cell.top,dig,Cell.tail] using endH

variable {p q : Cell} {j : ℕ}

lemma Valid.sub (V : p.Valid n r m)
    (sub : ∀ i < n, dig p.lo i ≤ dig q.lo i ∧ dig q.lo i ≤ dig q.hi i ∧
         dig q.hi i ≤ dig p.hi i) : q.Valid n r m := by
  have H := checkBox_imp V
  apply fill
  · intro i hi
    have B := H.1 i hi
    have U := sub i hi
    split_ifs at B ⊢ with he
    · exact ⟨by omega,U.2.1,by omega,fun c => by have := B.2.2.2 c; omega⟩
    · have := sub (i-1) (by omega)
      exact ⟨by omega,U.2.1,by omega,fun c => by have := B.2.2.2 c; omega⟩
  · split_ifs at * with hn
    · exact H.2.1
    · have := sub (n-1) (by omega)
      omega
  · split_ifs at * with hn
    · exact H.2.2
    · have := sub (n-1) (by omega)
      omega

def upper (p : Cell) (j : ℕ) : Cell := ⟨p.lo+64^j,p.hi⟩
def lower (p : Cell) (j : ℕ) : Cell := ⟨p.lo,p.hi-64^j⟩

lemma digit_pow (j i : ℕ) : dig (64^j) i = if i=j then 1 else 0 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ k => simp [dig,pow_succ]
  | succ i ih =>
    rw [dig]
    cases j with
    | zero =>
      have hz : dig 0 i = 0 := by
        clear ih
        induction i with
        | zero => rfl
        | succ k hi => exact hi
      simpa using hz
    | succ j =>
      rw [pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 64),ih]
      simp

def splits (n : ℕ) (p : Cell) (j : ℕ) : Bool :=
  Nat.blt j n && Nat.ble (64^j) p.hi &&
    Nat.blt (p.lo/(64^j)%64) (p.hi/(64^j)%64)

theorem dig_eq (x i : ℕ) : dig x i = x/(64^i)%64 := by
  induction i generalizing x with
  | zero => simp [dig]
  | succ i ih => rw [dig,ih,Nat.div_div_eq_div_mul,pow_succ']

lemma halves (V : p.Valid n r m) (hr : r ≤ 10) (H : splits n p j = true) :
    j < n ∧ (p.upper j).Valid n r m ∧ (p.lower j).Valid n r m ∧
    (∀ i < n, dig (p.upper j).lo i = if i=j then dig p.hi i else dig p.lo i) ∧
    (∀ i < n, dig (p.lower j).hi i = if i=j then dig p.lo i else dig p.hi i) := by
  simp only [splits,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,← dig_eq] at H
  have hb (i : ℕ) (hi : i<n) := Packed.small V hi
  have hj := hb j H.1.1
  have up (i : ℕ) (hi : i<n) :
      dig (p.upper j).lo i = if i=j then dig p.hi i else dig p.lo i := by
    unfold upper
    simp only
    rw [Packed.dig_add (n:=n) _ hi,digit_pow]
    · split_ifs with h
      · subst i; omega
      · omega
    · intro k hk
      have := hb k hk
      rw [digit_pow]
      split <;> omega
  have down (i : ℕ) (hi : i<n) :
      dig (p.lower j).hi i = if i=j then dig p.lo i else dig p.hi i := by
    unfold lower
    simp only
    rw [Packed.dig_sub (n:=n) H.1.2 _ hi,digit_pow]
    · split_ifs with h
      · subst i; omega
      · omega
    · intro k hk
      rw [digit_pow]
      split <;> subst_vars <;> omega
  refine ⟨H.1.1,V.sub ?_,V.sub ?_,up,down⟩
  · intro i hi
    rw [up i hi]
    have := hb i hi
    change _ ∧ _ ≤ dig p.hi i ∧ dig p.hi i ≤ _
    split <;> omega
  · intro i hi
    rw [down i hi]
    have := hb i hi
    change _ ≤ dig p.lo i ∧ dig p.lo i ≤ _ ∧ _
    split <;> omega

end Cell
end Three
