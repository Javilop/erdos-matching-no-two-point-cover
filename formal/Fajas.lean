import Sectores

open Finset Erdos1020Proof
namespace Three.Packed
variable {n r m x i : ℕ} {p : Cell}

def rep : ℕ → ℕ → ℕ
  | 0,_ => 0
  | t+1,d => d+64*rep t d

theorem digit_rep {d : ℕ} (h : d < 64) (hi : i < n) :
    dig (rep n d) i = d := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [rep,dig];omega
    | succ i =>
      rw [rep,dig,show (d+64*rep n d)/64 = rep n d by omega]
      exact ih (by omega)

theorem dig_zero (i : ℕ) : dig 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i h => exact h

theorem digits_short (h : (x &&& rep n 48) = 0) (hi : i<n) : dig x i < 16 := by
  have ht := congrArg (fun z => dig z i) h
  simp only [dig_and,digit_rep (by decide : 48 < 64) hi,dig_zero] at ht
  have table : ∀ t : Fin 64, (t.val &&& 48) = 0 → t.val < 16 := by decide +kernel
  exact table ⟨_,digit_lt x i⟩ ht

theorem shifted (x i : ℕ) :
    dig (x*64) i = if i=0 then 0 else dig x (i-1) := by
  cases i with
  | zero => simp [dig]
  | succ i => simp [dig]

def maskOK : ℕ → ℕ → Bool
  | 0,m => Nat.beq m 0
  | t+1,m => (Nat.beq (m%64) 0 || Nat.beq (m%64) 63) && maskOK t (m/64)

theorem mask_ok (h : maskOK n m = true) (hi : i<n) :
    dig m i = 0 ∨ dig m i = 63 := by
  induction n generalizing m i with
  | zero => omega
  | succ n ih =>
    simp only [maskOK,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih (m:=m/64) (i:=i) h.2 (by omega)

theorem and_all {d : ℕ} (h : d < 64) : (d &&& 63) = d := by
  have tab : ∀ t : Fin 64, (t.val &&& 63) = t.val := by decide +kernel
  exact tab ⟨d,h⟩

def compact (n r m : ℕ) (p : Cell) :=
  Nat.blt r 16 && Nat.blt 0 n &&
  Nat.beq (p.lo &&& rep n 48) 0 && Nat.beq (p.hi &&& rep n 48) 0 &&
  Nat.beq (p.lo / 64^(n-1)) r && Nat.beq (p.hi / 64^(n-1)) r &&
  Nat.ble p.lo p.hi &&
  leDigits n p.lo p.hi && leDigits n (p.hi*64 &&& rep n 63) p.lo &&
  leDigits n p.hi (p.lo*64+rep n 1) &&
  Nat.beq (p.lo &&& m) (p.hi &&& m)

theorem compact_ok (hm : maskOK n m = true) (test : compact n r m p = true) :
    p.Valid n r m := by
  simp only [compact,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,Nat.ble_eq] at test
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr,hn⟩,l⟩,u⟩,el⟩,eu⟩,le⟩,a⟩,b⟩,c⟩,d⟩ := test
  have L (i) (hi : i<n) : dig p.lo i ≤ 31 := by have := digits_short l hi; omega
  have U (i) (hi : i<n) : dig p.hi i ≤ 31 := by have := digits_short u hi; omega
  have clear (i) (hi : i<n) : dig (p.hi*64 &&& rep n 63) i = dig (p.hi*64) i := by
    rw [dig_and,digit_rep (by decide) hi,and_all (digit_lt _ _)]
  have V (i) (hi : i<n) : dig (p.hi*64 &&& rep n 63) i ≤ 31 := by
    rw [clear i hi,shifted]
    have := U (i-1) (by omega)
    split <;> omega
  have block (i) (hi : i<n) : dig (p.lo*64) i < 16 := by
    rw [shifted]
    have := digits_short (i:=i-1) l (by omega)
    split <;> omega
  have add (i) (hi : i<n) : dig (p.lo*64+rep n 1) i = dig (p.lo*64) i + 1 := by
    rw [dig_add (n:=n) _ hi,digit_rep (by decide) hi]
    intro j hj
    rw [digit_rep (by decide) hj]
    have := block j hj
    omega
  have W (i) (hi : i<n) : dig (p.lo*64+rep n 1) i ≤ 31 := by
    rw [add i hi]
    have := block i hi
    omega
  apply Cell.fill
  · intro j hj
    have B := leDigits_sound V L b hj
    have C := leDigits_sound U W c hj
    rw [clear j hj,shifted] at B
    rw [add j hj,shifted] at C
    refine ⟨B,leDigits_sound L U a hj,C,?_⟩
    intro nz
    have J := congrArg (fun z => dig z j) d
    simp only [dig_and,(mask_ok hm hj).resolve_left nz,and_all (digit_lt _ _)] at J
    exact J
  · rw [if_neg (by omega),Cell.dig_eq,el,Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg (by omega),Cell.dig_eq,eu,Nat.mod_eq_of_lt (by omega)]

end Three.Packed
