import Fajas

open Finset Erdos1020Proof
namespace Three.Packed

variable {n r m x i : ℕ} {p : Cell}

lemma tag_fast (hm : maskOK n m = true) (p : Cell) :
    tag n m p = p.lo &&& m := by
  induction n generalizing m p with
  | zero =>
    simp only [maskOK,Nat.beq_eq] at hm
    simp [hm,tag]
  | succ n ih =>
    simp only [maskOK,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at hm
    have H := Nat.mod_add_div (p.lo &&& m) 64
    have t : (p.lo &&& m) / 64 = p.lo/64 &&& (m/64) := by
      simpa only [Nat.shiftRight_eq_div_pow] using (Nat.shiftRight_and_distrib (i:=6) (a:=p.lo) (b:=m))
    rw [tag,ih hm.2 p.tail]
    rw [t] at H
    have mod : (p.lo &&& m) % 64 = p.lo % 64 &&& (m % 64) := Nat.and_mod_two_pow (n:=6)
    rw [mod] at H
    rcases hm.1 with h|h
    · simpa only [h,Nat.and_zero,Nat.beq_eq,if_true,Cell.tail] using H
    · rw [h,and_all (Nat.mod_lt _ (by decide))] at H
      simpa [h,Cell.tail,Cell.base,dig] using H

def digitSum (n x : ℕ) := ∑ i ∈ range n, dig x i

lemma sum_mod (h : x < 64^n) : digitSum n x % 63 = x % 63 := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero] at h
    have : x = 0 := by omega
    simp [digitSum,this]
  | succ n ih =>
    have h' : x/64 < 64^n := by
      rwa [Nat.div_lt_iff_lt_mul (by decide),← pow_succ]
    have R := ih (x:=x/64) h'
    have hh : digitSum (n+1) x = digitSum n (x/64)+x%64 := by
      simp only [digitSum,sum_range_succ',dig]
    rw [hh]
    have := Nat.mod_add_div x 64
    omega

def norm (n : ℕ) (p : Cell) := Nat.ble p.lo p.hi && Nat.blt p.hi (64^n)

def fastWeight (n : ℕ) (p : Cell) :=
  if norm n p then 2 ^ ((p.hi-p.lo)%63) else wt n p

lemma wt_fast (hn : n ≤ 31) (hp : p.Valid n r m) : fastWeight n p = wt n p := by
  unfold fastWeight
  split
  · next ht =>
    simp only [norm,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at ht
    have H : digitSum n (p.hi-p.lo) = (coords n p).card := by
      rw [digitSum]
      have hcnt : (coords n p).card =
            ∑ i ∈ range n, (if dig p.lo i ≠ dig p.hi i then 1 else 0:ℕ) := by
        rw [← sum_filter]
        simp [coords]
      rw [hcnt]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      have B := small hp hi'
      rw [dig_sub ht.1 (fun _ h => (small hp h).1) hi']
      split <;> omega
    have ht' : p.hi-p.lo < 64^n := by omega
    have lim : (coords n p).card < 63 := by
      have c : (coords n p).card ≤ (range n).card := card_filter_le _ _
      rw [card_range] at c
      omega
    rw [← sum_mod ht',H,Nat.mod_eq_of_lt lim,wt_eq]
  · rfl

def fastZero (n : ℕ) (p : Cell) :=
  leDigits n (p.hi+p.hi+p.hi) (deadlines n 1)

lemma zero_ok (hn : n ≤ 31) (hr : r ≤ 10) (hp : p.Valid n r m)
    (test : fastZero n p = true) : isZero n p = true := by
  have B (i) (hi : i<n) := (small hp hi).2.2.trans hr
  apply getFit
  intro i hi
  have H := run3 hn B B B test hi
  have R := (small hp hi).1
  simp only [Draw.left, Draw.right,dig_zero,if_true]
  omega

end Three.Packed
