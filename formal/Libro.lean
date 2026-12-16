import Filas4

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}

/-- Binary ledger. Addresses are read from the least significant bit. -/
inductive Sheet where
  | one (p : Cell) (pos neg : ℕ)
  | fork (l r : Sheet)
namespace Sheet
def get : Sheet → ℕ → Cell
  | .one p _ _, _ => p
  | .fork a b, i => if Nat.beq (i%2) 0 then a.get (i/2) else b.get (i/2)

def put : Sheet → ℕ → ℕ → ℕ → Sheet
  | .one p l r, _, u, v => .one p (l+u) (r+v)
  | .fork a b, i, u, v => if Nat.beq (i%2) 0 then .fork (a.put (i/2) u v) b
    else .fork a (b.put (i/2) u v)

def value (F : Family n) : Sheet → ℤ
  | .one p l r => ((l:ℤ)-r)*(score F p:ℤ)
  | .fork a b => a.value F + b.value F

def valid (n r m : ℕ) : Sheet → Bool
  | .one p _ _ => checkBox r n 0 0 m p
  | .fork a b => a.valid n r m && b.valid n r m

def clean : Sheet → Bool
  | .one _ l r => Nat.beq l 0 && Nat.beq r 0
  | .fork a b => a.clean && b.clean

def size (n : ℕ) : Sheet → ℕ
  | .one p _ _ => wt n p
  | .fork a b => a.size n + b.size n

def allowance (n D : ℕ) : Sheet → ℕ
  | .one p l r =>
    let need := D * wt n p + r - l
    if Nat.beq need 0 then 0 else if isZero n p then 0 else need
  | .fork a b => a.allowance n D + b.allowance n D

def mass (F : Family n) : Sheet → ℕ
  | .one p _ _ => wt n p * score F p
  | .fork a b => a.mass F + b.mass F

def leftTag (n m : ℕ) : Sheet → ℕ
  | .one p _ _ => tag n m p
  | .fork a _ => a.leftTag n m
def rightTag (n m : ℕ) : Sheet → ℕ
  | .one p _ _ => tag n m p
  | .fork _ b => b.rightTag n m
def sorted (n m : ℕ) : Sheet → Bool
  | .one _ _ _ => true
  | .fork a b => a.sorted n m && b.sorted n m && Nat.blt (a.rightTag n m) (b.leftTag n m)

def edges (n : ℕ) : Sheet → Family n
  | .one p _ _ => orbit n p
  | .fork a b => a.edges n ∪ b.edges n

variable {F : Family n} {m : ℕ} {S : Sheet}

lemma clean_zero (F : Family n) (h : S.clean = true) : S.value F = 0 := by
  induction S with
  | one p l r =>
    simp [clean,Nat.beq_eq] at h
    simp [value,h]
  | fork a b u v =>
    simp [clean] at h
    rw [value,u h.1,v h.2,add_zero]

lemma get_valid (h : S.valid n r m = true) (i : ℕ) : (S.get i).Valid n r m := by
  induction S generalizing i with
  | one p l b => exact h
  | fork a b u v =>
    simp only [valid,Bool.and_eq_true] at h
    rw [get]
    split
    · exact u h.1 _
    · exact v h.2 _

@[simp] lemma valid_put (S : Sheet) (i x y : ℕ) :
    (S.put i x y).valid n r m = S.valid n r m := by
  induction S generalizing i with
  | one => rfl
  | fork a b u v =>
    rw [put]
    split <;> simp only [valid,u,v]

@[simp] lemma get_put (S : Sheet) (i x y j : ℕ) :
    (S.put i x y).get j = S.get j := by
  induction S generalizing i j with
  | one => rfl
  | fork a b u v =>
    rw [put]
    split <;> simp only [get,u,v]

lemma value_put (F : Family n) (S : Sheet) (i x y : ℕ) :
    (S.put i x y).value F = S.value F + ((x:ℤ)-y)*(score F (S.get i):ℤ) := by
  induction S generalizing i with
  | one =>
    simp only [put,value,get,Nat.cast_add]
    ring
  | fork a b u v =>
    rw [put,get]
    split <;> simp only [value,u,v] <;> ring

lemma pay (G : Game F r) (V : S.valid n r m = true) (D : ℕ) :
    (D:ℤ) * S.mass F ≤ S.value F + (S.allowance n D:ℤ) * 2^n := by
  induction S with
  | one p l b =>
    have hv : p.Valid n r m := V
    have ub : (score F p : ℤ) ≤ 2^n := by exact_mod_cast score_le F p
    have hpos : (0:ℤ) ≤ score F p := by omega
    simp only [mass,value,allowance,Nat.cast_mul]
    by_cases h : D*wt n p + b ≤ l
    · have h' : (D:ℤ)*(wt n p) + b ≤ l := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h]
      rw [if_pos (by decide : Nat.beq 0 0 = true), Nat.cast_zero,zero_mul,add_zero]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by omega) hpos
    · have hn := Nat.sub_ne_zero_of_lt (lt_of_not_ge h)
      have ee : ¬ Nat.beq (D*wt n p+b-l) 0 = true := by rw [Nat.beq_eq]; exact hn
      rw [if_neg ee]
      split
      · next hz => simp [G.zero hv hz]
      · have ll : (D:ℤ)*wt n p + b - l ≥ 0 := by
          have h' : (l:ℤ) < (D:ℤ)*wt n p + b := by exact_mod_cast (lt_of_not_ge h)
          omega
        rw [Int.natCast_sub (by omega : l ≤ D*wt n p+b),Nat.cast_add,Nat.cast_mul]
        nlinarith only [mul_le_mul_of_nonneg_left ub ll]
  | fork a b u v =>
    simp only [valid,Bool.and_eq_true] at V
    simp only [mass,value,allowance,Nat.cast_add,mul_add,add_mul]
    linarith only [u V.1,v V.2]

structure Counted (S : Sheet) (F : Family n) (r m : ℕ) : Prop where
  ordered : S.leftTag n m ≤ S.rightTag n m
  locate : ∀ e ∈ S.edges n, ∃ p : Cell, p.Valid n r m ∧ e ∈ orbit n p ∧
    S.leftTag n m ≤ tag n m p ∧ tag n m p ≤ S.rightTag n m
  count : (S.edges n).card = S.size n
  eval : S.mass F = 2^n * ∑ e ∈ S.edges n, bit F e

lemma counted (F : Family n) (V : S.valid n r m = true)
    (ord : S.sorted n m = true) : Counted S F r m := by
  induction S with
  | one p l b =>
    have h : p.Valid n r m := V
    exact ⟨le_rfl,fun _ e => ⟨p,h,e,le_rfl,le_rfl⟩,orbit_card h,score_scale F h⟩
  | fork a b u v =>
    simp only [valid,Bool.and_eq_true] at V
    simp only [sorted,Bool.and_eq_true,Nat.blt_eq] at ord
    have A := u V.1 ord.1.1
    have B := v V.2 ord.1.2
    have H := ord.2
    have D : Disjoint (a.edges n) (b.edges n) := by
      apply disjoint_left.mpr
      intro e e1 e2
      obtain ⟨p,hp,h,_,l⟩ := A.locate e e1
      obtain ⟨q,hq,i,j,_⟩ := B.locate e e2
      have neq := ne_of_lt (lt_of_le_of_lt l (lt_of_lt_of_le H j))
      exact disjoint_left.mp (orbit_disjoint hp hq neq) h i
    refine ⟨le_trans A.ordered (le_trans H.le B.ordered),?_,?_,?_⟩
    · intro e he
      rcases mem_union.mp he with h|h
      · obtain ⟨p,hp,f,l,g⟩ := A.locate e h
        exact ⟨p,hp,f,l,g.trans (H.le.trans B.ordered)⟩
      · obtain ⟨p,hp,f,l,g⟩ := B.locate e h
        exact ⟨p,hp,f,A.ordered.trans (H.le.trans l),g⟩
    · rw [edges,card_union_of_disjoint D,A.count,B.count,size]
    · rw [mass,edges,sum_union D,Nat.mul_add,A.eval,B.eval]

theorem total (G : Game F r) (V : S.valid n r m = true) (ord : S.sorted n m = true)
    (sz : S.size n = n.choose r) : S.mass F = 2^n * F.card := by
  have H := counted F V ord
  have sub : S.edges n ⊆ (univ : Finset (Fin n)).powersetCard r := by
    intro e he
    obtain ⟨p,hp,h,_,_⟩ := H.locate e he
    exact orbit_good hp h
  have eq := eq_of_subset_of_card_le sub (by rw [card_powersetCard,card_univ,Fintype.card_fin,H.count,sz])
  have id : ((S.edges n).filter (· ∈ F)) = F := by
    rw [eq]
    ext e
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => h.2, fun h => ⟨⟨subset_univ _,G.uniform e h⟩,h⟩⟩
  rw [H.eval]
  simp only [bit,← sum_filter,id]
  simp

end Sheet
end Three
