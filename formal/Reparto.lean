import Uniformes
import ControlHM

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}



variable {p b : ℕ}

lemma same_at_every_draw (h : k ≤ n) (H : Fin p → Family n) (B : Fin p → Edge n)
    (u : ∀ i, ∀ e ∈ H i, e.card = k) (s : ∀ i, (B i).card = k)
    (full : ∑ i, (H i).card = n.choose k * b)
    (constant : (∀ σ : Equiv.Perm (Fin n), ∑ i, bit (H i) ((B i).map σ.toEmbedding) ≤ b)
        ∨ (∀ σ : Equiv.Perm (Fin n), b ≤ ∑ i, bit (H i) ((B i).map σ.toEmbedding))) :
    ∑ i, bit (H i) (B i) = b := by
  let G := Equiv.Perm (Fin n)
  let f (σ : G) := ∑ i, bit (H i) ((B i).map σ.toEmbedding)
  have eq : ∑ σ : G, f σ = ∑ _ : G, b := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos h)
    unfold f
    rw [sum_comm,mul_sum]
    calc
      _ = ∑ i, Fintype.card G * (H i).card :=
        sum_congr rfl fun i _ => total_visits (H i) (u i) (s i)
      _ = _ := by rw [← mul_sum,full,sum_const,card_univ,smul_eq_mul];ac_rfl
  have special : f (Equiv.refl (Fin n)) = b := by
    rcases constant with low|high
    · by_contra hb
      exact eq.not_lt (sum_lt_sum (fun σ _ => low σ)
        ⟨_,mem_univ _,lt_of_le_of_ne (low _) hb⟩)
    · by_contra hb
      exact eq.symm.not_lt (sum_lt_sum (fun σ _ => high σ)
        ⟨_,mem_univ _,lt_of_le_of_ne (high _) (Ne.symm hb)⟩)
  simpa [f] using special

variable {F : Family n} {U A B C D : Edge n} {i j : Fin n}

lemma every_partition (hr : 0 < r) (hn : 3*r = n) (L : Legal F r)
    (e : F.card = (n-1).choose r)
    (a : A.card = r) (b : B.card = r) (c : C.card = r)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    bit F A + bit F B + bit F C = 2 := by
  let v : Fin 3 → Edge n := Fin.cons A (Fin.cons B (fun _ => C))
  have width (i : Fin 3) : (v i).card = r := by
    fin_cases i
    · exact a
    · exact b
    · exact c
  have dis (i j : Fin 3) (ne : i ≠ j) : Disjoint (v i) (v j) := by
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact ab
    · exact ac
    · exact ab.symm
    · exact (ne rfl).elim
    · exact bc
    · exact ac.symm
    · exact bc.symm
    · exact (ne rfl).elim
  have full : ∑ _ : Fin 3, F.card = n.choose r * 2 := by
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,e]
    have fact := Nat.choose_mul_succ_eq (n-1) r
    rw [show n-1+1 = n by omega,show n-r = 2*r by omega] at fact
    apply Nat.eq_of_mul_eq_mul_left hr
    calc
      _ = (n-1).choose r * (3*r) := by ac_rfl
      _ = n.choose r * (2*r) := by rw [hn,fact]
      _ = _ := by ac_rfl
  have cap (σ : Equiv.Perm (Fin n)) : ∑ i, bit F ((v i).map σ.toEmbedding) ≤ 2 := by
    apply at_most_two F L.free
    · exact fun i j ne => (disjoint_map σ.toEmbedding).mpr (dis _ _ ne)
    · intro i
      exact card_pos.mp (by rw [card_map,width];exact hr)
  have eq := same_at_every_draw (by omega : r ≤ n) (fun _ => F) v
    (fun _ => L.unif) width full (Or.inl cap)
  rw [Fin.sum_univ_three] at eq
  exact eq

lemma spare_one (size : r + U.card ≤ n) :
    ∃ B : Edge n, B.card = r ∧ Disjoint U B := by
  have room : r ≤ ((univ : Edge n) \ U).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨B,h,v⟩ := exists_subset_card_eq room
  exact ⟨B,v,disjoint_left.mpr fun _ u b => (mem_sdiff.mp (h b)).2 u⟩

#print axioms every_partition
end Three
