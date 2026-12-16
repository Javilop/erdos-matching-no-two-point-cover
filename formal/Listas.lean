import Intercambio
import Dos

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}



variable {H : Fin 2 → Family n} {A B C : Edge n} {i j : Fin n}

def HitsDraw (H : Fin 2 → Family n) (k : ℕ) :=
  ∀ a : Fin 2 → Edge n, (∀ i, (a i).card = k) →
    (∀ i j, i ≠ j → Disjoint (a i) (a j)) → ∃ i, a i ∈ H i

lemma exactly_one_list (u : ∀ i, ∀ e ∈ H i, e.card = k) (cap : 2*k ≤ n)
    (block : HitsDraw H k) (full : ∑ i, (H i).card = n.choose k)
    (a : Fin 2 → Edge n) (s : ∀ i, (a i).card = k)
    (dis : ∀ i j, i ≠ j → Disjoint (a i) (a j)) :
    ∑ i, bit (H i) (a i) = 1 := by
  apply same_at_every_draw (by omega : k ≤ n) H a u s (by simpa using full)
  right
  intro σ
  obtain ⟨i,hi⟩ := block (fun i => (a i).map σ.toEmbedding)
    (fun i => (card_map _).trans (s i))
    (fun _ _ ne => (disjoint_map σ.toEmbedding).mpr (dis _ _ ne))
  have step : bit (H i) ((a i).map σ.toEmbedding) = 1 := if_pos hi
  rw [← step]
  exact single_le_sum (f := fun i => bit (H i) ((a i).map σ.toEmbedding))
    (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma two_bits (u : ∀ i, ∀ e ∈ H i, e.card = k) (cap : 2*k ≤ n)
    (block : HitsDraw H k) (full : ∑ i, (H i).card = n.choose k)
    (a : A.card = k) (b : B.card = k) (ab : Disjoint A B) :
    bit (H 0) A + bit (H 1) B = 1 := by
  let v : Fin 2 → Edge n := Fin.cons A (fun _ => B)
  have s (i : Fin 2) : (v i).card = k := by
    fin_cases i
    · exact a
    · exact b
  have ds (i j : Fin 2) (ne : i ≠ j) : Disjoint (v i) (v j) := by
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact ab
    · exact ab.symm
    · exact (ne rfl).elim
  have h := exactly_one_list u cap block full v s ds
  rw [Fin.sum_univ_two] at h
  exact h

lemma list_constant (u : ∀ i, ∀ e ∈ H i, e.card = k) (cap : 2*k+1 ≤ n)
    (block : HitsDraw H k) (full : ∑ i, (H i).card = n.choose k)
    (t : Fin 2) (a : A ∈ H t) (b : B.card = k) : B ∈ H t := by
  by_contra hb
  obtain ⟨R,x,y,rw',ne,xr,yr,yes,no⟩ :=
    boundary_edge (fun a => a ∈ H t) (u _ _ a) b a hb
  let W := insert x (insert y R)
  have room : k + W.card ≤ n := by
    have := card_insert_le y R
    have h : W.card ≤ _ := card_insert_le x _
    omega
  obtain ⟨P,p,wp⟩ := spare_one room
  have cmp {A B : Edge n} := two_bits (A:=A) (B:=B) u (by omega) block full
  have r : R ⊆ W := (subset_insert _ _).trans (subset_insert _ _)
  have X : insert x R ⊆ W := insert_subset (mem_insert_self _ _) r
  have Y : insert y R ⊆ W := insert_subset (mem_insert_of_mem (mem_insert_self _ _)) r
  have sx := (card_insert_of_notMem xr).trans rw'
  have sy := (card_insert_of_notMem yr).trans rw'
  have e : bit (H t) (insert x R) = bit (H t) (insert y R) := by
    fin_cases t
    · change bit (H 0) _ = bit (H 0) _
      have := cmp sx p (wp.mono_left X)
      have := cmp sy p (wp.mono_left Y)
      omega
    · change bit (H 1) _ = bit (H 1) _
      have := cmp p sx (wp.mono_left X).symm
      have := cmp p sy (wp.mono_left Y).symm
      omega
  simp [bit,yes,no] at e

theorem one_full_list (u : ∀ i, ∀ e ∈ H i, e.card = k) (cap : 2*k+1 ≤ n)
    (block : HitsDraw H k) (lim : ∑ i, (H i).card ≤ n.choose k) :
    ∃ t, ∀ B : Edge n, B.card = k → B ∈ H t := by
  have size := show 2*k ≤ n by omega
  have full := lim.antisymm (two_lists H u size block)
  obtain ⟨i,hi⟩ := block (bunch2 size) (bsize2 size) (fun _ _ ne => bdis2 size ne)
  exact ⟨i,fun _ => list_constant u cap block full i hi⟩

#print axioms one_full_list

end Three
