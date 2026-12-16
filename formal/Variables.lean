import Nombres
import Extender

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}



variable {M F : Family n} {U A B C D : Edge n} {i j : Fin n}

lemma no_three_members (h : Legal F r) (hr : 0 < r)
    (a : A ∈ F) (b : B ∈ F) (c : C ∈ F)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) : False := by
  let v : Fin 3 → Edge n := Fin.cons A (Fin.cons B (fun _ => C))
  have mem (i : Fin 3) : v i ∈ F := by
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
  have less := at_most_two F h.free v dis
    (fun i => card_pos.mp ((h.unif _ (mem i)).symm ▸ hr))
  have val (i : Fin 3) (_ : i ∈ (univ : Finset (Fin 3))) : bit F (v i) = 1 := by
    simp [bit,mem]
  rw [sum_const_nat val] at less
  simp at less

lemma unchanged {a : Edge n} (g : a ∈ shift i j F) (hi : i ∉ a) : a ∈ F := by
  exact by_contra (fun e => hi (singleton_subset_iff.mp
    (UV.le_of_mem_compression_of_notMem g e)))

lemma lift_tail (ne : i ≠ j) (ins : insert i A ∈ shift i j F) (hi : i ∉ A) :
    insert i A ∈ F ∨ insert j A ∈ F := by
  by_cases h : insert i A ∈ F
  · exact Or.inl h
  · right
    have old := UV.sup_sdiff_mem_of_mem_compression_of_notMem ins h
    convert old using 1
    ext x
    simp only [mem_insert, mem_sdiff, mem_singleton]
    by_cases xi : x=i
    · subst x
      simp [hi,ne]
    · simp [xi]

/-- Replacement of i by j changes membership precisely on these tails. -/
structure Variable (M : Family n) (r : ℕ) (i j : Fin n) (A : Edge n) : Prop where
  width : A.card+1 = r
  left : i ∉ A
  right : j ∉ A
  yes : insert i A ∈ M
  no : insert j A ∉ M

def banned (i j : Fin n) (A B : Edge n) := insert i (insert j (A ∪ B))

def Spare (M : Family n) (U : Edge n) :=
  ∃ C ∈ M, Disjoint U C

def Coherent (M : Family n) (r : ℕ) (i j : Fin n) (p : Edge n → Prop) :=
  ∀ ⦃A B⦄, Variable M r i j A → Variable M r i j B →
    Disjoint A B → Spare M (banned i j A B) → (p A ↔ p B)

def Linked (M : Family n) (r : ℕ) (i j : Fin n) :=
  ∀ p : Edge n → Prop, Coherent M r i j p →
    ∀ ⦃A B⦄, Variable M r i j A → Variable M r i j B → (p A ↔ p B)

lemma ban_card (v : Variable M r i j A) (w : Variable M r i j B) :
    (banned i j A B).card ≤ 2*r := by
  have := v.width;have := w.width
  have := card_union_le A B
  have := card_insert_le j (A ∪ B)
  have := card_insert_le i (insert j (A ∪ B))
  unfold banned
  omega

@[simp] lemma mem_banned {x : Fin n} :
    x ∈ banned i j A B ↔ x=i ∨ x=j ∨ x ∈ A ∨ x ∈ B := by simp [banned]

lemma impossible_orientation (L : Legal F r) (hr : 0 < r) (ne : i ≠ j)
    (v : Variable (shift i j F) r i j A) (w : Variable (shift i j F) r i j B)
    (dis : Disjoint A B) (o : Spare (shift i j F) (banned i j A B))
    (ha : insert i A ∈ F) (hb : insert j B ∈ F) : False := by
  obtain ⟨C,hc,uc⟩ := o
  have xi : i ∈ banned i j A B := mem_banned.mpr (Or.inl rfl)
  have subA : insert i A ⊆ banned i j A B := insert_subset xi
    (fun _ hx => mem_banned.mpr (by tauto))
  have subB : insert j B ⊆ banned i j A B := insert_subset
    (mem_banned.mpr (by tauto)) (fun _ hx => mem_banned.mpr (by tauto))
  apply no_three_members L hr ha hb
    (unchanged hc (disjoint_left.mp uc xi)) _
    (uc.mono_left subA) (uc.mono_left subB)
  exact disjoint_insert_left.mpr ⟨by simp [ne,w.left],
    disjoint_insert_right.mpr ⟨v.right,dis⟩⟩

lemma consistent_orientation (L : Legal F r) (hr : 0 < r) (ne : i ≠ j) :
    Coherent (shift i j F) r i j (fun A => insert i A ∈ F) := by
  intro A B v w dis both
  constructor
  · intro yes
    exact (lift_tail ne w.yes w.left).resolve_right
      (impossible_orientation L hr ne v w dis both yes)
  · intro yes
    rw [show banned i j A B = banned i j B A by unfold banned;rw [union_comm]] at both
    exact (lift_tail ne v.yes v.left).resolve_right
      (impossible_orientation L hr ne w v dis.symm both yes)

lemma right_stays (ne : i ≠ j) (ins : insert j A ∈ shift i j F)
    (hi : i ∉ A) (hj : j ∉ A) : insert i A ∈ F := by
  have h := UV.sup_sdiff_mem_of_mem_compression ins
    (singleton_subset_iff.mpr (mem_insert_self _ _))
    (disjoint_singleton_left.mpr (by simp [ne,hi]))
  convert h using 1
  ext x
  simp only [mem_insert, mem_sdiff, mem_singleton]
  by_cases hxi : x = i
  · subst x; simp [ne]
  · by_cases hxj : x = j
    · subst x; simp [hxi,hj]
    · simp [hxi,hxj]

lemma forced_out (L : Legal F r) (ne : i ≠ j) (e : shift i j F ≠ F) :
    ∃ A, Variable (shift i j F) r i j A ∧ insert i A ∉ F := by
  obtain ⟨a,hs,h⟩ := not_subset.mp (show ¬ shift i j F ⊆ F from
    fun t => e (eq_of_subset_of_card_le t (card_shift i j F).ge))
  have ia := singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem hs h)
  have ja := disjoint_singleton_left.mp (UV.disjoint_of_mem_compression_of_notMem hs h)
  have out : j ∉ a.erase i := fun m => ja (mem_of_mem_erase m)
  have no : insert i (a.erase i) ∉ F := by rwa [insert_erase ia]
  refine ⟨_,⟨(card_erase_add_one ia).trans ((L.move ne).unif _ hs),
    notMem_erase _ _,out,by rwa [insert_erase ia],?_⟩,no⟩
  exact fun g => no (right_stays ne g (notMem_erase _ _) out)

#print axioms forced_out
#print axioms consistent_orientation

end Three
