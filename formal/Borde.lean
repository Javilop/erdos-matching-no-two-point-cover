import Intercambio

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}



variable {F : Family n} {U A B C D : Edge n} {i j : Fin n}

lemma boundary_disjoint (hr : 0 < r) (hn : 3*r = n) (L : Legal F r)
    (e : F.card = (n-1).choose r)
    (a : A.card = r) (b : B.card = r) (ab : Disjoint A B) (no : B ∉ F) : A ∈ F := by
  obtain ⟨C,c,uc⟩ := spare_one (U:=A ∪ B) (r:=r)
    (by have := card_union_le A B; omega)
  have h := every_partition hr hn L e a b c ab (uc.mono_left subset_union_left)
    (uc.mono_left subset_union_right)
  by_contra hb
  simp only [bit,if_neg hb,if_neg no] at h
  split_ifs at h <;> omega

lemma delta_constant (hr : 0 < r) (hn : 3*r = n) (L : Legal F r)
    (e : F.card = (n-1).choose r)
    (a : A.card+1=r) (b : B.card+1=r) (ne : i ≠ j)
    (ia : i ∉ A) (ja : j ∉ A) (ib : i ∉ B) (jb : j ∉ B)
    (yes : insert i A ∈ F) (no : insert j A ∉ F) :
    insert i B ∈ F ∧ insert j B ∉ F := by
  let W := insert i (insert j (A ∪ B))
  have cap : r-1 + W.card ≤ n := by
    have := card_union_le A B
    have := card_insert_le j (A ∪ B)
    have h : W.card ≤ _ := card_insert_le i _
    omega
  obtain ⟨T,_,d,t⟩ := grow (A:=∅) (by simp) (by simp) cap
  have wi : i ∈ W := mem_insert_self _ _
  have wj : j ∈ W := mem_insert_of_mem (mem_insert_self _ _)
  have sub : A ∪ B ⊆ W := (subset_insert _ _).trans (subset_insert _ _)
  have it : i ∉ T := disjoint_left.mp d.symm wi
  have jt : j ∉ T := disjoint_left.mp d.symm wj
  have p := delta_step hr hn L e a (show T.card+1 = r by omega) ne ia ja it jt
    (d.symm.mono_left (subset_union_left.trans sub)) yes no
  exact delta_step hr hn L e (by omega) b ne it jt ib jb
    (d.mono_right (subset_union_right.trans sub)) p.1 p.2

lemma not_full_boundary (hr : 0 < r) (hn : 3*r = n) (e : F.card = (n-1).choose r) :
    ∃ B : Edge n, B.card = r ∧ B ∉ F := by
  by_contra! h
  have all : (univ : Edge n).powersetCard r ⊆ F := fun _ h' =>
    h _ (mem_powersetCard.mp h').2
  have s := card_le_card all
  rw [card_powersetCard,card_univ,Fintype.card_fin,e] at s
  have q := Nat.choose_succ_succ (n-1) (r-1)
  rw [show (n-1).succ = n by omega,show (r-1).succ = r by omega] at q
  have := Nat.choose_pos (show r-1 ≤ n-1 by omega)
  omega

/-- At the divisible boundary the unique maximum consists of all sets
    avoiding a single point. This works in every positive rank. -/
theorem boundary_clique (hr : 0 < r) (hn : 3*r = n) (L : Legal F r)
    (e : F.card = (n-1).choose r) :
    ∃ S : Edge n, S.card = n-1 ∧ F = S.powersetCard r := by
  have pos := Nat.choose_pos (show r ≤ n-1 by omega)
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨B,hb,no⟩ := not_full_boundary hr hn e
  obtain ⟨R,i,j,rw',ne,ir,jr,yes,bad⟩ :=
    boundary_edge (fun a => a ∈ F) (L.unif _ ha) hb ha no
  let S := (univ : Edge n).erase j
  have ss : S.card = n-1 := by simp [S,card_erase_of_mem]
  refine ⟨S,ss,Eq.symm (eq_of_subset_of_card_le ?_ (by rw [card_powersetCard,ss,e]))⟩
  intro X hx
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have jx : j ∉ X := fun h => notMem_erase j _ (sub h)
  let W := insert i (insert j X)
  have cap : r-1 + W.card ≤ n := by
    have := card_insert_le j X
    have h : W.card ≤ _ := card_insert_le i _
    omega
  obtain ⟨T,_,d,t⟩ := grow (A:=∅) (by simp) (by simp) cap
  have it : i ∉ T := disjoint_left.mp d.symm (mem_insert_self _ _)
  have jt : j ∉ T := disjoint_left.mp d.symm (mem_insert_of_mem (mem_insert_self _ _))
  have xb := d.symm.mono_left (show X ⊆ W from (subset_insert _ _).trans (subset_insert _ _))
  have nt := (delta_constant hr hn L e rw' (by omega) ne ir jr it jt yes bad).2
  exact boundary_disjoint hr hn L e sz ((card_insert_of_notMem jt).trans (by omega))
    (disjoint_insert_right.mpr ⟨jx,xb⟩) nt

#print axioms boundary_clique

end Three
