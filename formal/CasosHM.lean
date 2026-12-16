import Mixta

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}



variable {F : Family n} {E : Edge n} {c : Fin n}

lemma reduced_seeds (hn : 2 ≤ n) (hc : c ∈ segment n 2) (hr : 3 ≤ r)
    (dis : Disjoint E (segment n 2))
    (size : E.card = r) :
    Seeds ((segment n 2).erase c) c E r := by
  refine ⟨?_,notMem_erase _ _,?_,hr,size⟩
  · rw [card_erase_of_mem hc,segment_count hn]
  · rwa [insert_erase hc]

lemma Game.single_outside (G : Game F (k+1)) (hr : 3 ≤ k+1)
    (hn : 3*(k+1)+1 ≤ n) (ho : (outs F).Nonempty) (sm : (outs F).card < 2)
    (opt : star n (k+1) + 1 ≤ F.card + (n-(k+1+2)).choose k) :
    Mixed F (k+1) := by
  have pos := card_pos.mpr ho
  obtain ⟨a,eq⟩ := card_eq_one.mp (show (outs F).card = 1 by omega)
  obtain ⟨ha,h⟩ := mem_filter.mp (show a ∈ outs F by rw [eq];simp)
  have size := G.uniform a ha
  have dis := outside_avoids _ h
  have loss := holes_and_outs F G.uniform (by omega)
  obtain ⟨c,hc,miss⟩ := exact_holes (k:=k) (by omega) dis (by omega) (G.blocks ha)
    (by rw [size,Nat.sub_sub];omega)
  have s := reduced_seeds (by omega) hc hr dis size
  refine ⟨_,_,_,s,?_⟩
  have d := decomposition F G.uniform miss
  rw [s.to_hm size,hm,insert_erase hc]
  rw [eq,singleton_union] at d
  exact d

theorem shifted_hm (hr : 3 ≤ k+1) (hn : 3*(k+1)+1 ≤ n)
    (u : Penalty n (k+1) (k+1+2)) (G : Game F (k+1))
    (ho : (outs F).Nonempty) (eq : hmBound n (k+1) ≤ F.card) :
    Mixed F (k+1) := by
  unfold hmBound at eq
  rw [Nat.add_sub_cancel] at eq
  have sm : ¬ Far F (k+1) := by
    intro h
    have val := u F G h
    rw [Nat.add_sub_cancel] at val
    omega
  exact G.single_outside hr hn ho (Nat.lt_succ_of_le (few G (by omega) sm)) (by omega)

#print axioms Game.single_outside
#print axioms shifted_hm
end Three
