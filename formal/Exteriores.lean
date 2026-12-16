import Segundo

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}
variable {L E A B C D S U X Y P Q : Edge n} {c i j x y : Fin n} {p : Edge n → Prop}

theorem Seeds.link_e (s : Seeds L c E r) (hn : 3*r+1 ≤ n) (ne : i ≠ j)
    (ie : i ∈ E) : Linked (hybrid L c E r) r i j := by
  intro p same A B v w
  have il := disjoint_left.mp s.el ie
  obtain ⟨je,jc,_⟩ := v.for_e s ie
  have h : (E.erase i).card + 1 = r := (card_erase_add_one ie).trans s.size
  have hub : Variable (hybrid L c E r) r i j (E.erase i) := by
    refine ⟨h,notMem_erase _ _,fun h => je (mem_of_mem_erase h),?_,?_⟩
    · rw [insert_erase ie]
      exact hybrid_mem.mpr ⟨s.size, .inr (.inr Subset.rfl)⟩
    · intro hm
      rcases (hybrid_mem.mp hm).2 with t|hh|sub
      · exact t (disjoint_insert_left.mpr ⟨v.jl,s.el.mono_left (erase_subset _ _)⟩)
      · exact s.ce (mem_of_mem_erase ((mem_insert.mp hh.1).resolve_left jc.symm))
      · exact notMem_erase _ _ ((mem_insert.mp (sub ie)).resolve_left ne)
  have link (U : Edge n) (u : Variable (hybrid L c E r) r i j U) :
      p U ↔ p (E.erase i) := by
    rcases (u.for_e s ie).2.2 with sub|d
    · have eq := eq_of_subset_of_card_le sub (by have := u.width;omega)
      rw [eq]
    · exact s.neutral_step (by omega) il same u hub (d.2.mono_right (erase_subset _ _))
  exact (link _ v).trans (link _ w).symm

theorem Mixed.linked (hr : 4 ≤ r) (hn : 3*r+1 ≤ n) (F : Family n) (h : Mixed F r)
    (i j : Fin n) (ne : i ≠ j) : Linked F r i j := by
  obtain ⟨L,c,E,s,rfl⟩ := h
  intro p same A B v w
  rcases v.role with il | rfl | ie
  · exact s.link_l hn il p same v w
  · exact s.link_c hr hn ne p same v w
  · exact s.link_e hn ne ie p same v w

#print axioms Seeds.link_e
#print axioms Mixed.linked

end Three
