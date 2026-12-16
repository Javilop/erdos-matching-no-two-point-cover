import Vecinos

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}



variable {L E A B C D S U X Y : Edge n} {c i j x y : Fin n} {p : Edge n → Prop}

lemma Variable.in_test (v : Variable (hybrid L c E r) r i j A) :
    test L c E (insert i A) := (hybrid_mem.mp v.yes).2

lemma Variable.out_test (v : Variable (hybrid L c E r) r i j A) :
    ¬ test L c E (insert j A) :=
  fun h => v.no (hybrid_mem.mpr ⟨(card_insert_of_notMem v.right).trans v.width,h⟩)

lemma Variable.jl (v : Variable (hybrid L c E r) r i j A) : j ∉ L :=
  fun a => v.out_test (.inl (fun h => disjoint_left.mp h (mem_insert_self _ _) a))

lemma Variable.dl (v : Variable (hybrid L c E r) r i j A) : Disjoint A L :=
  by_contra fun a => v.out_test (.inl (kernel_meet (subset_insert _ _) a))

lemma Variable.no_pair (v : Variable (hybrid L c E r) r i j A)
    (h : c ∈ insert j A) : Disjoint (insert j A) E :=
  by_contra fun d => v.out_test (.inr (.inl ⟨h,d⟩))

lemma Variable.spare (v : Variable (hybrid L c E r) r i j A) :
    ∃ x ∈ E, x ≠ j ∧ x ∉ A := by
  obtain ⟨x,xe,nm⟩ := not_subset.mp (show ¬ E ⊆ insert j A from
    fun h => v.out_test (.inr (.inr h)))
  exact ⟨x,xe,not_or.mp (mt mem_insert.mpr nm)⟩

lemma Variable.role (v : Variable (hybrid L c E r) r i j A) :
    i ∈ L ∨ i=c ∨ i ∈ E := by
  by_contra! h
  apply v.out_test
  apply test_mono v.in_test
  intro z hz m
  have zi : z ≠ i := fun e => by
    subst z
    simp [h.1,h.2.1,h.2.2] at hz
  exact mem_insert_of_mem ((mem_insert.mp m).resolve_left zi)

lemma Seeds.another (s : Seeds L c E r) (i : Fin n) : ∃ x ∈ E, x ≠ i := by
  by_contra! h
  have sub : E ⊆ {i} := fun a ha => mem_singleton.mpr (h a ha)
  have := s.ege
  have z := card_le_card sub
  rw [card_singleton] at z
  omega

lemma Variable.for_c (s : Seeds L c E r)
    (v : Variable (hybrid L c E r) r c j A) : ¬ Disjoint A E := by
  have yes := v.in_test
  have d : Disjoint (insert c A) L := disjoint_insert_left.mpr ⟨s.separate,v.dl⟩
  rcases yes.resolve_left (not_not.mpr d) with h|h
  · exact fun a => h.2 (disjoint_insert_left.mpr ⟨s.ce,a⟩)
  · obtain ⟨x,xe,xn⟩ := s.another c
    exact fun a => disjoint_left.mp a ((mem_insert.mp (h xe)).resolve_left xn) xe

lemma Variable.for_e (s : Seeds L c E r)
    (v : Variable (hybrid L c E r) r i j A) (ie : i ∈ E) :
    j ∉ E ∧ j ≠ c ∧
      (E.erase i ⊆ A ∨ (c ∈ A ∧ Disjoint A E)) := by
  have il := disjoint_left.mp s.el ie
  have ic : i ≠ c := fun eq => s.ce (eq ▸ ie)
  have d : Disjoint (insert i A) L := disjoint_insert_left.mpr ⟨il,v.dl⟩
  rcases v.in_test.resolve_left (not_not.mpr d) with h|h
  · have ca := (mem_insert.mp h.1).resolve_left ic.symm
    obtain ⟨je,a⟩ := disjoint_insert_left.mp (v.no_pair (mem_insert_of_mem ca))
    exact ⟨je,fun e => v.right (e.symm ▸ ca),Or.inr ⟨ca,a⟩⟩
  · have sub : E.erase i ⊆ A := by
      intro x hx
      obtain ⟨ne,xe⟩ := mem_erase.mp hx
      exact (mem_insert.mp (h xe)).resolve_left ne
    have je : j ∉ E := by
      intro e
      by_cases ji : j = i
      · apply v.out_test
        exact .inr (.inr (ji.symm ▸ h))
      exact v.right (sub (mem_erase.mpr ⟨ji,e⟩))
    obtain ⟨x,xe,xn⟩ := s.another i
    have xa := sub (mem_erase.mpr ⟨xn,xe⟩)
    have jc : j ≠ c := by
      rintro rfl
      exact disjoint_left.mp (v.no_pair (mem_insert_self _ _)) (mem_insert_of_mem xa) xe
    exact ⟨je,jc,Or.inl sub⟩

lemma Seeds.neutral (s : Seeds L c E r) (hn : 3*r ≤ n) (il : i ∉ L)
    (v : Variable (hybrid L c E r) r i j A)
    (w : Variable (hybrid L c E r) r i j B) :
    Spare (hybrid L c E r) (banned i j A B) := by
  have cap := ban_card v w
  exact complete_spare (r:=r) (by omega)
    (by have := s.one; have := s.rank;omega : L.card ≤ r)
    (banned_out il v.jl v.dl w.dl)
    (fun _ z h => hybrid_mem.mpr ⟨z,Or.inl
      (kernel_meet h (by simp [← card_eq_zero,s.one]))⟩)

#print axioms Variable.for_e
#print axioms Seeds.neutral
end Three
