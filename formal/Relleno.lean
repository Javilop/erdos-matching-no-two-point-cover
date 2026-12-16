import TiposHM

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}



variable {L E A B C D S U X Y : Edge n} {c i j x y : Fin n} {p : Edge n → Prop}

structure Trace (L : Edge n) (c : Fin n) (E X R : Edge n) : Prop where
  inc : X ⊆ R
  rest : ∀ z ∈ insert c (L ∪ E), z ∈ R → z ∈ X

lemma Trace.touch {R : Edge n} (t : Trace L c E X R)
    (x : test L c E (insert i X)) : test L c E (insert i R) := by
  apply test_mono x
  exact fun _ _ h => insert_subset_insert i t.inc h

lemma Trace.miss {R : Edge n} (t : Trace L c E X R)
    (x : ¬test L c E (insert j X)) : ¬test L c E (insert j R) := by
  intro h
  apply x
  apply test_mono h
  intro z hz m
  rcases mem_insert.mp m with rfl|a
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (t.rest z hz a)

lemma Trace.e_part {R : Edge n} (t : Trace L c E X R) :
    ∀ z ∈ E, z ∈ R → z ∈ X :=
  fun _ e => t.rest _ (mem_insert_of_mem (mem_union_right _ e))

lemma Trace.no_e {R : Edge n} (t : Trace L c E X R)
    (d : Disjoint X E) : Disjoint R E :=
  disjoint_left.mpr fun x a b => disjoint_left.mp d (t.e_part x b a) b

lemma Trace.no_c {R : Edge n} (t : Trace L c E X R)
    (d : c ∉ X) : c ∉ R :=
  fun a => d (t.rest c (mem_insert_self _ _) a)

lemma one_fails (s : Seeds L c E r) (jl : j ∉ L) :
    ¬ test L c E (insert j (∅ : Edge n)) := by
  obtain ⟨x,xe,ne⟩ := s.another j
  rintro (touch|⟨cm,hit⟩|sub)
  · exact touch (by simp [jl])
  · have eq : c=j := by simpa using cm
    exact hit (by rw [← eq];simp [s.ce])
  · simpa [ne] using sub xe

lemma side_pair (s : Seeds L c E r)
    (v : Variable (hybrid L c E r) r i j A) :
    ∃ Y : Edge n, Y.card ≤ r ∧ Disjoint Y L ∧ Y ⊆ insert c E ∧
      Disjoint Y (insert j A) ∧ (∀ Z : Edge n, Y ⊆ Z → test L c E Z) := by
  by_cases ca : c ∈ insert j A
  · exact ⟨E,s.ele,s.el,subset_insert _ _,(v.no_pair ca).symm,
      fun _ sub => .inr (.inr sub)⟩
  obtain ⟨x,xe,xj,xa⟩ := v.spare
  refine ⟨{c,x},?_,?_,?_,?_,?_⟩
  · have h := card_insert_le c ({x} : Edge n)
    rw [card_singleton] at h
    have := s.rank;omega
  · simp [disjoint_insert_left,s.separate,disjoint_left.mp s.el xe]
  · exact insert_subset (mem_insert_self _ _)
      (singleton_subset_iff.mpr (mem_insert_of_mem xe))
  · exact disjoint_insert_left.mpr ⟨ca,disjoint_singleton_left.mpr (by simp [xj,xa])⟩
  · intro Z h
    exact Or.inr (Or.inl ⟨h (mem_insert_self _ _),fun d =>
      disjoint_left.mp d (h (by simp)) xe⟩)


#print axioms side_pair

end Three
