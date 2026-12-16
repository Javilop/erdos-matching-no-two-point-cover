import Anclas

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}
variable {L E A B C D S U X Y P Q : Edge n} {c i j x y : Fin n} {p : Edge n → Prop}

lemma Seeds.empty_tail (s : Seeds L c E r) (il : i ∈ L) (jl : j ∉ L)
    (u : A ⊆ remote L c E j) (a : A.card = r-1) :
    Variable (hybrid L c E r) r i j A := by
  obtain ⟨_,al,_,ja⟩ := remote_disjoint u
  have ia := disjoint_left.mp al.symm il
  have z : A.card+1 = r := by have := s.rank;omega
  exact ⟨z,ia,ja,hybrid_mem.mpr ⟨(card_insert_of_notMem ia).trans z,
      Or.inl (fun h => disjoint_left.mp h (mem_insert_self _ _) il)⟩,
    fun h => (pure_variable u).miss (one_fails s jl) (hybrid_mem.mp h).2⟩

lemma Seeds.singleton_tail (s : Seeds L c E r) (jl : j ∉ L) (jc : j ≠ c)
    (ic : i ∈ L ∨ i=c) (xe : x ∈ E) (xj : x ≠ j)
    (u : A ⊆ remote L c E j) (a : A.card = r-2) :
    Variable (hybrid L c E r) r i j (insert x A) := by
  obtain ⟨ae,al,ca,ja⟩ := remote_disjoint u
  have xa : x ∉ A := disjoint_left.mp ae.symm xe
  have xl : x ∉ L := disjoint_left.mp s.el xe
  have xc : x ≠ c := fun h => s.ce (h ▸ xe)
  have ia : i ∉ insert x A := by
    rcases ic with il|rfl
    · exact disjoint_left.mp (disjoint_insert_left.mpr ⟨xl,al⟩).symm il
    · simp [xc.symm,ca]
  have z : (insert x A).card+1 = r := by
    rw [card_insert_of_notMem xa]
    have := s.rank;omega
  refine ⟨z,ia,by simp [xj.symm,ja],hybrid_mem.mpr ⟨(card_insert_of_notMem ia).trans z,?_⟩,?_⟩
  · rcases ic with il|rfl
    · exact .inl (fun h => disjoint_left.mp h (mem_insert_self _ _) il)
    · exact .inr (.inl ⟨mem_insert_self _ _,not_disjoint_iff.mpr
        ⟨x,mem_insert_of_mem (mem_insert_self _ _),xe⟩⟩)
  · intro hm
    rcases (hybrid_mem.mp hm).2 with t|h|sub
    · exact t (disjoint_insert_left.mpr ⟨jl,disjoint_insert_left.mpr ⟨xl,al⟩⟩)
    · simpa [jc.symm,xc.symm,ca] using h.1
    · have ss : E ⊆ ({j,x} : Edge n) := by
        intro a he
        have := sub he
        simpa [disjoint_left.mp ae.symm he] using this
      have := card_le_card ss
      have z' := card_insert_le j ({x} : Edge n)
      rw [card_singleton] at z'
      have := s.rank;have := s.size;omega

lemma Seeds.l_common (s : Seeds L c E r) (hn : 3*r+1 ≤ n) (il : i ∈ L) (jl : j ∉ L)
    (au : A ⊆ remote L c E j) (bu : B ⊆ remote L c E j) (sz : (A ∪ B).card ≤ r) :
    ∃ R, Variable (hybrid L c E r) r i j R ∧ Disjoint A R ∧ Disjoint B R := by
  by_cases jc : j=c
  · subst j
    obtain ⟨T,ut,t,d⟩ := fresh (U:=remote L c E c) (A:=A ∪ B) (k:=r-1)
      (by have := s.remote_c hn;have := s.rank;omega)
    exact ⟨T,s.empty_tail il jl ut t,disjoint_union_left.mp d⟩
  obtain ⟨x,xe,xj⟩ := s.another j
  obtain ⟨T,ut,t,d⟩ := fresh (U:=remote L c E j) (A:=A ∪ B) (k:=r-2)
    (by have := s.remote_size hn j;have := s.rank;omega)
  have xa := disjoint_left.mp (remote_disjoint (union_subset au bu)).1.symm xe
  exact ⟨_,s.singleton_tail jl jc (.inl il) xe xj ut t,
    disjoint_union_left.mp (disjoint_insert_right.mpr ⟨xa,d⟩)⟩

theorem Seeds.link_l (s : Seeds L c E r) (hn : 3*r+1 ≤ n) (il : i ∈ L) :
    Linked (hybrid L c E r) r i j := by
  intro p same A B v w
  apply via_anchors (Q:=fun R => R ⊆ remote L c E j) _ _ v w
  · intro C q
    obtain ⟨T,ut,t,d⟩ := fresh (U:=remote L c E j) (A:=C) (k:=r-1)
      (by have := q.width; have := s.remote_size hn j;omega)
    have z := s.empty_tail il v.jl ut t
    exact ⟨T,z,ut,same q z d (s.free_centre (by omega) il q z (pure_variable ut))⟩
  · intro C D u cu z du
    refine constant_layer (k:=r-1) ?_ cu du (by have := u.width;omega) (by have := z.width;omega)
    intro X Y xu yu x y low
    have vx := s.empty_tail il v.jl xu x
    have vy := s.empty_tail il v.jl yu y
    obtain ⟨T,t,xt,yt⟩ := s.l_common hn il v.jl xu yu (by have := s.rank;omega)
    have a := same t vx xt.symm (s.free_centre (by omega) il t vx (pure_variable xu))
    have b := same t vy yt.symm (s.free_centre (by omega) il t vy (pure_variable yu))
    exact a.symm.trans b

#print axioms Seeds.link_l

end Three
