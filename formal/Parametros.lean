import TiposHM

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}


variable {L M E D A B S T : Edge n} {c d i j : Fin n} {F : Family n}

/-- Membership on the r-th layer determines every smaller trace:
    complete A without picking up any further point used by the rule. -/
lemma Seeds.read_test (s : Seeds L c E r) (hn : 3*r+1 ≤ n) (ha : A.card ≤ r) :
    test L c E A ↔ ∀ B : Edge n, B.card = r → A ⊆ B → B ∈ hybrid L c E r := by
  constructor
  · intro p B b ab
    exact hybrid_mem.mpr ⟨b,test_mono p (fun _ _ h => ab h)⟩
  intro full
  let U := insert c (L ∪ E)
  have room : r + (U \ A).card ≤ n := by
    have cap : U.card ≤ _ := card_insert_le c _
    have := card_union_le L E
    have := card_le_card (show U \ A ⊆ U from sdiff_subset)
    have := s.one
    have := s.ele
    have := s.rank
    omega
  obtain ⟨B,h,ds,b⟩ := grow ha sdiff_disjoint.symm room
  apply test_mono (hybrid_mem.mp (full B b h)).2
  exact fun _ u z => by_contra (fun bad => disjoint_left.mp ds z (mem_sdiff.mpr ⟨u,bad⟩))

lemma Seeds.transfer_test (s : Seeds L c E r) (t : Seeds M d D r)
    (hn : 3*r+1 ≤ n) (eq : hybrid L c E r = hybrid M d D r)
    (ha : A.card ≤ r) : test L c E A ↔ test M d D A := by
  rw [s.read_test hn ha, t.read_test hn ha, eq]

lemma Seeds.singleton_test (s : Seeds L c E r) (x : Fin n) :
    test L c E {x} ↔ x ∈ L := by
  have no : ¬ E ⊆ ({x} : Edge n) := fun h =>
    by have cap := card_le_card h;rw [card_singleton] at cap;have := s.ege;omega
  unfold test
  simp only [disjoint_singleton_left,not_not,mem_singleton,show ¬ E ⊆ {x} from no,
    or_false]
  exact ⟨fun h => h.elim id fun p => (s.ce (p.1.symm ▸ p.2)).elim,Or.inl⟩

lemma Seeds.same_centres (s : Seeds L c E r) (t : Seeds M d D r)
    (hn : 3*r+1 ≤ n) (eq : hybrid L c E r = hybrid M d D r) : L = M := by
  ext i
  rw [← s.singleton_test, ← t.singleton_test]
  exact s.transfer_test t hn eq (by rw [card_singleton];have := s.rank;omega)

lemma Seeds.long_unique (s : Seeds L c E r) (t : Seeds M d D r)
    (hn : 3*r+1 ≤ n) (eq : hybrid L c E r = hybrid M d D r)
    (e : E.card = r) (f : D.card = r) : L = M ∧ c = d ∧ E = D := by
  obtain rfl := s.same_centres t hn eq
  have hr := s.rank
  have cd : c = d := by
    obtain ⟨x,xe,ne⟩ := s.another d
    have hit : test L c E {c,x} := Or.inr (Or.inl
      ⟨mem_insert_self _ _,not_disjoint_iff.mpr ⟨x,by simp,xe⟩⟩)
    have dis : Disjoint ({c,x} : Edge n) L := by
      exact disjoint_insert_left.mpr ⟨s.separate,disjoint_singleton_left.mpr
        (disjoint_left.mp s.el xe)⟩
    have cap : ({c,x} : Edge n).card ≤ 2 := by
      have l := card_insert_le c ({x} : Edge n);rw [card_singleton] at l;exact l
    have b := (s.transfer_test t hn eq (cap.trans (by omega))).mp hit
    rcases b with h | y | z
    · exact (h dis).elim
    · exact ((mem_insert.mp y.1).resolve_right fun u => ne (mem_singleton.mp u).symm).symm
    · have := card_le_card z
      omega
  subst d
  have sub : test L c E E := Or.inr (Or.inr Subset.rfl)
  have u := (s.transfer_test t hn eq e.le).mp sub
  have le : D ⊆ E := (u.resolve_left (not_not.mpr s.el)).resolve_left (fun h => s.ce h.1)
  exact ⟨rfl,rfl,(eq_of_subset_of_card_le le (by omega)).symm⟩

#print axioms Seeds.read_test
#print axioms Seeds.long_unique

end Three
