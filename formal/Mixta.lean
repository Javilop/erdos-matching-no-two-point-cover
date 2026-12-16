import Huecos
import MaxHM

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}



variable {L E A : Edge n} {c : Fin n} {F : Family n}

/-- A full centre, a second centre and one exceptional r-set. -/
structure Seeds (L : Edge n) (c : Fin n) (E : Edge n) (r : ℕ) : Prop where
  one : L.card = 1
  separate : c ∉ L
  away : Disjoint E (insert c L)
  rank : 3 ≤ r
  size : E.card = r

def test (L : Edge n) (c : Fin n) (E A : Edge n) :=
  ¬Disjoint A L ∨ (c ∈ A ∧ ¬Disjoint A E) ∨ E ⊆ A

noncomputable def hybrid (L : Edge n) (c : Fin n) (E : Edge n) (r : ℕ) : Family n := by
  classical
  exact ((univ : Edge n).powersetCard r).filter (test L c E)

def Mixed (F : Family n) (r : ℕ) :=
  ∃ (L : Edge n) (c : Fin n) (E : Edge n), Seeds L c E r ∧ F = hybrid L c E r

lemma hybrid_mem : A ∈ hybrid L c E r ↔ A.card = r ∧ test L c E A := by
  simp [hybrid]

lemma Seeds.ce (s : Seeds L c E r) : c ∉ E := (disjoint_insert_right.mp s.away).1
lemma Seeds.el (s : Seeds L c E r) : Disjoint E L := (disjoint_insert_right.mp s.away).2
lemma Seeds.ege (s : Seeds L c E r) : 2 ≤ E.card := by
  have := s.size;have := s.rank;omega
lemma Seeds.ele (s : Seeds L c E r) : E.card ≤ r := by
  have := s.size;omega
lemma Seeds.two (s : Seeds L c E r) : (insert c L).card = 2 :=
  (card_insert_of_notMem s.separate).trans (congrArg (· + 1) s.one)

theorem Seeds.legal (s : Seeds L c E r) : Legal (hybrid L c E r) r := by
  refine ⟨fun _ h => (hybrid_mem.mp h).1,forbid_three s.one ?_⟩
  intro a ha da b hb db _ sep
  have h := (hybrid_mem.mp ha).2.resolve_left (not_not.mpr da)
  have g := (hybrid_mem.mp hb).2.resolve_left (not_not.mpr db)
  rcases h with h | h <;> rcases g with g | g
  · exact disjoint_left.mp sep h.1 g.1
  · exact h.2 (sep.mono_right g)
  · exact g.2 (sep.symm.mono_right h)
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < E.card from lt_of_lt_of_le (by decide) s.ege)
    exact disjoint_left.mp sep (h hx) (g hx)

theorem Seeds.cover (s : Seeds L c E r) (hn : r+2 ≤ n) : LargeCover (hybrid L c E r) := by
  intro U small hits
  have hr := s.rank
  have incl : L ⊆ U := by
    intro x hx
    by_contra no
    obtain ⟨B,hb,hs,h⟩ := grow (r:=r) (A:={x}) (U:=U)
      (by rw [card_singleton]; omega) (by simpa using no) (by omega)
    exact hits B (hybrid_mem.mpr ⟨h,Or.inl fun sep =>
      disjoint_left.mp sep (hb (mem_singleton_self _)) hx⟩) hs
  have touch : ¬Disjoint E U := by
    intro d
    obtain ⟨B,hb,hs,h⟩ := grow s.ele d (by omega)
    exact hits B (hybrid_mem.mpr ⟨h,Or.inr (Or.inr hb)⟩) hs
  obtain ⟨a,ae,au⟩ := not_disjoint_iff.mp touch
  have al : a ∉ L := disjoint_left.mp s.el ae
  have eq : insert a L = U := eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨au,incl⟩) (by rw [card_insert_of_notMem al,s.one]; exact small)
  have cu : c ∉ U := by
    rw [← eq,mem_insert]
    exact not_or.mpr ⟨fun e => s.ce (e.symm ▸ ae),s.separate⟩
  obtain ⟨b,hb⟩ := card_pos.mp
    (show 0 < (E.erase a).card by rw [card_erase_of_mem ae]; have := s.ege;omega)
  obtain ⟨ne,be⟩ := mem_erase.mp hb
  have bu : b ∉ U := by
    rw [← eq,mem_insert]
    exact not_or.mpr ⟨ne,disjoint_left.mp s.el be⟩
  obtain ⟨B,inc,ds,bz⟩ := grow (r:=r) (A:={c,b}) (U:=U)
    (by have p := card_insert_le c ({b} : Edge n); rw [card_singleton] at p; omega)
    (by simp [disjoint_insert_left,cu,bu]) (by omega)
  exact hits B (hybrid_mem.mpr ⟨bz,Or.inr (Or.inl
    ⟨inc (mem_insert_self _ _),fun s => disjoint_left.mp s (inc (by simp)) be⟩)⟩) ds

theorem Seeds.to_hm (s : Seeds L c E (k+1)) (h : E.card = k+1) :
    hybrid L c E (k+1) = hm L c E k := by
  ext a
  rw [hybrid_mem,hm_formula s.separate s.ce]
  unfold test
  constructor
  · rintro ⟨size,t⟩
    by_cases sub : E ⊆ a
    · exact Or.inl (eq_of_subset_of_card_le sub (size.le.trans h.ge)).symm
    · exact Or.inr ⟨size,by tauto⟩
  · rintro (rfl|⟨size,p⟩)
    · exact ⟨h,Or.inr (Or.inr Subset.rfl)⟩
    · exact ⟨size,by tauto⟩

theorem Seeds.count (s : Seeds L c E (k+1)) :
    (hybrid L c E (k+1)).card + (n-(k+1+2)).choose k = star n (k+1) + 1 := by
  rw [s.to_hm s.size]
  exact hm_size s.one s.size s.separate s.away

#print axioms Seeds.legal
#print axioms Seeds.cover
#print axioms Seeds.to_hm

end Three
