import Puentes

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}
variable {L E A B C D S U X Y P Q : Edge n} {c i j x y : Fin n} {p : Edge n → Prop}

lemma Seeds.common_c (s : Seeds L c E r) (hr : 4 ≤ r) (hn : 3*r+1 ≤ n)
    (jc : j ≠ c) (jl : j ∉ L)
    (xe : x ∈ E) (xj : x ≠ j) (ye : y ∈ E) (yj : y ≠ j)
    (au : A ⊆ remote L c E j) (bu : B ⊆ remote L c E j)
    (a : A.card = r-2) (b : B.card = r-2) (near : (A ∪ B).card ≤ r-2+1)
    (same : Coherent (hybrid L c E r) r c j p) :
    p (insert x A) ↔ p (insert y B) := by
  obtain ⟨z,ze,zn⟩ := not_subset.mp (show ¬E ⊆ ({j,x,y} : Edge n) by
    intro s1
    have := card_le_card s1
    have := card_insert_le j ({x,y} : Edge n)
    have h := card_insert_le x ({y} : Edge n)
    rw [card_singleton] at h
    have := s.size;omega)
  simp only [mem_insert,mem_singleton,not_or] at zn
  obtain ⟨T,ut,t,d⟩ := fresh (U:=remote L c E j) (A:=A ∪ B) (k:=r-2)
    (by have := s.remote_size hn j;omega)
  have zt := s.singleton_tail jl jc (.inr rfl) ze zn.1 ut t
  have xa := s.singleton_tail jl jc (.inr rfl) xe xj au a
  have yb := s.singleton_tail jl jc (.inr rfl) ye yj bu b
  have step {V : Edge n} {u : Fin n} (ue : u ∈ E) (zu : z ≠ u) (su : V ⊆ A ∪ B) :
      Disjoint (insert z T) (insert u V) := by
    have vz := disjoint_left.mp (remote_disjoint (union_subset au bu)).1.symm ze
    exact disjoint_insert_left.mpr
      ⟨fun h => vz (su ((mem_insert.mp h).resolve_left zu)),disjoint_insert_right.mpr
        ⟨disjoint_left.mp (remote_disjoint ut).1.symm ue,d.symm.mono_right su⟩⟩
  have one := s.neutral_step (by omega) s.separate same zt xa (step xe zn.2.1 subset_union_left)
  have two := s.neutral_step (by omega) s.separate same zt yb (step ye zn.2.2 subset_union_right)
  exact one.symm.trans two

theorem Seeds.link_c (s : Seeds L c E r) (hr : 4 ≤ r)
    (hn : 3*r+1 ≤ n) (ne : c ≠ j) : Linked (hybrid L c E r) r c j := by
  intro p same A B v w
  have join (V : Edge n) (u : Variable (hybrid L c E r) r c j V) :
      ∃ (x : Fin n) (T : Edge n), x ∈ E ∧ x ≠ j ∧ T ⊆ remote L c E j ∧
        T.card = r-2 ∧ (p V ↔ p (insert x T)) := by
    obtain ⟨z,ze,zj,zv⟩ := u.spare
    obtain ⟨T,ut,t,d⟩ := fresh (U:=remote L c E j) (A:=V) (k:=r-2)
      (by have := u.width;have := s.remote_size hn j;omega)
    exact ⟨z,T,ze,zj,ut,t,s.neutral_step (by omega) s.separate same u
      (s.singleton_tail v.jl ne.symm (.inr rfl) ze zj ut t)
      (disjoint_insert_right.mpr ⟨zv,d⟩)⟩
  obtain ⟨x,X,xe,xj,xu,xz,hx⟩ := join A v
  obtain ⟨y,Y,ye,yj,yu,yz,hy⟩ := join B w
  have xx : p (insert x X) ↔ p (insert x Y) := by
    refine constant_layer (p:=fun V => p (insert x V)) ?_ xu yu xz yz
    intro U V us vs uu vv near
    exact s.common_c hr hn ne.symm v.jl xe xj xe xj us vs uu vv near same
  have xy := s.common_c hr hn ne.symm v.jl xe xj ye yj yu yu yz yz
    (by rw [union_idempotent];omega) same
  exact hx.trans (xx.trans (xy.trans hy.symm))

#print axioms Seeds.link_c

end Three
