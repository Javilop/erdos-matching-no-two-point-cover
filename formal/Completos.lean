import Relleno

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}



variable {L E A B C D S U X Y : Edge n} {c i j x y : Fin n} {p : Edge n → Prop}

lemma Seeds.free_centre {R : Edge n} (s : Seeds L c E r)
    (hn : 3*r ≤ n) (il : i ∈ L)
    (v : Variable (hybrid L c E r) r i j A) (w : Variable (hybrid L c E r) r i j R)
    (clean : Trace L c E ∅ R) : Spare (hybrid L c E r) (banned i j A R) := by
  obtain ⟨Y,y,yl,sub,d,ok⟩ := side_pair s v
  have ry : Disjoint R Y := by
    refine Disjoint.mono_right sub (disjoint_insert_right.mpr ⟨?_,?_⟩)
    · exact clean.no_c (notMem_empty _)
    · exact clean.no_e (by simp)
  have iY : i ∉ Y := disjoint_left.mp yl.symm il
  have h := disjoint_insert_right.mp d
  have uy := banned_out iY h.1 h.2.symm ry
  have p := ban_card v w
  exact complete_spare (r:=r) (by omega) y uy
    (fun _ z h => hybrid_mem.mpr ⟨z,ok _ h⟩)

lemma Seeds.neutral_step (s : Seeds L c E r) (hn : 3*r ≤ n) (il : i ∉ L)
    (same : Coherent (hybrid L c E r) r i j p)
    (v : Variable (hybrid L c E r) r i j A) (w : Variable (hybrid L c E r) r i j B)
    (d : Disjoint A B) : p A ↔ p B :=
  same v w d (s.neutral hn il v w)
#print axioms Seeds.free_centre
end Three
