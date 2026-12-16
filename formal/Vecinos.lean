import Inversa

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}



variable {M F : Family n} {U A B C D X Y : Edge n} {i j : Fin n} {p : Edge n → Prop}

lemma kernel_meet (sub : X ⊆ A) (d : ¬ Disjoint X Y) : ¬Disjoint A Y :=
  fun dis => d (dis.mono_left sub)

lemma banned_out (xi : i ∉ X) (xj : j ∉ X) (a : Disjoint A X) (b : Disjoint B X) :
    Disjoint (banned i j A B) X :=
  disjoint_insert_left.mpr ⟨xi,disjoint_insert_left.mpr
    ⟨xj,disjoint_union_left.mpr ⟨a,b⟩⟩⟩

lemma away_banned {x : Fin n} (xi : x ≠ i) (xj : x ≠ j) (xa : x ∉ A) (xb : x ∉ B) :
    x ∉ banned i j A B := fun h =>
  (not_or.mpr ⟨xi,not_or.mpr ⟨xj,not_or.mpr ⟨xa,xb⟩⟩⟩) (mem_banned.mp h)

lemma fill_avoiding (ht : X.card ≤ k) (sz : k + U.card ≤ n) :
    ∃ B : Edge n, B.card = k ∧ X ⊆ B ∧ ∀ z ∈ U, z ∈ B → z ∈ X := by
  obtain ⟨B,sub,dis,b⟩ := grow ht (sdiff_disjoint.symm : Disjoint X (U \ X))
    (le_trans (Nat.add_le_add_left (card_le_card sdiff_subset) _) sz)
  exact ⟨B,b,sub,fun x xu xb => by_contra fun nx =>
    disjoint_left.mp dis xb (mem_sdiff.mpr ⟨xu,nx⟩)⟩

lemma disjoint_if_new (d : Disjoint U X) (sub : U ⊆ Y)
    (h : ∀ z ∈ Y, z ∈ B → z ∈ X) : Disjoint U B :=
  disjoint_left.mpr fun x xu xb => disjoint_left.mp d xu (h x (sub xu) xb)

/-- The adjacency proof need only supply common neighbours in a
    distinguished class if every variable has a neighbour in that class. -/
lemma via_anchors {Q : Edge n → Prop}
    (vis : ∀ ⦃A⦄, Variable M r i j A →
      ∃ R, Variable M r i j R ∧ Q R ∧ (p A ↔ p R))
    (conn : ∀ ⦃A B⦄, Variable M r i j A → Q A →
      Variable M r i j B → Q B → (p A ↔ p B))
    (v : Variable M r i j A) (w : Variable M r i j B) : p A ↔ p B := by
  obtain ⟨R,x,h,t⟩ := vis v
  obtain ⟨S,y,g,u⟩ := vis w
  exact t.trans ((conn x h y g).trans u.symm)


lemma complete_spare (hn : r+U.card ≤ n)
    (a : X.card ≤ r) (ua : Disjoint U X)
    (pos : ∀ a : Edge n, a.card = r → X ⊆ a → a ∈ M) : Spare M U := by
  obtain ⟨C,x,c,z⟩ := grow a ua.symm hn
  exact ⟨C,pos C z x,c.symm⟩

end Three
