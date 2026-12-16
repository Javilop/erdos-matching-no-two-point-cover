import Centros

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}

def Hits (F : Family n) (C : Edge n) : Prop := ∀ a ∈ F, ¬Disjoint a C

def LargeCover (F : Family n) : Prop := ∀ C : Edge n, C.card ≤ 2 → ¬Hits F C

structure Legal (F : Family n) (r : ℕ) : Prop where
  unif : ∀ a ∈ F, a.card = r
  free : ¬ HasMatching F 3

structure Witnesses (F : Family n) (C : Edge n) : Prop where
  cover : Hits F C
  single : ∀ w ∈ C, ∃ a ∈ F, a ∩ C = {w}

variable {F : Family n} {C : Edge n} {i j : Fin n}

lemma Legal.move (L : Legal F r) (ne : i ≠ j) : Legal (shift i j F) r :=
  ⟨uniform_shift i j F L.unif,no_matching_shift i j ne F L.free⟩

lemma old_or_three (ne : i ≠ j) (g : LargeCover F) (drop : ¬ LargeCover (shift i j F)) :
    ∃ C : Edge n, C.card = 3 ∧ Witnesses F C := by
  unfold LargeCover at drop
  push Not at drop
  obtain ⟨B,hB,h⟩ := drop
  let C := insert j B
  have hc : Hits F C := by
    intro a ha hd
    have hj : j ∉ a := fun hj => disjoint_left.mp hd hj (mem_insert_self _ _)
    have h' : a ∈ shift i j F := by
      have hh := UV.compress_mem_compression (u := {i}) (v := {j}) ha
      rwa [compress_singleton_eq i j ne,if_neg (fun x => hj x.1)] at hh
    exact h a h' (Disjoint.mono_right (subset_insert _ _) hd)
  have size : C.card = 3 := by
    have h1 := card_insert_le j B
    have h2 : ¬ C.card ≤ 2 := fun e => g _ e hc
    unfold C at *
    omega
  refine ⟨C,size,hc,?_⟩
  intro w hw
  have no := g (C.erase w) (by rw [card_erase_of_mem hw,size])
  unfold Hits at no
  push Not at no
  obtain ⟨a,ha,hd⟩ := no
  refine ⟨a,ha,?_⟩
  have e : ∀ x ∈ a ∩ C, x = w := by
    intro x hx
    obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
    exact by_contra fun ne => disjoint_left.mp hd hx1 (mem_erase.mpr ⟨ne,hx2⟩)
  obtain ⟨x,hx⟩ := not_disjoint_iff_nonempty_inter.mp (hc a ha)
  have hxw := e x hx
  subst x
  ext t
  exact ⟨fun ht => mem_singleton.mpr (e t ht),fun ht => (mem_singleton.mp ht).symm ▸ hx⟩

def rename (σ : Equiv.Perm (Fin n)) (F : Family n) : Family n :=
  F.image (map σ.toEmbedding)

lemma rename_size (σ : Equiv.Perm (Fin n)) :
    (rename σ F).card = F.card :=
  card_image_of_injective _ (map_injective _)

lemma rename_back (σ : Equiv.Perm (Fin n)) (a : Edge n) :
    (a.map σ.toEmbedding).map σ.symm.toEmbedding = a := by
  rw [map_map,← Equiv.trans_toEmbedding,Equiv.self_trans_symm]
  simp

lemma Legal.rename_to (L : Legal F r) (σ : Equiv.Perm (Fin n)) :
    Legal (rename σ F) r := by
  constructor
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    rw [card_map,L.unif b hb]
  · rintro ⟨M,sub,H,pr⟩
    apply L.free
    refine ⟨rename σ.symm M,?_,by rw [rename_size,H],?_⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      obtain ⟨c,hc,rfl⟩ := mem_image.mp (sub hb)
      rwa [rename_back]
    · intro a ha b hb ne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      exact (disjoint_map _).mpr (pr hx hy (fun he => ne (by rw [he])))

lemma Witnesses.rename_to (L : Witnesses F C) (σ : Equiv.Perm (Fin n)) :
    Witnesses (rename σ F) (C.map σ.toEmbedding) := by
  constructor
  · intro a ha dis
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact L.cover b hb ((disjoint_map _).mp dis)
  · intro w hw
    obtain ⟨e,he,rfl⟩ := mem_map.mp hw
    obtain ⟨a,ha,h⟩ := L.single e he
    refine ⟨_,mem_image_of_mem _ ha,?_⟩
    rw [← map_inter,h,map_singleton]

lemma min_choice (P : Family n → Prop) (h : P F) :
    ∃ H, P H ∧ ∀ T, P T → familyWeight H ≤ familyWeight T := by
  classical
  let S := (univ : Finset (Family n)).filter P
  obtain ⟨H,hH,m⟩ := exists_min_image S familyWeight
    ⟨F,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨H,(mem_filter.mp hH).2,fun T H => m T (mem_filter.mpr ⟨mem_univ _,H⟩)⟩

#print axioms old_or_three
end Three
